//! Chooses a step for every node that is needed, so that few are needed.
//!
//! The cost of a choice is the number of nodes it needs; what is used twice
//! counts once. To find the best choice is NP-hard. This is a local search:
//! change the step of one node, count exactly which nodes come in and which
//! are no longer needed, and keep the change if the cost does not grow.
//!
//! Every needed node has a position, and premises have smaller positions
//! than what they prove, so no choice is circular. A change may only use
//! nodes before the one it is about; that forbids some good changes, and so
//! every sweep starts with other positions. Definitions have positions too,
//! in their fixed order, and every sequent comes after the definitions of
//! what it mentions.

use super::graph::{Graph, Node, Step, StepId};
use crate::random::Random;
use inspect::util::{Bits, NONE};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub struct Choice {
    /// the step for each node; it only counts for needed ones
    pub step: Vec<StepId>,
    /// how many needed steps use a node, plus one for a root
    users: Vec<u32>,
    position: Vec<f64>,
    pub cost: u64,
    /// what a node costs that is not needed now, and how to get it: the
    /// shortest derivation from the needed ones, as a tree
    price: Vec<u32>,
    cheapest: Vec<StepId>,
    /// a mark for each node in the current plan
    seen: Vec<u32>,
    mark: u32,
    plan: Plan,
    pub counts: Moves,
}

/// The nodes that a change adds.
#[derive(Default)]
struct Plan {
    /// premises first
    nodes: Vec<Node>,
    /// the last position among the needed nodes that they use
    after: f64,
}

#[derive(Default)]
pub struct Moves {
    pub better: u64,
    pub equal: u64,
}

/// Order in which a sweep numbers the nodes.
#[derive(Clone, Copy, PartialEq)]
pub enum Order {
    DepthFirst,
    ByDepth,
}

/// A step whose premises do not all have a price yet.
struct Open {
    step: StepId,
    /// what it derives
    node: Node,
    /// premises without a price
    missing: u32,
}

const UNKNOWN: f64 = -1.0;

impl Choice {
    pub fn new(g: &Graph, step: Vec<StepId>) -> Self {
        let n = step.len();
        let mut c = Choice {
            step,
            users: vec![0; n],
            position: vec![UNKNOWN; n],
            cost: 0,
            price: vec![],
            cheapest: vec![],
            seen: vec![0; n],
            mark: 0,
            plan: Plan::default(),
            counts: Moves::default(),
        };
        for &r in &g.roots {
            c.take(g, r);
        }
        c
    }

    pub fn is_needed(&self, n: Node) -> bool {
        self.users[n as usize] > 0
    }
    pub fn price(&self, n: Node) -> u32 {
        self.price[n as usize]
    }

    /// Makes room for new nodes of the graph.
    fn grow(&mut self, g: &Graph) {
        let n = g.nodes.len();
        self.step.resize(n, NONE);
        self.users.resize(n, 0);
        self.position.resize(n, UNKNOWN);
        self.seen.resize(n, 0);
    }

    /// Steps have got new numbers.
    pub fn renumber(&mut self, new: &[StepId]) {
        self.step.iter_mut().filter(|s| **s != NONE).for_each(|s| *s = new[*s as usize]);
    }

    fn cost_of(&self, g: &Graph, n: Node) -> u64 {
        g.steps[self.step[n as usize] as usize].cost() as u64
    }

    fn take(&mut self, g: &Graph, n: Node) {
        self.users[n as usize] += 1;
        if self.users[n as usize] == 1 {
            self.cost += self.cost_of(g, n);
            for a in g.steps[self.step[n as usize] as usize].premises() {
                self.take(g, a);
            }
        }
    }

    fn release(&mut self, g: &Graph, n: Node) {
        self.users[n as usize] -= 1;
        if self.users[n as usize] == 0 {
            self.cost -= self.cost_of(g, n);
            for a in g.steps[self.step[n as usize] as usize].premises() {
                self.release(g, a);
            }
        }
    }

    // ---- between the sweeps ----

    /// Gives all needed nodes new positions, starting from the roots in
    /// random order.
    pub fn number(&mut self, g: &Graph, order: Order, random: &mut Random) {
        self.grow(g);
        self.position.fill(UNKNOWN);
        let mut roots = g.roots.clone();
        random.shuffle(&mut roots);
        let mut next = 0.0;
        for r in roots {
            self.visit(g, r, order, random, &mut next);
        }
    }

    fn visit(&mut self, g: &Graph, n: Node, order: Order, random: &mut Random, next: &mut f64) {
        if self.position[n as usize] != UNKNOWN {
            return;
        }
        let [a, b] = g.steps[self.step[n as usize] as usize].premises;
        let premises = if b != NONE && random.coin() { [b, a] } else { [a, b] };
        let mut depth = 0.0f64;
        for x in [g.nodes[n as usize].after, premises[0], premises[1]] {
            if x != NONE {
                self.visit(g, x, order, random, next);
                depth = depth.max(self.position[x as usize]);
            }
        }
        *next += 1.0;
        self.position[n as usize] = if order == Order::DepthFirst { *next } else { depth + 1.0 };
    }

    /// Computes `price` and `cheapest`: Dijkstra's algorithm for steps with
    /// several premises (Knuth 1977). Of equally short derivations it takes the
    /// one whose last needed node is earliest, because a change may only use
    /// nodes before the one it is about.
    pub fn find_prices(&mut self, g: &Graph) {
        self.grow(g);
        let n = g.nodes.len();
        self.price.clear();
        self.price.resize(n, u32::MAX);
        self.cheapest.clear();
        self.cheapest.resize(n, NONE);
        // the position of the last needed node in the derivation
        let mut last = self.position.clone();
        // steps for nodes that are not needed, from such nodes
        let mut open: Vec<Open> = vec![];
        // those that use each node: users[starts[n] .. starts[n + 1]]
        let mut starts = vec![0u32; n + 1];
        for a in 0..n as Node {
            if self.is_needed(a) {
                (self.price[a as usize], self.cheapest[a as usize]) = (0, self.step[a as usize]);
                continue;
            }
            last[a as usize] = f64::INFINITY;
            for (i, s) in g.steps_of(a) {
                let mut missing = 0;
                for b in s.premises().filter(|&b| !self.is_needed(b)) {
                    starts[b as usize + 1] += 1;
                    missing += 1;
                }
                match missing {
                    0 => _ = self.offer(a, i, s, &mut last),
                    _ => open.push(Open { step: i, node: a, missing }),
                }
            }
        }
        for i in 0..n {
            starts[i + 1] += starts[i];
        }
        let mut users = vec![0; starts[n] as usize];
        let mut fill = starts.clone();
        for (k, o) in (0u32..).zip(&open) {
            for b in g.steps[o.step as usize].premises().filter(|&b| !self.is_needed(b)) {
                users[fill[b as usize] as usize] = k;
                fill[b as usize] += 1;
            }
        }
        drop(fill);
        let known = (0..n as Node).filter(|&a| !self.is_needed(a) && self.price[a as usize] < u32::MAX);
        let mut queue: BinaryHeap<_> = known.map(|a| Reverse((self.price[a as usize], a))).collect();
        let mut done = Bits::new(n);
        while let Some(Reverse((_, a))) = queue.pop() {
            if !done.add(a) {
                continue;
            }
            for &k in &users[starts[a as usize] as usize..starts[a as usize + 1] as usize] {
                let o = &mut open[k as usize];
                o.missing -= 1;
                if o.missing == 0 && !done.get(o.node) && self.offer(o.node, o.step, &g.steps[o.step as usize], &mut last) {
                    queue.push(Reverse((self.price[o.node as usize], o.node)));
                }
            }
        }
    }

    /// Uses the step for node `n` if it is better than the present one, and
    /// all its premises have a price. True if the price is lower.
    fn offer(&mut self, n: Node, i: StepId, s: &Step, last: &mut [f64]) -> bool {
        let n = n as usize;
        let price = s.premises().fold(s.cost(), |sum, a| sum.saturating_add(self.price[a as usize]));
        let at = s.premises().fold(0.0, |at, a| last[a as usize].max(at));
        let old = self.price[n];
        if price < old || price == old && at < last[n] {
            (self.price[n], self.cheapest[n], last[n]) = (price, i, at);
        }
        price < old
    }

    // ---- a sweep ----

    /// Tries all steps of all needed nodes, in random order. A change may add
    /// `most` nodes. A change that costs nothing is made half of the time.
    pub fn sweep(&mut self, g: &Graph, most: u32, random: &mut Random) {
        /// nodes that stay together in the random order
        const NEAR: usize = 64;
        let nodes: Vec<Node> = (0..g.nodes.len() as Node).filter(|&n| self.is_needed(n) && g.has_choice(n)).collect();
        for n in random.shuffle_blocks(&nodes, NEAR) {
            for (i, s) in g.steps_of(n) {
                if !self.is_needed(n) {
                    break;
                }
                let price = s.premises().fold(s.cost(), |sum, a| sum.saturating_add(self.price[a as usize]));
                if i != self.step[n as usize] && price <= most {
                    self.try_step(g, n, i, most, random);
                }
            }
        }
    }

    fn try_step(&mut self, g: &Graph, n: Node, new: StepId, most: u32, random: &mut Random) {
        let limit = self.position[n as usize];
        self.mark += 2;
        self.plan.nodes.clear();
        self.plan.after = 0.0;
        if !g.steps[new as usize].premises().all(|a| self.add_to_plan(g, a, limit, most)) {
            return;
        }
        // spread the new nodes between what they use and `n`
        let gap = (limit - self.plan.after) / (self.plan.nodes.len() + 1) as f64;
        let mut at = self.plan.after;
        for &a in &self.plan.nodes {
            if at + gap <= at || at + gap >= limit {
                return; // no more digits
            }
            at += gap;
            self.position[a as usize] = at;
            self.step[a as usize] = self.cheapest[a as usize];
        }
        let before = self.cost;
        let old = self.step[n as usize];
        self.exchange(g, n, new);
        if self.cost < before {
            self.counts.better += 1;
        } else if self.cost == before && random.coin() {
            self.counts.equal += 1;
        } else {
            // the nodes that went away have kept their steps and positions
            self.exchange(g, n, old);
            debug_assert_eq!(self.cost, before);
        }
    }

    /// Changes the step of a needed node.
    fn exchange(&mut self, g: &Graph, n: Node, new: StepId) {
        let old = std::mem::replace(&mut self.step[n as usize], new);
        self.cost += g.steps[new as usize].cost() as u64;
        g.steps[new as usize].premises().for_each(|a| self.take(g, a));
        g.steps[old as usize].premises().for_each(|a| self.release(g, a));
        self.cost -= g.steps[old as usize].cost() as u64;
    }

    /// Plans the cheapest derivation of `n`, from nodes before `limit`.
    fn add_to_plan(&mut self, g: &Graph, n: Node, limit: f64, most: u32) -> bool {
        if self.is_needed(n) {
            self.plan.after = self.plan.after.max(self.position[n as usize]);
            return self.position[n as usize] < limit;
        }
        if self.seen[n as usize] >= self.mark {
            // planned already, or circular
            return self.seen[n as usize] > self.mark;
        }
        self.seen[n as usize] = self.mark;
        let step = self.cheapest[n as usize];
        if step == NONE {
            return false;
        }
        let after = g.nodes[n as usize].after;
        if after != NONE && !self.add_to_plan(g, after, limit, most) {
            return false;
        }
        if !g.steps[step as usize].premises().all(|a| self.add_to_plan(g, a, limit, most)) || self.plan.nodes.len() >= most as usize {
            return false;
        }
        self.seen[n as usize] = self.mark + 1;
        self.plan.nodes.push(n);
        true
    }
}
