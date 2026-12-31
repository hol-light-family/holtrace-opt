//! Which new proofs are worth the laws that they need.
//!
//! A law can be longer than the proofs that use it, but it is needed only
//! once. So the new proofs have to be judged together. [`worthwhile`] finds the
//! set of new proofs that saves most after the cost of all laws and rules below
//! them. This is a minimum cut in a network from the proofs to the laws: what
//! a set loses is what the proofs outside of it would have saved, and the cost
//! of the laws that it needs.
//!
//! Cost: the shortest paths from proofs to laws are saturated first (Dinic's
//! algorithm). Every law can take only a small flow, so a few rounds suffice.

use super::steps::{Sequent, Steps};
use inspect::util::{FastMap, FastSet};
use inspect::Thm;
use std::collections::VecDeque;

/// New proofs that are kept or dropped together, and how many inferences they
/// save.
pub struct Group {
    pub new: Vec<Thm>,
    pub saved: u64,
}

/// Decides which groups to keep if each inference of a law costs `worth`. A law
/// is free if the old proof has it, that is, if `given` says so for it.
pub fn worthwhile(s: &mut Steps, groups: &[Group], worth: u64, given: impl Fn(&Sequent) -> bool) -> Vec<bool> {
    let mut laws = LawGraph::default();
    let needs: Vec<Vec<u32>> = groups.iter().map(|g| laws.below(s, &g.new, &given)).collect();
    // the laws below the laws
    let mut at = 0;
    while let Some(&i) = laws.theorems.get(at) {
        let premises = s.premises(i).to_vec();
        let below = laws.below(s, &premises, &given);
        laws.needs.push(below);
        at += 1;
    }
    let saved: Vec<u64> = groups.iter().map(|g| g.saved).collect();
    best_closure(&saved, &needs, &laws.needs, worth)
}

/// The inferences of laws and rules that are not free.
#[derive(Default)]
struct LawGraph {
    numbers: FastMap<Sequent, u32>,
    theorems: Vec<Thm>,
    needs: Vec<Vec<u32>>,
}

impl LawGraph {
    /// The first laws on the way down from some theorems.
    fn below(&mut self, s: &mut Steps, from: &[Thm], given: &impl Fn(&Sequent) -> bool) -> Vec<u32> {
        let mut found = vec![];
        let mut todo = from.to_vec();
        let mut seen = FastSet::default();
        while let Some(i) = todo.pop() {
            if i < s.old || !seen.insert(i) {
                continue;
            }
            if !s.is_shared(i) {
                todo.extend(s.premises(i));
                continue;
            }
            let sequent = s.sequent(i);
            if given(&sequent) {
                continue;
            }
            let next = self.theorems.len() as u32;
            let n = *self.numbers.entry(sequent).or_insert(next);
            if n == next {
                self.theorems.push(i);
            }
            found.push(n);
        }
        found.sort_unstable();
        found.dedup();
        found
    }
}

/// Chooses projects such that their gains, less `cost` for every item that they
/// need, are as high as possible. Project p needs the items `needs[p]`, and item
/// i the items `below[i]`. Returns the choice with the fewest projects.
fn best_closure(gains: &[u64], needs: &[Vec<u32>], below: &[Vec<u32>], cost: u64) -> Vec<bool> {
    let (projects, items) = (gains.len(), below.len());
    let mut net = Network::new(projects + items + 2);
    let (source, sink) = (projects + items, projects + items + 1);
    for (p, &gain) in gains.iter().enumerate() {
        net.edge(source, p, gain);
        needs[p].iter().for_each(|&i| net.edge(p, projects + i as usize, u64::MAX));
    }
    for (i, list) in below.iter().enumerate() {
        list.iter().for_each(|&j| net.edge(projects + i, projects + j as usize, u64::MAX));
        net.edge(projects + i, sink, cost);
    }
    let reached = net.maximum_flow(source, sink);
    reached[..projects].to_vec()
}

/// A network of pipes with capacities.
struct Network {
    /// the pipes that start at a node; pipe `e ^ 1` goes back
    from: Vec<Vec<u32>>,
    to: Vec<u32>,
    /// what can still flow
    free: Vec<u64>,
}

impl Network {
    fn new(nodes: usize) -> Network {
        Network { from: vec![vec![]; nodes], to: vec![], free: vec![] }
    }

    fn edge(&mut self, a: usize, b: usize, capacity: u64) {
        for (a, b, capacity) in [(a, b, capacity), (b, a, 0)] {
            self.from[a].push(self.to.len() as u32);
            self.to.push(b as u32);
            self.free.push(capacity);
        }
    }

    /// Lets as much flow as possible. Returns the nodes that the source can
    /// still reach.
    fn maximum_flow(&mut self, source: usize, sink: usize) -> Vec<bool> {
        loop {
            let level = self.levels(source);
            if level[sink] == u32::MAX {
                return level.into_iter().map(|l| l != u32::MAX).collect();
            }
            // use up all paths that go one level further with every pipe
            let mut next = vec![0; self.from.len()];
            let mut path: Vec<u32> = vec![];
            let mut at = source;
            loop {
                if at == sink {
                    let least = path.iter().map(|&e| self.free[e as usize]).min().unwrap_or(0);
                    for &e in &path {
                        self.free[e as usize] -= least;
                        self.free[e as usize ^ 1] = self.free[e as usize ^ 1].saturating_add(least);
                    }
                    // go on from the first pipe that is full
                    let full = path.iter().position(|&e| self.free[e as usize] == 0).unwrap_or(0);
                    at = self.to[path[full] as usize ^ 1] as usize;
                    path.truncate(full);
                    continue;
                }
                let good = |e: u32| self.free[e as usize] > 0 && level[self.to[e as usize] as usize] == level[at] + 1;
                match self.from[at][next[at]..].iter().position(|&e| good(e)) {
                    Some(n) => {
                        next[at] += n;
                        let e = self.from[at][next[at]];
                        path.push(e);
                        at = self.to[e as usize] as usize;
                    }
                    None => {
                        next[at] = self.from[at].len();
                        let Some(e) = path.pop() else { break };
                        at = self.to[e as usize ^ 1] as usize;
                        next[at] += 1;
                    }
                }
            }
        }
    }

    /// The distance of each node from the source over pipes that are not full.
    fn levels(&self, source: usize) -> Vec<u32> {
        let mut level = vec![u32::MAX; self.from.len()];
        level[source] = 0;
        let mut todo = VecDeque::from([source]);
        while let Some(a) = todo.pop_front() {
            for &e in &self.from[a] {
                let b = self.to[e as usize] as usize;
                if self.free[e as usize] > 0 && level[b] == u32::MAX {
                    level[b] = level[a] + 1;
                    todo.push_back(b);
                }
            }
        }
        level
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// The gain of a choice, for all that it needs.
    fn gain(choice: u32, gains: &[u64], needs: &[Vec<u32>], below: &[Vec<u32>], cost: u64) -> i64 {
        let chosen = |p: &usize| choice >> p & 1 == 1;
        let mut todo: Vec<u32> = (0..gains.len()).filter(chosen).flat_map(|p| needs[p].clone()).collect();
        let mut used = vec![false; below.len()];
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut used[i as usize], true) {
                todo.extend(&below[i as usize]);
            }
        }
        let items = used.iter().filter(|&&u| u).count() as u64;
        (0..gains.len()).filter(chosen).map(|p| gains[p] as i64).sum::<i64>() - (items * cost) as i64
    }

    #[test]
    fn no_other_choice_is_better() {
        let mut mixed = 0;
        for seed in 0..500 {
            let mut r = Random::new(seed);
            let (projects, items) = (1 + r.below(7), 1 + r.below(12));
            let some = |r: &mut Random, n: u32, most: u32| -> Vec<u32> {
                (0..if n == 0 { 0 } else { r.below(most + 1) }).map(|_| r.below(n)).collect()
            };
            let gains: Vec<u64> = (0..projects).map(|_| r.below(20) as u64).collect();
            let needs: Vec<Vec<u32>> = (0..projects).map(|_| some(&mut r, items, 3)).collect();
            // an item needs only earlier ones
            let below: Vec<Vec<u32>> = (0..items).map(|i| some(&mut r, i, 2)).collect();
            let cost = 1 + r.below(5) as u64;
            let choice = best_closure(&gains, &needs, &below, cost);
            let bits = choice.iter().enumerate().map(|(p, &c)| (c as u32) << p).sum::<u32>();
            let of = |bits: u32| gain(bits, &gains, &needs, &below, cost);
            let best = (0..1 << projects).max_by_key(|&b: &u32| (of(b), std::cmp::Reverse(b.count_ones()))).unwrap();
            assert_eq!((of(bits), bits.count_ones()), (of(best), best.count_ones()), "seed {seed}");
            mixed += (bits != 0 && bits != (1 << projects) - 1) as u32;
        }
        assert!(mixed > 100, "{mixed}");
    }
}
