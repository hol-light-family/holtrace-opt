//! Chooses the best derivation of every sequent.
//!
//! All inferences of the proof, and of an earlier version of it if there is
//! one (`from = ".."`), form a graph: a node is a sequent, and every
//! inference is one way to derive its node from others. To these are added
//! all single inferences between known sequents, up to a limit
//! (`closure`). From this graph `search` picks one step for each sequent
//! that is needed. This is equality saturation, bounded to one round, with an
//! extraction that counts shared parts once.
//!
//! The result contains no new sequents, except `REFL` and `ASSUME` ones.
//!
//! Cost: each node is treated once, with a limit on the pairs of premises
//! that are looked at, and one on the search for instances of all nodes
//! together; a sweep is near linear, since a change that is taken
//! back touches at most `MOST_ADDED` nodes. Memory: about that of the proof
//! again for the graph, plus the other version.

mod closure;
mod graph;
mod search;

use crate::outline::Outline;
use crate::pass::{Context, OptionSpec, Pass, Value};
use crate::random::Random;
use crate::rebuild::{Rebuild, Rewrite};
use closure::Closure;
use graph::{Graph, Node};
use inspect::util::NONE;
use inspect::{Proof, Result, Thm, Tm};
use search::{Choice, Order};

pub struct Pick;

/// Sweeps at the end that work on the finished graph.
const LAST: i64 = 2;
/// passes over the proof in each round
const SWEEPS: usize = 4;
/// The search ends when two rounds together save less than one inference in
/// this many. The remaining rounds save 0.03 to 0.05% of a proof.
const LITTLE: u64 = 3000;
/// most sequents that one change may bring in
const MOST_ADDED: u32 = 200;

impl Pass for Pick {
    fn name(&self) -> &'static str {
        "pick"
    }
    fn about(&self) -> &'static str {
        "chooses the cheapest derivation of every sequent, also from an earlier version of the proof; helps every proof, best at the end"
    }
    fn options(&self) -> &'static [OptionSpec] {
        &[
            OptionSpec {
                name: "rounds",
                default: Value::Int(15),
                about: "how often, at most, to renumber the proof and to look for new steps",
            },
            OptionSpec {
                name: "new_steps",
                default: Value::Int(20),
                about: "most new steps for each sequent and rule; 0: only those of the proofs",
            },
        ]
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let int = |name| cx.int(name).clamp(0, u32::MAX as i64);
        let (rounds, new_steps) = (int("rounds"), int("new_steps") as usize);

        let (mut g, first) = Graph::new(p, o);
        let mut choice = {
            let mut step = first;
            for other in &cx.sources {
                g.add_source(p, &other.proof, &other.outline)?;
            }
            step.resize(g.nodes.len(), NONE);
            Choice::new(&g, step)
        };
        g.add_weaker(p);
        let mut closure = (new_steps > 0).then(|| Closure::new(p, &g, new_steps, cx.threads));
        let mut closed = vec![];
        let mut random = Random::new(1);
        let mut costs = vec![choice.cost];
        for round in 0..rounds {
            if cx.late() {
                break;
            }
            choice.number(&g, if round % 2 == 0 { Order::DepthFirst } else { Order::ByDepth }, &mut random);
            if let Some(c) = closure.as_mut().filter(|_| round + LAST < rounds) {
                if round == 0 {
                    choice.find_prices(&g);
                }
                let nodes = to_close(&g, &choice, &mut closed);
                c.close(p, &mut g, &nodes, cx.threads)?;
                if round == 0 {
                    choice.renumber(&g.sort_steps());
                }
            }
            choice.find_prices(&g);
            for _ in 0..SWEEPS {
                choice.sweep(&g, MOST_ADDED, &mut random);
            }
            costs.push(choice.cost);
            // one of two rounds can gain little because of its order alone
            if costs.len() > 2 && costs[costs.len() - 3] - choice.cost < choice.cost / LITTLE {
                break;
            }
        }
        cx.counts.add_many("better step", choice.counts.better);
        cx.counts.add_many("other step at equal cost", choice.counts.equal);
        let (new, counts) = Rebuild::new(p).finish(&mut Picked { g, choice }, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// The needed nodes and the premises of all their steps, as far as these are
/// cheap to get, without those in `closed`, which they join.
fn to_close(g: &Graph, choice: &Choice, closed: &mut Vec<bool>) -> Vec<Node> {
    /// a premise that costs more will hardly be used
    const NEAR: u32 = 50;
    closed.resize(g.nodes.len(), false);
    let mut new = vec![];
    for n in (0..g.nodes.len() as Node).filter(|&n| choice.is_needed(n)) {
        let near = g.steps_of(n).flat_map(|(_, s)| s.premises()).filter(|&a| choice.price(a) <= NEAR);
        for a in near.chain([n]) {
            if !std::mem::replace(&mut closed[a as usize], true) {
                new.push(a);
            }
        }
    }
    new
}

struct Picked {
    g: Graph,
    choice: Choice,
}

impl Rewrite for Picked {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        if r.p.rule(i).is_definition() {
            return Ok(None);
        }
        let node = self.g.node_of[i as usize];
        let first = self.g.nodes[node as usize].thm;
        if first != i {
            return r.image(self, first).map(Some);
        }
        let step = self.g.steps[self.choice.step[node as usize] as usize];
        let mut premises = [NONE; 2];
        let mut n = 0;
        for a in step.premises() {
            let a = self.g.nodes[a as usize].thm;
            premises[n] = r.image(self, a)?;
            n += 1;
        }
        if let Some(pairs) = self.g.terms_of(&step) {
            let pairs: Vec<(Tm, Tm)> = pairs.iter().map(|&(v, t)| (v, r.p.named(t))).collect();
            return r.inst(premises[0], &pairs).map(Some);
        }
        match (step.rule, step.thm) {
            (None, _) => Ok(Some(premises[0])),
            (Some(rule), NONE) => r.apply(rule, &premises[..n]).map(Some),
            (Some(_), i) => r.same_rule(i, &premises[..n]).map(Some),
        }
    }
}

#[cfg(test)]
mod tests;
