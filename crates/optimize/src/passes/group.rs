//! Shortens the INST lines of one theorem that have pairs in common.
//!
//! In a simulation, forty facts about memory are carried over the same ten
//! steps with one lemma. Each INST names the same ten states, and only the
//! address and the value differ:
//!
//! ```text
//!   INST [a := a1; v := v1; s0 := s204; ..; s10 := s214] lemma
//!   INST [a := a2; v := v2; s0 := s204; ..; s10 := s214] lemma
//! ```
//!
//! Instantiating the ten states once costs one more inference and saves ten
//! pairs in each line. `lemmas` arranges its instances like that, but
//! `lift` and `pick` choose the shortest proof, and there two INST in a row
//! are one too many. So this pass runs last. It uses the same
//! [`InstanceTree`] on all instances of one theorem.
//!
//! It helps every proof that reuses lemmas with many variables. The proof
//! gets longer and the file shorter.
//!
//! Sound because each instance is made by INST and compared with the old
//! statement. Cost: that of the instance trees, near linear in the pairs.

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::passes::common::{self, Instances, Plan, Way};
use crate::passes::lemmas::cost::Weights;
use crate::passes::lemmas::occurrences::Tally;
use crate::passes::lemmas::tree::{InstanceTree, Needed, Pool, Tables};
use inspect::util::FastMap;
use inspect::{Proof, Result, Thm, Tm};

pub struct Group;

impl Pass for Group {
    fn name(&self) -> &'static str {
        "group"
    }
    fn about(&self) -> &'static str {
        "instantiates what several INST of one theorem have in common only once; more inferences and fewer bytes; use it last"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let plan = Grouping {
            weights: Weights { inference: cx.inference_weight, ..Weights::default() },
            pool: Pool::default(),
            tables: Tables::default(),
            tally: Tally::default(),
        };
        common::run(p, o, cx, plan)
    }
}

struct Grouping {
    weights: Weights,
    pool: Pool,
    tables: Tables,
    tally: Tally,
}

impl Plan for Grouping {
    const COUNT: &'static str = "common instances";

    /// Decides on the common instances of `th`. If there are none, the INST
    /// stay as they are.
    fn plan(&mut self, p: &mut Proof, th: Thm, users: &[Thm]) -> Option<Instances> {
        let mut vars: Vec<Tm> = users.iter().flat_map(|&i| p.pairs(i)).map(|q| q.0).collect();
        vars.sort_unstable();
        vars.dedup();
        if vars.len() < 2 {
            return None;
        }
        // the trees compare nameless terms; the lines name the old ones
        let mut named: FastMap<Tm, Tm> = FastMap::default();
        let mut rows = vec![];
        for &i in users {
            let at = rows.len();
            rows.extend(&vars);
            for (v, x) in p.pairs(i) {
                let a = p.alpha(x);
                named.entry(a).or_insert(x);
                rows[at + vars.binary_search(&v).expect("it is in the list")] = a;
            }
        }
        let c = p.concl(th);
        let mut statement = p.hyps(p.hyps_id(th)).to_vec();
        statement.push(p.alpha(c));
        let mut free = vec![];
        self.tally.start();
        for &x in &statement {
            p.free_vars(x, &mut free);
            self.tally.add(p, x, 1.0);
        }
        self.tally.spread(p);
        free.sort_unstable();
        free.dedup();
        free.retain(|v| vars.binary_search(v).is_err());
        let occurrences: Vec<f64> = vars.iter().map(|&v| self.tally.times(v)).collect();
        let needed = Needed {
            width: vars.len(),
            rows: &rows,
            root: &vars,
            fixed: &free,
            occurrences: &occurrences,
            size: statement.iter().map(|&x| p.tree_size(x) as f64).sum(),
            derive: None,
            weights: &self.weights,
        };
        let tree = InstanceTree::build(p, &mut self.pool, &mut self.tables, needed);
        if tree.nodes.len() == 1 {
            return None;
        }
        let pairs = |from: &[Tm], to: &[Tm]| -> Vec<(Tm, Tm)> {
            let name = |x: Tm| named.get(&x).copied().unwrap_or(x);
            from.iter().zip(to).filter(|(v, x)| v != x).map(|(&v, &x)| (v, name(x))).collect()
        };
        let common = (0..tree.nodes.len())
            .map(|n| Way { from: tree.nodes[n].parent, pairs: pairs(tree.args(tree.nodes[n].parent), tree.args(n)) })
            .collect();
        let way = |k: usize| {
            let from = tree.node_of[k].expect("nothing is derived");
            Way { from, pairs: pairs(tree.args(from), tree.row(k)) }
        };
        let users = users.iter().enumerate().map(|(k, &i)| (i, way(k))).collect();
        Some(Instances { common, users })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::State;
    use crate::testing::{assert_same_theorems, random_proof};
    use inspect::Rule;

    #[test]
    fn random_proofs_keep_their_theorems() {
        for seed in 0..1000 {
            let (mut p, o) = random_proof(seed, 200);
            let mut before = State::new(&p, &o).unwrap();
            let mut cx = Context::new(&Group);
            cx.inference_weight = 0.0;
            let after = before.apply(&Group, &mut cx).unwrap();
            assert_same_theorems(&before, &after);
            p = after.proof;
            p.wake(1);
            assert!(!p.is_empty());
        }
    }

    /// Twenty instances of one theorem that differ in one of six variables.
    #[test]
    fn common_values_are_instantiated_once() {
        let mut p = Proof::new();
        let bool_ty = p.bool_ty;
        let var = |p: &mut Proof, s: String| {
            let name = p.name(&s);
            p.var(name, bool_ty)
        };
        let from: Vec<Tm> = (0..6).map(|k| var(&mut p, format!("v{k}"))).collect();
        let to: Vec<Tm> = (0..6).map(|k| var(&mut p, format!("w{k}"))).collect();
        let t = from[1..].iter().fold(from[0], |t, &v| p.eq(v, t));
        let th = p.refl(t).unwrap();
        let mut named = vec![];
        for k in 0..20 {
            let mut pairs: Vec<(Tm, Tm)> = from.iter().copied().zip(to.iter().copied()).collect();
            pairs[0].1 = var(&mut p, format!("x{k}"));
            named.push((p.inst(th, &pairs).unwrap(), format!("thm{k}")));
        }
        let o = Outline { named, ..Outline::default() };
        let mut before = State::new(&p, &o).unwrap();
        let mut cx = Context::new(&Group);
        let after = before.apply(&Group, &mut cx).unwrap();
        assert_same_theorems(&before, &after);
        assert_eq!(cx.counts.0.get("common instances"), Some(&1));
        let pairs = |p: &Proof| (0..p.len()).filter(|&i| p.rule(i) == Rule::Inst).map(|i| p.pairs(i).len()).sum::<usize>();
        assert_eq!((pairs(&before.proof), pairs(&after.proof)), (120, 25));
    }
}
