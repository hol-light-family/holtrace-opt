//! Does not prove again what an earlier theorem says already.
//!
//! A theorem is replaced by an earlier one with the same conclusion and not
//! more hypotheses, or by an instance, in terms and types, of an earlier
//! theorem without hypotheses. That costs up to two inferences, `INST_TYPE`
//! and `INST`, and saves the part of the proof that is there only for this
//! theorem, which the dominator tree tells. If the earlier theorem is in
//! that part, its own proof has to stay.
//!
//! Only theorems with smaller numbers are used, so nothing becomes circular.
//!
//! Earlier theorems are found with a discrimination tree over their
//! statements. A search visits a limited number of its nodes, and there is a
//! limit for all searches together, so the time is linear.
//!
//! The theorems are taken in batches. All of a batch look for an earlier
//! theorem among those before the batch, on several threads; then, one by
//! one, among those of the batch. The size of the batches is fixed, so the
//! number of threads does not change the result.

use crate::analysis::{dominators, Budget, Dominators, Index, Instance, Matcher};
use crate::outline::Outline;
use crate::pass::{Context, OptionSpec, Pass, Value};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::{in_batches, Bits, FastMap, NONE};
use inspect::{Hyps, Proof, Result, Rule, Thm, Tm, NO_HYPS};

pub struct Share;

impl Pass for Share {
    fn name(&self) -> &'static str {
        "share"
    }
    fn about(&self) -> &'static str {
        "uses a theorem, or an instance of one, instead of proving it again; helps every proof"
    }
    fn options(&self) -> &'static [OptionSpec] {
        &[OptionSpec { name: "effort", default: Value::Int(3000), about: "steps in the index for each search" }]
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let effort = cx.int("effort").max(0) as usize;
        let mut found = find(p, &dominators(p, o), effort, cx.threads);
        let (new, counts) = Rebuild::new(p).finish(&mut found, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// Steps of the search for each theorem, on average. This is above what
/// proofs of machine code need without a limit, 270 to 430 in three of them.
/// It stops the search where very many statements match.
const AVERAGE: usize = 600;

/// largest statement, in term nodes, that is used for instances
const MAX_SIZE: u32 = 1000;

/// An earlier theorem that gives another one.
#[derive(Clone)]
struct Source {
    thm: Thm,
    instance: Instance,
}

struct Found(FastMap<Thm, Source>);

impl Rewrite for Found {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        let Some(s) = self.0.get(&i).cloned() else { return Ok(None) };
        let th = r.image(self, s.thm)?;
        let th = s.instance.apply(r, th)?;
        if !r.proves(th, i) {
            r.counts.add("instance is not the theorem");
            return Ok(None);
        }
        r.counts.add(if s.instance.steps() == 0 { "same theorem" } else { "instance of a theorem" });
        Ok(Some(th))
    }
}

/// Earlier theorems, to find one with the same conclusion as a new theorem
/// and not more hypotheses.
///
/// A proof can have ten thousands of theorems with the conclusion F and
/// different hypotheses. So they are sorted by their last hypothesis as
/// well, which has to be one of the new theorem's.
struct Statements {
    /// conclusions that have occurred
    concls: Bits,
    /// the latest theorem for a conclusion and a last hypothesis, or NONE
    latest: FastMap<(Tm, Tm), Thm>,
    /// the one before it, if there is one
    previous: FastMap<Thm, Thm>,
}

impl Statements {
    fn new(p: &Proof) -> Self {
        Statements { concls: Bits::new(p.term_count()), latest: FastMap::default(), previous: FastMap::default() }
    }

    fn find(&self, p: &Proof, hyps: Hyps, concl: Tm, effort: usize) -> Option<Thm> {
        if !self.concls.get(concl) {
            return None;
        }
        let last = [NONE].iter().chain(p.hyps(hyps));
        let latest = last.filter_map(|&h| self.latest.get(&(concl, h)).copied());
        let all = latest.flat_map(|i| std::iter::successors(Some(i), |i| self.previous.get(i).copied()));
        all.take(effort).find(|&i| p.hyps_subset(p.hyps_id(i), hyps))
    }

    fn insert(&mut self, p: &Proof, i: Thm, concl: Tm) {
        self.concls.set(concl);
        let last = p.hyps(p.hyps_id(i)).last().copied().unwrap_or(NONE);
        if let Some(j) = self.latest.insert((concl, last), i) {
            self.previous.insert(i, j);
        }
    }
}

/// theorems that are looked up at the same time
const BATCH: usize = 2048;

/// The best source for a theorem that a search has found so far.
#[derive(Default)]
struct Best {
    source: Option<Source>,
    /// the inferences that it saves
    gain: u32,
}

struct Finder<'a> {
    p: &'a Proof,
    tree: &'a Dominators,
    /// nameless conclusions of all theorems
    concls: Vec<Tm>,
    matcher: Matcher,
}

impl Finder<'_> {
    /// The inferences that disappear if `j` is used for `i`.
    fn saved(&self, i: Thm, j: Thm) -> u32 {
        self.tree.owned(i) - if self.tree.dominates(i, j) { self.tree.owned(j) } else { 0 }
    }
    fn may_change(&self, i: Thm) -> bool {
        !self.p.rule(i).is_fixed()
    }

    /// Looks for better instances. Returns the steps that this took.
    fn search(&self, index: &Index, i: Thm, budget: usize, best: &mut Best) -> usize {
        // no instance is cheaper than one step
        let enough = |gain: u32| gain + 1 >= self.tree.owned(i);
        if !self.may_change(i) || enough(best.gain) {
            return 0;
        }
        let concl = self.concls[i as usize];
        index.search(self.p, concl, budget, &mut |j| {
            let Some(instance) = self.matcher.instance(self.p, self.concls[j as usize], concl) else { return false };
            let gain = self.saved(i, j).saturating_sub(instance.steps());
            if gain > best.gain {
                *best = Best { source: Some(Source { thm: j, instance }), gain };
            }
            enough(best.gain)
        })
    }
}

/// What is known before a batch.
struct Known {
    statements: Statements,
    index: Index,
    budget: Budget,
    /// steps for each search of the batch
    each: usize,
}

/// Finds a source for every theorem that has one and gains by it.
fn find(p: &mut Proof, tree: &Dominators, effort: usize, threads: usize) -> Found {
    let concls: Vec<Tm> = (0..p.len()).map(|i| p.sequent(i).1).collect();
    let f = Finder { p, tree, concls, matcher: Matcher::new(p) };
    let p = f.p;
    // one REFL proves an equation of equal sides
    let is_refl = |i: Thm| p.dest_eq(f.concls[i as usize]).is_some_and(|(l, r)| l == r);
    let theorems: Vec<Thm> = (0..p.len()).filter(|&i| !is_refl(i)).collect();
    let mut found = FastMap::default();

    let look = |k: &Known, _: &mut (), &i: &Thm| {
        let mut best = Best::default();
        let mut steps = 0;
        // an equal statement is found again below
        if k.statements.find(p, p.hyps_id(i), f.concls[i as usize], effort).is_none() {
            steps = f.search(&k.index, i, k.each, &mut best);
        }
        (best, steps)
    };
    let next = |k: &mut Known, batch: &[Thm], results: Vec<(Best, usize)>, next: &[Thm]| {
        // general theorems of this batch
        let mut general = vec![];
        let mut recent = Index::default();
        for (&i, (mut best, steps)) in batch.iter().zip(results) {
            k.budget.spend(steps);
            let (hyps, concl) = (p.hyps_id(i), f.concls[i as usize]);
            if let Some(j) = k.statements.find(p, hyps, concl, effort).filter(|_| f.may_change(i)) {
                if f.saved(i, j) > 0 {
                    found.insert(i, Source { thm: j, instance: Instance::default() });
                }
                continue; // whoever could use i can use j
            }
            k.statements.insert(p, i, concl);
            k.budget.spend(f.search(&recent, i, k.each, &mut best));
            if let Some(s) = best.source {
                found.insert(i, s);
                continue; // instances of i are instances of its source
            }
            let has_vars = p.has_vars(concl) || p.has_type_vars(concl);
            if has_vars && hyps == NO_HYPS && p.rule(i) != Rule::Inst && p.tree_size(concl) <= MAX_SIZE {
                recent.insert(p, concl, i);
                general.push(i);
            }
        }
        general.into_iter().for_each(|i| k.index.insert(p, f.concls[i as usize], i));
        k.each = k.budget.each(next.len(), effort);
    };
    let nothing = Known { statements: Statements::new(p), index: Index::default(), budget: Budget::new(AVERAGE), each: 0 };
    in_batches(threads, BATCH, &theorems, nothing, || (), look, next);
    Found(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{assume_eq, fuzz, run, run_on};

    #[test]
    fn keeps_random_proofs_right() {
        fuzz(&Share, 0..2000, 150, 0);
    }

    #[test]
    fn a_theorem_with_more_hypotheses_is_not_proved() {
        let (before, after) = run_on(&Share, |p, [x, y, z]| {
            let (a, b) = (assume_eq(p, x, y)?, assume_eq(p, y, z)?);
            let direct = p.trans(a, b)?;
            // x = z again, from y to w and back
            let w = p.primed(x);
            let (there, back) = (assume_eq(p, y, w)?, assume_eq(p, w, y)?);
            let th = p.trans(a, there)?;
            let th = p.trans(th, back)?;
            Ok(vec![direct, p.trans(th, b)?])
        });
        assert_eq!((before.proof.len(), after.proof.len()), (8, 3));
    }

    /// Proves `(\x. (\x. x) x) x = x` in three steps, and from it the instance
    /// for a proposition by `n` assumed equations. Returns the inferences
    /// before and after the pass.
    fn instance_in_steps(n: usize) -> (u32, u32) {
        let (before, after) = run_on(&Share, |p, [x, ..]| {
            let id = p.abs(x, x);
            let inner = p.app(id, x);
            let outer = p.abs(x, inner);
            let outer = p.app(outer, x);
            let (a, b) = (p.beta(outer)?, p.beta(inner)?);
            let general = p.trans(a, b)?;
            let instance = p.inst_type(general, &[(p.type_of(x), p.bool_ty)])?;
            let (_, x) = p.dest_eq(p.concl(instance)).unwrap();
            let y = p.primed(x);
            let instance = p.inst(instance, &[(x, y)])?;
            // general = p1, p1 = p2, .., pn = instance
            let mut results = vec![];
            let (mut th, mut v) = (general, y);
            for k in 1..=n {
                v = p.primed(v);
                let next = if k == n { p.concl(instance) } else { v };
                let eq = assume_eq(p, p.concl(th), next)?;
                th = p.eq_mp(eq, th)?;
                results.push(eq);
            }
            results.push(th);
            Ok(results)
        });
        (before.proof.len(), after.proof.len())
    }

    #[test]
    fn an_instance_must_save_more_than_it_costs() {
        // the general theorem has to stay for INST_TYPE and INST
        for n in 1..6 {
            let (before, after) = instance_in_steps(n);
            assert_eq!(before as usize, 3 + 2 * n);
            assert_eq!(after as usize, 3 + n + n.min(2));
        }
    }

    #[test]
    fn the_cheapest_instance_counts() {
        let (before, after) = run_on(&Share, |p, [x, ..]| {
            let n = p.name("x");
            let b = p.var(n, p.bool_ty);
            // (\x. x) x = x for any type, and again for propositions
            let mut results = vec![];
            for v in [x, b] {
                let id = p.abs(v, v);
                let t = p.app(id, v);
                results.push(p.beta(t)?);
            }
            // an instance of both, in two steps
            let y = p.primed(b);
            let goal = p.subst(&[(b, y)], p.concl(results[1]));
            let (there, back) = (assume_eq(p, p.concl(results[1]), y)?, assume_eq(p, y, goal)?);
            let th = p.eq_mp(there, results[1])?;
            results.extend([there, back, p.eq_mp(back, th)?]);
            Ok(results)
        });
        // INST of the second, not INST_TYPE and INST of the first
        assert_eq!((before.proof.len(), after.proof.len()), (6, 5));
    }

    /// An axiom that is a theorem stays an axiom.
    #[test]
    fn axioms_stay() {
        let (before, after) = run_on(&Share, |p, [x, ..]| {
            let id = p.abs(x, x);
            let t = p.app(id, x);
            let th = p.beta(t)?;
            Ok(vec![th, p.axiom(p.concl(th))?])
        });
        for state in [before, after] {
            assert_eq!(state.proof.rule(state.outline.named[1].0), Rule::Axiom);
        }
    }

    /// The theorems `H |- x = x` for all sets H of four hypotheses.
    #[test]
    fn finds_theorems_with_fewer_hypotheses() {
        let mut p = Proof::new();
        let mut assume = |s: &str| {
            let n = p.name(s);
            let v = p.var(n, p.bool_ty);
            p.assume(v).unwrap()
        };
        let assumed = ["a", "b", "c", "d"].map(&mut assume);
        let x = assume("x");
        let x = p.refl(p.concl(x)).unwrap();
        let all: Vec<Thm> = (0..16)
            .map(|set| {
                let chosen = (0..4).filter(|k| set >> k & 1 == 1).map(|k| assumed[k]);
                chosen.fold(x, |th, h| {
                    let e = p.deduct(h, th).unwrap();
                    p.eq_mp(e, h).unwrap()
                })
            })
            .collect();
        let concl = p.sequent(x).1;
        for some in 0..1 << 8 {
            // the sets 3, 6, 9, .., 24 modulo 16, those that are in `some`
            let known: Vec<Thm> = (0..8).filter(|k| some >> k & 1 == 1).map(|k| all[(3 * k + 3) % 16]).collect();
            let mut statements = Statements::new(&p);
            known.iter().for_each(|&i| statements.insert(&p, i, concl));
            for &i in &all {
                let fits = |&j: &Thm| p.hyps_subset(p.hyps_id(j), p.hyps_id(i));
                let found = statements.find(&p, p.hyps_id(i), concl, 100);
                assert_eq!(found.is_some(), known.iter().any(fits));
                assert!(found.iter().all(fits));
            }
        }
    }

    /// `|- (\x. x) y = y` and the same for another variable: the second is
    /// an instance of the first, whatever its own proof is.
    #[test]
    fn finds_instances() {
        let mut p = Proof::new();
        let bool_ty = p.bool_ty;
        let mut var = |s: &str| {
            let n = p.name(s);
            p.var(n, bool_ty)
        };
        let (x, y, z) = (var("x"), var("y"), var("z"));
        let id = p.abs(x, x);
        let mut detour = |to: Tm| {
            // SYM twice, to make the proof long
            let t = p.app(id, x);
            let th = p.beta(t).unwrap();
            let mut th = p.inst(th, &[(x, to)]).unwrap();
            for _ in 0..2 {
                let eq = p.eq_const(bool_ty);
                let eq = p.refl(eq).unwrap();
                let l = p.dest_eq(p.concl(th)).unwrap().0;
                let l = p.refl(l).unwrap();
                let e = p.mk_comb(eq, th).unwrap();
                let e = p.mk_comb(e, l).unwrap();
                th = p.eq_mp(e, l).unwrap();
            }
            th
        };
        let (a, b) = (detour(y), detour(z));
        let o = Outline { named: vec![(a, "a".into()), (b, "b".into())], ..Outline::default() };
        let (_, after) = run(&Share, &mut Context::new(&Share), &p, &o);
        // BETA and two instances
        assert_eq!(after.proof.len(), 3);
    }
}
