//! Moves every cut down to the place where its hypothesis is used.
//!
//! A tactic proof first proves `a |- goal` and cuts in the proof of `a` at
//! the end, so a chain of facts `a1`, `a2`, .. is spread along the proof of
//! the goal. This pass treats `cut(lemma, th)` as "`th` with `lemma` in place
//! of the assumption `a`" and carries the lemma down through the rules, as
//! long as only one premise needs it, to the last theorem with hypothesis
//! `a`; an `ASSUME a` is replaced by the lemma itself.
//!
//! A cut costs the same everywhere, so the proof gets little shorter. The
//! gain is that the derivation of a fact becomes a tree of its own, with few
//! hypotheses, in which later passes can find repetitions.
//!
//! The rules allow this because their conclusions do not depend on the
//! hypotheses. The exceptions are the places where a cut stops:
//! - `INST` and `INST_TYPE`, which would change the lemma as well,
//! - `ABS v`, if `v` is free in a hypothesis of the lemma,
//! - rules with two premises that both have the hypothesis,
//! - theorems with several uses, which must not be proved twice.
//!
//! Linear, except that hypotheses are looked up at every step.

use crate::analysis::uses;
use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::{Proof, Result, Rule, Thm, Tm};

pub struct Sink;

impl Pass for Sink {
    fn name(&self) -> &'static str {
        "sink"
    }
    fn about(&self) -> &'static str {
        "moves intermediate facts of tactic proofs to their uses, so that lemma extraction finds more repetitions"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let mut moves = Moves { uses: uses(p, o) };
        let (new, counts) = Rebuild::new(p).finish(&mut moves, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// A cut on its way down.
#[derive(Clone, Copy)]
struct Cut {
    /// the hypothesis, nameless
    hyp: Tm,
    /// new theorem that proves it
    lemma: Thm,
}

struct Moves {
    uses: Vec<u32>,
}

impl Rewrite for Moves {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        self.push(r, i, &[])
    }
}

impl Moves {
    /// The original theorem `i` with the cuts applied.
    fn with(&mut self, r: &mut Rebuild, i: Thm, cuts: &[Cut]) -> Result<Thm> {
        if cuts.is_empty() {
            return r.image(self, i);
        }
        let outer = r.set_owner(i);
        let new = if self.uses[i as usize] > 1 { None } else { self.push(r, i, cuts)? };
        let new = match new {
            Some(new) => new,
            None => {
                let th = r.image(self, i)?;
                apply(r, cuts, th)?
            }
        };
        r.set_owner(outer);
        Ok(new)
    }

    /// Theorem `i` with the cuts applied above it, or None if they stop here.
    fn push(&mut self, r: &mut Rebuild, i: Thm, cuts: &[Cut]) -> Result<Option<Thm>> {
        let new = match (r.p.rule(i), r.p.premises(i)) {
            (Rule::Assume, _) if !cuts.is_empty() => {
                r.counts.add("cut became a premise");
                cuts[0].lemma
            }
            (Rule::Abs, &[th]) => {
                let v = r.p.arg(i, 0);
                let (stay, down): (Vec<Cut>, Vec<Cut>) = cuts.iter().partition(|c| is_free_in_hyps(r.p, v, c.lemma));
                let th = self.with(r, th, &down)?;
                let new = r.same_rule(i, &[th])?;
                apply(r, &stay, new)?
            }
            // a cut whose equation is also used elsewhere stays an EQ_MP
            (rule, &[x, y]) => match r.dest_cut(i).filter(|_| self.uses[x as usize] == 1) {
                Some((lemma, th)) => self.push_cut(r, lemma, th, cuts)?,
                None => {
                    // DEDUCT_ANTISYM drops each conclusion from the hypotheses of the other side
                    let removed = |r: &mut Rebuild, i: Thm| (rule == Rule::Deduct).then(|| r.p.sequent(i).1);
                    let (from_x, from_y) = (removed(r, y), removed(r, x));
                    let s = Split::new(r.p, cuts, (x, from_x), (y, from_y));
                    let (x, y) = (self.with(r, x, &s.left)?, self.with(r, y, &s.right)?);
                    let new = r.same_rule(i, &[x, y])?;
                    apply(r, &s.both, new)?
                }
            },
            _ => return Ok(None),
        };
        Ok(Some(new))
    }

    /// `cut(lemma, th)` with the cuts applied above it: the lemma, with those
    /// that it needs, joins the others on their way into `th`.
    fn push_cut(&mut self, r: &mut Rebuild, lemma: Thm, th: Thm, cuts: &[Cut]) -> Result<Thm> {
        let hyp = r.p.sequent(lemma).1;
        let mut s = Split::new(r.p, cuts, (lemma, None), (th, Some(hyp)));
        if r.p.hyps_contain(r.p.hyps_id(th), hyp) {
            let lemma = self.with(r, lemma, &s.left)?;
            s.right.push(Cut { hyp, lemma });
        }
        let new = self.with(r, th, &s.right)?;
        apply(r, &s.both, new)
    }
}

/// Which premise needs which cut.
#[derive(Default)]
struct Split {
    left: Vec<Cut>,
    right: Vec<Cut>,
    both: Vec<Cut>,
}

impl Split {
    /// Each premise comes with a hypothesis that the rule removes from it.
    fn new(p: &Proof, cuts: &[Cut], x: (Thm, Option<Tm>), y: (Thm, Option<Tm>)) -> Split {
        let mut s = Split::default();
        for &c in cuts {
            let needs = |(i, removed): (Thm, Option<Tm>)| removed != Some(c.hyp) && p.hyps_contain(p.hyps_id(i), c.hyp);
            match (needs(x), needs(y)) {
                (true, true) => s.both.push(c),
                (true, false) => s.left.push(c),
                (false, true) => s.right.push(c),
                (false, false) => {}
            }
        }
        s
    }
}

/// Applies the cuts at `th`.
fn apply(r: &mut Rebuild, cuts: &[Cut], mut th: Thm) -> Result<Thm> {
    for c in cuts {
        th = r.cut(c.lemma, th)?;
    }
    Ok(th)
}

fn is_free_in_hyps(p: &Proof, v: Tm, i: Thm) -> bool {
    p.hyps(p.hyps_id(i)).iter().any(|&h| p.is_free(v, h))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{assume_eq, cut, fuzz, run_on};

    #[test]
    fn keeps_random_proofs_right() {
        fuzz(&Sink, 0..2000, 150, 0);
    }

    /// `f` gets `y = z |- y = z` and gives a theorem from it, and others that
    /// have to stay. Then `y = z` is cut, with a proof of three steps from
    /// `y = x` and `x = z`. Returns the inferences before and after the pass.
    fn sizes(f: impl FnOnce(&mut Proof, [Tm; 4], Thm) -> Result<(Thm, Vec<Thm>)>) -> (u32, u32) {
        let (before, after) = run_on(&Sink, |p, [x, y, z]| {
            let w = p.primed(x);
            let assumed = assume_eq(p, y, z)?;
            let (th, mut results) = f(p, [w, x, y, z], assumed)?;
            let (a, b) = (assume_eq(p, y, x)?, assume_eq(p, x, z)?);
            let lemma = p.trans(a, b)?;
            results.push(cut(p, lemma, th)?);
            Ok(results)
        });
        (before.proof.len(), after.proof.len())
    }

    #[test]
    fn a_lemma_takes_the_place_of_the_assumption() {
        // three steps for the lemma, and the cut and ASSUME are gone
        assert_eq!(sizes(|p, [w, ..], th| Ok((p.mk_abs(w, th)?, vec![]))), (7, 4));
        let left = |p: &mut Proof, [w, _, _, z]: [Tm; 4], th| {
            let other = assume_eq(p, z, w)?;
            Ok((p.trans(th, other)?, vec![]))
        };
        assert_eq!(sizes(left), (8, 5));
        let right = |p: &mut Proof, [w, _, y, _]: [Tm; 4], th| {
            let other = assume_eq(p, w, y)?;
            Ok((p.trans(other, th)?, vec![]))
        };
        assert_eq!(sizes(right), (8, 5));
    }

    #[test]
    fn a_variable_of_the_lemma_stops_a_cut() {
        assert_eq!(sizes(|p, [_, x, ..], th| Ok((p.mk_abs(x, th)?, vec![]))), (7, 7));
    }

    #[test]
    fn deduct_antisym_needs_one_cut() {
        // y = z |- (\w. y) = (\w. z) with y = z |- y = z: the first loses the
        // hypothesis, so only the second needs the lemma
        let f = |p: &mut Proof, [w, ..]: [Tm; 4], th| {
            let abs = p.mk_abs(w, th)?;
            Ok((p.deduct(abs, th)?, vec![]))
        };
        assert_eq!(sizes(f), (8, 6));
    }

    /// `\w w' w'' w'''. y = z`
    fn long(p: &mut Proof, mut w: Tm, mut th: Thm) -> Result<Thm> {
        for _ in 0..4 {
            th = p.mk_abs(w, th)?;
            w = p.primed(w);
        }
        Ok(th)
    }

    #[test]
    fn shared_theorems_are_proved_once() {
        let f = |p: &mut Proof, [w, ..]: [Tm; 4], th| {
            let th = long(p, w, th)?;
            Ok((th, vec![th]))
        };
        assert_eq!(sizes(f), (10, 10));
    }

    #[test]
    fn a_cut_with_a_shared_equation_stays() {
        let (before, after) = run_on(&Sink, |p, [x, y, z]| {
            let w = p.primed(x);
            let th = assume_eq(p, y, z)?;
            let th = long(p, w, th)?;
            let (a, b) = (assume_eq(p, y, x)?, assume_eq(p, x, z)?);
            let lemma = p.trans(a, b)?;
            let eq = p.deduct(lemma, th)?;
            Ok(vec![p.eq_mp(eq, lemma)?, eq])
        });
        assert_eq!((before.proof.len(), after.proof.len()), (10, 10));
    }
}
