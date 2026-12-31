//! Proves every equation in the direction in which it is used.
//!
//! HOL Light derives `SYM` with three inferences: two congruences of `=` and
//! `EQ_MP`. Rewriting uses it a lot, and `CONV_RULE` on one side of an
//! equation costs the same. This pass turns the equations round nearer to
//! the leaves, where it is often free:
//!
//! ```text
//! SYM (TRANS a b)           = TRANS (SYM b) (SYM a)
//! SYM (MK_COMB f x)         = MK_COMB (SYM f) (SYM x)       ABS, INST, INST_TYPE likewise
//! SYM (DEDUCT_ANTISYM a b)  = DEDUCT_ANTISYM b a
//! SYM (cut lemma th)        = cut lemma (SYM th)
//! SYM (ASSUME (a = b))      = INST of [x = y] |- y = x, which is derived once
//! ```
//!
//! This is sound because `SYM` does not change the hypotheses. So a rule that
//! applies to its premises applies to them turned round as well, and gives
//! the same equation turned round.
//!
//! `EQ_MP` with a congruence of `=`, which is what `SYM` and `CONV_RULE` are
//! made of, becomes `TRANS (TRANS (SYM left) th) right`. And `EQT_ELIM th`,
//! that is `EQ_MP (SYM th) TRUTH`, uses an instance of `|- (t = T) = t` where
//! it costs more to turn `th` round. The pass derives this lemma, too.
//!
//! A theorem with several users keeps its direction. Those who want it the
//! other way round share a single `SYM`, or a second last step if that is
//! `INST` or `DEDUCT_ANTISYM`, with the premises turned round. (To follow who
//! wants what, and to turn shared theorems when all users want it, gave
//! longer proofs.)
//!
//! Linear in the size of the proof.

use crate::analysis::{trivial_equations, uses, Conv, Logic, Oriented};
use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{dest_cut, Rebuild, Rewrite};
use inspect::util::{Bits, FastMap, NONE};
use inspect::{Name, Proof, Result, Rule, Thm, Tm, Ty, NO_HYPS};

pub struct Orient;

impl Pass for Orient {
    fn name(&self) -> &'static str {
        "orient"
    }
    fn about(&self) -> &'static str {
        "proves equations in the direction in which they are used; helps proofs by rewriting and conversions"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let plan = Plan::new(p, o);
        let mut builder = Builder { flipped: vec![NONE; p.len() as usize], plan, sym: FastMap::default(), eqt_elim: None };
        let (new, counts) = Rebuild::new(p).finish(&mut builder, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// Inferences for `SYM`.
const SYM: f32 = 3.0;
/// Charge for turning a step round. A proof in the other direction does not
/// share lemmas with its copies in the old one.
const TURN: f32 = 0.1;

/// How to prove what is wanted.
enum Way {
    /// By the old rule, from premises that are flipped or not.
    Rule { flipped: bool },
    /// Several `TRANS`.
    Chain(Vec<Oriented>),
    /// An instance of `[x = y] |- y = x`.
    FlipAssume,
    /// The cut of this lemma.
    Cut(Thm, Oriented),
    /// `EQT_ELIM` of this theorem by `|- (t = T) = t`.
    EqtElim(Thm),
    /// `SYM` of the theorem as it was. Free for `t = t`, and one inference
    /// for `DEDUCT_ANTISYM`, see [`Rebuild::sym`].
    Sym,
}

struct Plan {
    uses: Vec<u32>,
    /// theorems `t = t`
    trivial: Bits,
    /// the constant for truth, NONE if the proof does not define it
    truth: Name,
    /// what each user pays to have a theorem flipped, beyond its old proof
    price: Vec<f32>,
}

impl Plan {
    fn new(p: &mut Proof, o: &Outline) -> Plan {
        let mut plan = Plan { uses: uses(p, o), trivial: trivial_equations(p), truth: Logic::new(p).truth, price: vec![] };
        for i in 0..p.len() {
            let price = plan.price(p, i);
            plan.price.push(price);
        }
        plan
    }

    /// The price for theorem `i`, given those of its premises.
    fn price(&self, p: &Proof, i: Thm) -> f32 {
        if self.trivial.get(i) {
            0.0
        } else if self.is_shared(i) {
            let turn = if is_cheap(p.rule(i)) { 1.0 } else { SYM };
            turn / self.uses[i as usize] as f32
        } else {
            self.turn_price(p, i).min(SYM)
        }
    }

    /// The price of proving `i` flipped instead of as it is.
    fn turn_price(&self, p: &Proof, i: Thm) -> f32 {
        let price = |i: Thm| self.price[i as usize];
        match (p.rule(i), p.premises(i)) {
            (Rule::Deduct | Rule::Assume, _) => 0.0,
            (Rule::Trans | Rule::Comb, &[a, b]) => TURN + price(a) + price(b),
            (Rule::Abs, &[a]) => TURN + price(a),
            // an instance can be an equation where the theorem is none
            // that cannot be flipped, so without the condition `Rebuild` would
            // refuse some steps
            (Rule::Inst | Rule::InstType, &[a]) if p.dest_eq(p.concl(a)).is_some() => price(a),
            (Rule::EqMp, _) => match (dest_cut(p, i), self.dest_conv(p, i)) {
                (Some((_, th)), _) => price(th),
                (_, Some(c)) => self.chain_price(&c.chain(true)) - self.chain_price(&c.chain(false)),
                _ => SYM,
            },
            _ => SYM,
        }
    }

    /// The price of a chain, given the theorems in it as they are.
    fn chain_price(&self, chain: &[Oriented]) -> f32 {
        let flipped = chain.iter().filter(|w| w.flipped).map(|w| self.price[w.thm as usize]);
        self.steps(chain) + flipped.sum::<f32>()
    }

    /// The number of `TRANS` in a chain.
    fn steps(&self, chain: &[Oriented]) -> f32 {
        chain.iter().filter(|w| !self.trivial.get(w.thm)).count().saturating_sub(1) as f32
    }

    /// The inferences of the `Conv` `i` in its old form that nobody else uses.
    fn old_conv_price(&self, p: &Proof, i: Thm) -> f32 {
        let once = |i: Thm| self.uses[i as usize] == 1;
        let e = p.arg(i, 0);
        let mut n = 1;
        if once(e) {
            let (f, x) = (p.arg(e, 0), p.arg(e, 1));
            n += 1 + once(f) as u32 + (self.trivial.get(x) && once(x)) as u32;
        }
        n as f32
    }

    fn is_shared(&self, i: Thm) -> bool {
        self.uses[i as usize] > 1
    }

    fn way(&self, p: &Proof, w: Oriented) -> Way {
        let i = w.thm;
        if !w.flipped {
            if let Some(c) = self.dest_conv(p, i) {
                let chain = c.chain(false);
                if self.chain_price(&chain) <= self.old_conv_price(p, i) {
                    return Way::Chain(chain);
                }
            } else if let Some(th) = self.dest_eqt_elim(p, i) {
                // one INST of the lemma, or this theorem's share of a SYM
                if self.price[th as usize] > 1.0 {
                    return Way::EqtElim(th);
                }
            }
            return Way::Rule { flipped: false };
        }
        let keep = self.is_shared(i) && !is_cheap(p.rule(i));
        if keep || self.trivial.get(i) || self.turn_price(p, i) >= SYM {
            return Way::Sym;
        }
        match (p.rule(i), p.premises(i)) {
            (Rule::Assume, _) => Way::FlipAssume,
            (Rule::Trans, &[a, b]) => Way::Chain(vec![Oriented::flipped(b), Oriented::flipped(a)]),
            (Rule::Comb | Rule::Abs | Rule::Inst | Rule::InstType, _) => Way::Rule { flipped: true },
            (Rule::EqMp, _) => match (dest_cut(p, i), self.dest_conv(p, i)) {
                (Some((lemma, th)), _) => Way::Cut(lemma, Oriented::flipped(th)),
                (_, Some(c)) => Way::Chain(c.chain(true)),
                _ => Way::Sym,
            },
            _ => Way::Sym,
        }
    }

    fn dest_conv(&self, p: &Proof, i: Thm) -> Option<Conv> {
        Conv::dest(p, &self.trivial, i)
    }

    /// If `i` is `EQ_MP (SYM th) TRUTH`: `th`.
    fn dest_eqt_elim(&self, p: &Proof, i: Thm) -> Option<Thm> {
        if p.rule(i) != Rule::EqMp {
            return None;
        }
        let (sym, truth) = (p.arg(i, 0), p.arg(i, 1));
        if p.hyps_id(truth) != NO_HYPS || !p.is_const(p.concl(truth), self.truth) {
            return None;
        }
        match self.dest_conv(p, sym)? {
            Conv { left, th, right: None } if self.trivial.get(th) => left,
            _ => None,
        }
    }
}

/// Rules that are worth repeating to have a theorem in both directions.
fn is_cheap(rule: Rule) -> bool {
    matches!(rule, Rule::Inst | Rule::InstType | Rule::Deduct)
}

struct Builder {
    plan: Plan,
    /// new flipped versions of the original theorems
    flipped: Vec<Thm>,
    /// `[x = y] |- y = x` for each type of `x`
    sym: FastMap<Ty, Thm>,
    /// `|- (t = T) = t`
    eqt_elim: Option<Thm>,
}

impl Rewrite for Builder {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        match self.plan.way(r.p, Oriented::plain(i)) {
            Way::Rule { .. } => Ok(None),
            way => self.build(r, i, way).map(Some),
        }
    }
}

impl Builder {
    fn get(&mut self, r: &mut Rebuild, w: Oriented) -> Result<Thm> {
        let i = w.thm;
        if !w.flipped {
            return r.image(self, i);
        }
        if self.flipped[i as usize] == NONE {
            let way = self.plan.way(r.p, w);
            let outer = r.set_owner(i);
            self.flipped[i as usize] = self.build(r, i, way)?;
            r.set_owner(outer);
        }
        Ok(self.flipped[i as usize])
    }

    fn build(&mut self, r: &mut Rebuild, i: Thm, way: Way) -> Result<Thm> {
        match way {
            Way::Rule { flipped } => {
                let old = r.p.premises(i).to_vec();
                let new = old.into_iter().map(|thm| self.get(r, Oriented { thm, flipped })).collect::<Result<Vec<_>>>()?;
                r.same_rule(i, &new)
            }
            Way::Chain(v) => {
                if r.p.rule(i) == Rule::EqMp {
                    r.counts.add(if v.len() == 3 { "CONV_RULE on both sides" } else { "SYM, or CONV_RULE on one side" });
                }
                let mut th = self.get(r, v[0])?;
                for &w in &v[1..] {
                    let next = self.get(r, w)?;
                    th = r.trans(th, next)?;
                }
                Ok(th)
            }
            Way::FlipAssume => self.flip_assume(r, r.p.concl(i)),
            Way::Cut(lemma, th) => {
                let (lemma, th) = (r.image(self, lemma)?, self.get(r, th)?);
                r.cut(lemma, th)
            }
            Way::EqtElim(th) => {
                r.counts.add("EQT_ELIM by a lemma");
                let (th, truth) = (r.image(self, th)?, r.image(self, r.p.arg(i, 1))?);
                self.eqt_elim(r, th, truth)
            }
            Way::Sym => {
                let th = r.image(self, i)?;
                r.sym(th)
            }
        }
    }

    /// `b = a` from the hypothesis `a = b`.
    fn flip_assume(&mut self, r: &mut Rebuild, eq: Tm) -> Result<Thm> {
        let (a, b) = sides(r.p, eq)?;
        let ty = r.p.type_of(a);
        let lemma = match self.sym.get(&ty) {
            Some(&lemma) => lemma,
            None => {
                let (n, x, y) = (r.p.name("A"), r.p.name("x"), r.p.name("y"));
                let any = r.p.type_var(n);
                let (x, y) = (r.p.var(x, any), r.p.var(y, any));
                let eq = r.p.eq(x, y);
                let th = r.infer(Rule::Assume, &[eq])?;
                let th = r.sym(th)?;
                let lemma = r.inst_type(th, &[(any, ty)])?;
                self.sym.insert(ty, lemma);
                lemma
            }
        };
        let (y, x) = sides(r.p, r.p.concl(lemma))?;
        r.inst(lemma, &[(x, a), (y, b)])
    }

    /// `q` from `th: q = T` and `truth: |- T`.
    fn eqt_elim(&mut self, r: &mut Rebuild, th: Thm, truth: Thm) -> Result<Thm> {
        let lemma = match self.eqt_elim {
            Some(lemma) => lemma,
            None => {
                let n = r.p.name("t");
                let t = r.p.var(n, r.p.bool_ty);
                let eq = r.p.eq(t, r.p.concl(truth));
                let back = r.infer(Rule::Assume, &[eq])?;
                let back = r.sym(back)?;
                let back = r.eq_mp(back, truth)?; // t = T |- t
                let there = r.infer(Rule::Assume, &[t])?;
                let there = r.infer(Rule::Deduct, &[there, truth])?; // t |- t = T
                *self.eqt_elim.insert(r.infer(Rule::Deduct, &[there, back])?)
            }
        };
        let (_, t) = sides(r.p, r.p.concl(lemma))?;
        let (q, _) = sides(r.p, r.p.concl(th))?;
        let eq = r.inst(lemma, &[(t, q)])?;
        r.eq_mp(eq, th)
    }
}

fn sides(p: &Proof, t: Tm) -> Result<(Tm, Tm)> {
    p.dest_eq(t).ok_or("not an equation".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::Shape;
    use crate::testing::logic::Deduction;
    use crate::testing::{assume_eq, cut, fuzz, run, run_on};

    #[test]
    fn keeps_random_proofs_right() {
        // [x = y] |- y = x takes six inferences, and one for each type
        fuzz(&Orient, 0..2000, 150, 8);
    }

    /// Runs the pass on the theorem that `f` proves from variables x, y, z.
    fn oriented(f: impl FnOnce(&mut Proof, [Tm; 3]) -> Result<Thm>) -> (Proof, Thm) {
        let (_, after) = run_on(&Orient, |p, vars| Ok(vec![f(p, vars)?]));
        (after.proof, after.outline.named[0].0)
    }

    /// From `a = b`, by `left: a = c` and `right: b = d`: `c = d`.
    fn conv_rule(p: &mut Proof, left: Thm, right: Thm, th: Thm) -> Result<Thm> {
        let (a, _) = sides(p, p.concl(th))?;
        let eq = p.eq_const(p.type_of(a));
        let eq = p.refl(eq)?;
        let e = p.mk_comb(eq, left)?;
        let e = p.mk_comb(e, right)?;
        p.eq_mp(e, th)
    }

    /// SYM as HOL Light does it, whatever `th` is.
    fn sym(p: &mut Proof, th: Thm) -> Result<Thm> {
        let (a, _) = sides(p, p.concl(th))?;
        let a = p.refl(a)?;
        conv_rule(p, th, a, a)
    }

    /// SYM of what `f` proves from `y = z`: is the last step a cut now, and
    /// if not, which rule is it?
    fn last_step(f: impl FnOnce(&mut Proof, [Tm; 3], Thm) -> Result<Thm>) -> Option<Rule> {
        let (p, th) = oriented(|p, [x, y, z]| {
            let th = assume_eq(p, y, z)?;
            let th = f(p, [x, y, z], th)?;
            sym(p, th)
        });
        dest_cut(&p, th).is_none().then(|| p.rule(th))
    }

    #[test]
    fn sym_moves_below_every_rule() {
        // an instance of [x = y] |- y = x
        assert_eq!(last_step(|_, _, th| Ok(th)), Some(Rule::Inst));
        let trans = |p: &mut Proof, [x, _, z]: [Tm; 3], th| {
            let other = assume_eq(p, z, x)?;
            p.trans(th, other)
        };
        assert_eq!(last_step(trans), Some(Rule::Trans));
        let comb = |p: &mut Proof, [x, ..]: [Tm; 3], th| {
            let f = p.abs(x, x);
            let f = p.refl(f)?;
            p.mk_comb(f, th)
        };
        assert_eq!(last_step(comb), Some(Rule::Comb));
        assert_eq!(last_step(|p, [x, ..], th| p.mk_abs(x, th)), Some(Rule::Abs));
        assert_eq!(last_step(|p, [x, y, _], th| p.inst(th, &[(y, x)])), Some(Rule::Inst));
        let inst_type = |p: &mut Proof, [x, ..]: [Tm; 3], th| {
            let ty = p.type_of(x);
            p.inst_type(th, &[(ty, p.bool_ty)])
        };
        assert_eq!(last_step(inst_type), Some(Rule::InstType));
        let deduct = |p: &mut Proof, [x, _, z]: [Tm; 3], th| {
            let other = assume_eq(p, z, x)?;
            p.deduct(th, other)
        };
        assert_eq!(last_step(deduct), Some(Rule::Deduct));
        let cut = |p: &mut Proof, [x, y, z]: [Tm; 3], th| {
            let (a, b) = (assume_eq(p, y, x)?, assume_eq(p, x, z)?);
            let lemma = p.trans(a, b)?;
            cut(p, lemma, th)
        };
        assert_eq!(last_step(cut), None);
        let conv = |p: &mut Proof, [x, y, z]: [Tm; 3], th| {
            let w = p.primed(x);
            let (left, right) = (assume_eq(p, y, x)?, assume_eq(p, z, w)?);
            conv_rule(p, left, right, th)
        };
        assert_eq!(last_step(conv), Some(Rule::Trans));
    }

    #[test]
    fn sym_of_sym_disappears() {
        let (p, th) = oriented(|p, [x, y, _]| {
            let a = assume_eq(p, x, y)?;
            let b = sym(p, a)?;
            sym(p, b)
        });
        assert_eq!((p.len(), p.rule(th)), (1, Rule::Assume));
    }

    #[test]
    fn conv_rule_becomes_trans() {
        // from x = y and y = z by a congruence of = to x = z
        let (p, th) = oriented(|p, [x, y, z]| {
            let (a, b) = (assume_eq(p, x, y)?, assume_eq(p, y, z)?);
            let x = p.refl(x)?;
            conv_rule(p, x, b, a)
        });
        assert_eq!((p.len(), p.rule(th)), (3, Rule::Trans));
    }

    #[test]
    fn a_theorem_wanted_in_both_directions_is_proved_once() {
        let (before, after) = run_on(&Orient, |p, [x, y, z]| {
            let (a, b) = (assume_eq(p, x, y)?, assume_eq(p, y, z)?);
            let mut th = p.trans(a, b)?;
            for _ in 0..8 {
                let w = p.primed(x);
                th = p.mk_abs(w, th)?;
            }
            Ok(vec![th, sym(p, th)?])
        });
        assert_eq!(after.proof.len(), before.proof.len());
    }

    /// The inferences before and after the pass.
    fn sizes(f: impl FnOnce(&mut Proof, [Tm; 3]) -> Result<Vec<Thm>>) -> (u32, u32) {
        let (before, after) = run_on(&Orient, f);
        (before.proof.len(), after.proof.len())
    }

    #[test]
    fn users_share_a_sym() {
        // from x = z', x = z'', .. to y = z', y = z'', ..
        let f = |p: &mut Proof, [x, y, z]: [Tm; 3]| {
            let (a, b) = (assume_eq(p, x, z)?, assume_eq(p, z, y)?);
            let left = p.trans(a, b)?;
            let (mut v, mut results) = (z, vec![]);
            for _ in 0..4 {
                v = p.primed(v);
                let (th, right) = (assume_eq(p, x, v)?, p.refl(v)?);
                // others need v = v as well
                results.extend([conv_rule(p, left, right, th)?, right]);
            }
            Ok(results)
        };
        // one SYM with five inferences, and each time TRANS instead of four
        assert_eq!(sizes(f), (3 + 4 * 6, 3 + 5 + 4 * 3));
    }

    #[test]
    fn a_side_that_is_hard_to_turn_stays() {
        // BETA has no other direction
        let f = |p: &mut Proof, [x, y, z]: [Tm; 3]| {
            let right = p.refl(z)?;
            let mut change = |v| {
                let id = p.abs(v, v);
                let t = p.app(id, v);
                let (left, th) = (p.beta(t)?, assume_eq(p, t, z)?);
                conv_rule(p, left, right, th)
            };
            Ok(vec![change(x)?, change(y)?])
        };
        // only the second REFL of = goes away
        assert_eq!(sizes(f), (1 + 2 * 6, 2 * 6));
    }

    #[test]
    fn an_instance_is_made_in_both_directions() {
        let f = |p: &mut Proof, [x, y, z]: [Tm; 3]| {
            let (a, b) = (assume_eq(p, x, y)?, assume_eq(p, y, z)?);
            let eq = p.deduct(a, b)?;
            let th = p.inst(eq, &[(z, x)])?;
            Ok(vec![th, sym(p, th)?])
        };
        // DEDUCT_ANTISYM and INST instead of five inferences for SYM
        assert_eq!(sizes(f), (4 + 5, 4 + 2));
    }

    /// `q = T |- q` for several q, where the equations are needed as well: an
    /// instance of `|- (t = T) = t` is cheaper than each SYM.
    #[test]
    fn eqt_elim_by_a_lemma() {
        // the name of T does not matter
        for mut d in [Deduction::default(), Deduction::with_truth("true")] {
            let truth = d.lemma(Shape::Truth);
            let q = d.p.name("q");
            let mut q = d.p.var(q, d.p.bool_ty);
            let mut named = vec![];
            for _ in 0..10 {
                q = d.p.primed(q);
                let eq = d.p.eq(q, d.concl(truth));
                let eq = d.p.assume(eq).unwrap();
                let back = d.sym(eq);
                named.extend([eq, d.p.eq_mp(back, truth).unwrap()].map(|th| (th, "th".to_owned())));
            }
            let (before, after) = run(&Orient, &mut Context::new(&Orient), &d.p, &Outline { named, ..Outline::default() });
            // one INST instead of five inferences for SYM, and nine for the lemma
            assert_eq!(before.proof.len() - after.proof.len(), 10 * 4 - 9);
        }
    }

    #[test]
    fn eqt_elim_turns_an_equation_if_that_is_free() {
        let mut d = Deduction::default();
        let truth = d.lemma(Shape::Truth);
        let [a, b] = ["a", "b"].map(|s| {
            let n = d.p.name(s);
            let v = d.p.var(n, d.p.bool_ty);
            d.p.assume(v).unwrap()
        });
        // a = T from a = b and b = T
        let (ab, bt) = (d.p.deduct(a, b).unwrap(), d.p.deduct(b, truth).unwrap());
        let eq = d.p.trans(ab, bt).unwrap();
        let back = d.sym(eq);
        let th = d.p.eq_mp(back, truth).unwrap();
        let o = Outline { named: vec![(th, "a".into())], ..Outline::default() };
        let (before, after) = run(&Orient, &mut Context::new(&Orient), &d.p, &o);
        assert_eq!(before.proof.len() - after.proof.len(), 5);
    }
}
