//! `CONJ` and `GEN` without INST.
//!
//! HOL Light's `CONJ` and `GEN` are instances of a lemma, so they write the
//! whole statement that they prove:
//!
//! ```text
//! CONJ:  [p] |- q = (p /\ q)          INST p := a, q := b
//! GEN:   |- (P = (\x. T)) = (!) P     INST P := \x. a
//! ```
//!
//! For theorems a and b, `DEDUCT_ANTISYM` gives `T = a` and `T = b`, and
//! congruence the rest. No line of it has a term about a or b:
//!
//! ```text
//! CONJ:  (T /\ T) = (a /\ b)          EQ_MP with |- T /\ T
//! GEN:   (!x. T) = (!x. a)            EQ_MP with |- !x. T
//! ```
//!
//! That is as many inferences as before. If a is a conjunction or a
//! quantified theorem itself and nobody else needs it, `T = a` comes from
//! `T = (T /\ T)` or `T = (!x. T)` by the same congruence and `TRANS`.
//!
//! The lemmas and the connectives are found by what they say. Linear.

use crate::analysis::{uses, Lemmas, Logic, Shape};
use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::FastMap;
use inspect::{Proof, Result, Rule, Term, Thm, Tm, Ty};

pub struct Truth;

impl Pass for Truth {
    fn name(&self) -> &'static str {
        "truth"
    }
    fn about(&self) -> &'static str {
        "proves conjunctions and quantified theorems by congruence from T, so that no INST writes their terms; for after detours"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let logic = Logic::new(p);
        let lemmas = Lemmas::new(p, &logic);
        let mut builder = Builder { uses: uses(p, o), lemmas, equal: FastMap::default(), both: None, all: FastMap::default() };
        let (new, counts) = Rebuild::new(p).finish(&mut builder, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// How a theorem was introduced.
#[derive(Clone, Copy)]
enum Form {
    /// from the theorems for both sides
    Conj(Thm, Thm),
    /// from `[p] |- p`, for this p, and the theorem for the right side
    ConjAssumed(Tm, Thm),
    /// over this variable
    Gen(Tm, Thm),
}

struct Builder {
    uses: Vec<u32>,
    lemmas: Lemmas,
    /// `T = p` for original theorems p
    equal: FastMap<Thm, Thm>,
    /// `|- T /\ T`
    both: Option<Thm>,
    /// `|- !x. T` for each type of x
    all: FastMap<Ty, Thm>,
}

impl Rewrite for Builder {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        let Some(form) = self.form(r.p, i) else { return Ok(None) };
        let e = self.congruence(r, form)?;
        let start = match form {
            Form::Gen(v, _) => self.all(r, r.p.type_of(v))?,
            _ => self.both(r)?,
        };
        r.counts.add("CONJ and GEN without INST");
        r.eq_mp(e, start).map(Some)
    }
}

impl Builder {
    fn form(&self, p: &Proof, i: Thm) -> Option<Form> {
        self.lemmas.get(Shape::Truth)?;
        if p.rule(i) != Rule::EqMp {
            return None;
        }
        let (e, th) = (p.premises(i)[0], p.premises(i)[1]);
        if let Some((a, lemma)) = crate::rebuild::dest_cut(p, e) {
            return (self.lemmas.is(lemma, Shape::Conj) && p.hyps(p.hyps_id(lemma)).len() == 1).then_some(Form::Conj(a, th));
        }
        if self.lemmas.is(e, Shape::Conj) {
            // the hypothesis is nameless; the left side of p /\ q says the same
            let (_, both) = p.dest_eq(p.concl(e))?;
            let Term::App { fun, .. } = p.term(both) else { return None };
            let Term::App { arg, .. } = p.term(fun) else { return None };
            return Some(Form::ConjAssumed(arg, th));
        }
        if self.lemmas.is(e, Shape::Gen) && p.rule(th) == Rule::Abs {
            let eqt = p.premises(th)[0];
            if p.rule(eqt) == Rule::Deduct && self.is_truth(p, p.premises(eqt)[1]) {
                return Some(Form::Gen(p.arg(th, 0), p.premises(eqt)[0]));
            }
        }
        None
    }

    fn is_truth(&self, p: &Proof, i: Thm) -> bool {
        self.lemmas.get(Shape::Truth).is_some_and(|l| p.concl(l.thm) == p.concl(i) && p.hyps(p.hyps_id(i)).is_empty())
    }

    fn truth(&mut self, r: &mut Rebuild) -> Result<Thm> {
        let truth = self.lemmas.get(Shape::Truth).ok_or("no theorem T")?.thm;
        r.image(self, truth)
    }

    /// `(T /\ T) = (a /\ b)` or `(!x. T) = (!x. a)`
    fn congruence(&mut self, r: &mut Rebuild, form: Form) -> Result<Thm> {
        let (f, x) = match form {
            Form::Gen(v, th) => {
                let all = self.all(r, r.p.type_of(v))?;
                let f = head(r.p, all, 1)?;
                let x = self.equal(r, th)?;
                (r.infer(Rule::Refl, &[f])?, r.infer(Rule::Abs, &[v, x])?)
            }
            Form::Conj(_, b) | Form::ConjAssumed(_, b) => {
                let a = match form {
                    Form::Conj(a, _) => self.equal(r, a)?,
                    Form::ConjAssumed(t, _) => {
                        let (truth, a) = (self.truth(r)?, r.infer(Rule::Assume, &[t])?);
                        r.infer(Rule::Deduct, &[truth, a])?
                    }
                    Form::Gen(..) => unreachable!(),
                };
                let both = self.both(r)?;
                let f = head(r.p, both, 2)?;
                let f = r.infer(Rule::Refl, &[f])?;
                (r.infer(Rule::Comb, &[f, a])?, self.equal(r, b)?)
            }
        };
        r.infer(Rule::Comb, &[f, x])
    }

    /// `T = p` for the original theorem p.
    fn equal(&mut self, r: &mut Rebuild, i: Thm) -> Result<Thm> {
        if let Some(&e) = self.equal.get(&i) {
            return Ok(e);
        }
        let truth = self.truth(r)?;
        let form = if self.uses[i as usize] == 1 { self.form(r.p, i) } else { None };
        let e = match form {
            Some(form) => {
                let start = match form {
                    Form::Gen(v, _) => self.all(r, r.p.type_of(v))?,
                    _ => self.both(r)?,
                };
                let start = r.infer(Rule::Deduct, &[truth, start])?;
                let e = self.congruence(r, form)?;
                r.infer(Rule::Trans, &[start, e])?
            }
            None => {
                let th = r.image(self, i)?;
                r.infer(Rule::Deduct, &[truth, th])?
            }
        };
        self.equal.insert(i, e);
        Ok(e)
    }

    fn both(&mut self, r: &mut Rebuild) -> Result<Thm> {
        if let Some(th) = self.both {
            return Ok(th);
        }
        let truth = self.truth(r)?;
        let lemma = self.lemmas.get(Shape::Conj).ok_or("no lemma for CONJ")?.clone();
        let th = r.image(self, lemma.thm)?;
        let t = r.p.concl(truth);
        let e = r.inst(th, &[(lemma.vars[0], t), (lemma.vars[1], t)])?;
        let e = r.cut(truth, e)?;
        Ok(*self.both.insert(r.eq_mp(e, truth)?))
    }

    fn all(&mut self, r: &mut Rebuild, ty: Ty) -> Result<Thm> {
        if let Some(&th) = self.all.get(&ty) {
            return Ok(th);
        }
        let truth = self.truth(r)?;
        let lemma = self.lemmas.get(Shape::Gen).ok_or("no lemma for GEN")?.clone();
        let th = r.image(self, lemma.thm)?;
        let pred = lemma.vars[0];
        let (a, _) = r.p.dest_fun(r.p.type_of(pred)).ok_or("the variable of GEN is no predicate")?;
        let th = r.inst_type(th, &[(a, ty)])?;
        let pred = r.p.subst_types(&[(a, ty)], pred);
        let x = r.p.name("x");
        let x = r.p.var(x, ty);
        let f = r.p.abs(x, r.p.concl(truth));
        let e = r.inst(th, &[(pred, f)])?;
        let refl = r.infer(Rule::Refl, &[f])?;
        let th = r.eq_mp(e, refl)?;
        self.all.insert(ty, th);
        Ok(th)
    }
}

/// The conclusion without its last n arguments.
fn head(p: &Proof, th: Thm, n: usize) -> Result<Tm> {
    let mut t = p.concl(th);
    for _ in 0..n {
        let Term::App { fun, .. } = p.term(t) else { return Err("a connective is missing".into()) };
        t = fun;
    }
    Ok(t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::logic::{random_deduction, Deduction};
    use crate::testing::{count, fuzz, fuzz_on, run};

    #[test]
    fn keeps_random_proofs_right() {
        fuzz(&Truth, 0..300, 150, 60);
        fuzz_on(&Truth, 0..1000, |seed| random_deduction(seed, 60), 60);
    }

    /// `[p, q] |- !x. p /\ (q /\ p)`: one INST for each constant theorem,
    /// none about p or q
    #[test]
    fn needs_no_instance_for_the_statement() {
        let mut d = Deduction::default();
        let b = d.p.bool_ty;
        let [p, q, x] = ["p", "q", "x"].map(|s| {
            let n = d.p.name(s);
            d.p.var(n, b)
        });
        let (p, q) = (d.p.assume(p).unwrap(), d.p.assume(q).unwrap());
        let th = d.conj(q, p);
        let th = d.conj(p, th);
        let truth = d.lemma(Shape::Truth);
        let eqt = d.p.deduct(th, truth).unwrap();
        let eqt = d.p.mk_abs(x, eqt).unwrap();
        let old = d.gen(x, th);
        let Term::App { arg: pred, .. } = d.p.term(d.p.concl(old)) else { panic!() };
        let gen = d.lemma(Shape::Gen);
        let Term::App { fun, .. } = d.p.term(d.p.concl(gen)) else { panic!() };
        let Term::App { arg, .. } = d.p.term(fun) else { panic!() };
        let Term::App { fun, .. } = d.p.term(arg) else { panic!() };
        let Term::App { arg: var, .. } = d.p.term(fun) else { panic!() };
        let (a, _) = d.p.dest_fun(d.p.type_of(var)).unwrap();
        let gen = d.p.inst_type(gen, &[(a, b)]).unwrap();
        let var = d.p.subst_types(&[(a, b)], var);
        let e = d.p.inst(gen, &[(var, pred)]).unwrap();
        let th = d.p.eq_mp(e, eqt).unwrap();
        let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
        let (before, after) = run(&Truth, &mut Context::new(&Truth), &d.p, &o);
        assert!(count(&after.proof, Rule::Inst) < count(&before.proof, Rule::Inst));
    }
}
