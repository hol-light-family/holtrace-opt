//! Appends parts of a proof to another one, without running what is known.
//!
//! A rule looks at ids only to see whether two of them are equal, and at the
//! names of variables. So the same rule gives the same theorem again if its
//! premises say the same, and only then a [`Joiner`] takes over the statement
//! of an inference. In all other cases the kernel runs it.
//!
//! **Invariant.** The maps for names, types, terms and hypothesis sets are
//! private and start empty. Each value is the image of the old one: it has
//! the images of its parts and the same strings. A theorem is marked as `same`
//! only after its statement was compared with the image of the old one, or if
//! it was taken over. The old theorem came from the kernel, except for those
//! that are given; these are never copied, but replaced by a theorem that is
//! there already, and compared.
//!
//! `extract` relies on the same argument for a whole proof.

use crate::proof::{Error, Proof, Result, Rule, Thm};
use crate::terms::*;
use crate::util::{Bits, NONE};

/// Copies inferences of `from` to the end of `to`.
pub struct Joiner<'a> {
    from: &'a Proof,
    to: Proof,
    thms: Vec<Thm>,
    /// theorems whose copy says exactly the same
    same: Bits,
    // `!x` for each value that is there, else 0, so that a part of a proof
    // does not touch all the memory
    names: Vec<Name>,
    types: Vec<Ty>,
    terms: Vec<Tm>,
    hyps: Vec<Hyps>,
}

impl<'a> Joiner<'a> {
    pub fn new(from: &'a Proof, to: Proof) -> Self {
        Joiner {
            thms: vec![NONE; from.len() as usize],
            same: Bits::new(from.len() as usize),
            names: vec![0; from.terms.name_count()],
            types: vec![0; from.terms.type_count()],
            terms: vec![0; from.terms.term_count()],
            hyps: vec![0; from.terms.hyps.len()],
            from,
            to,
        }
    }

    /// The proof with everything that was appended.
    pub fn finish(self) -> Proof {
        self.to
    }
    pub fn proof(&self) -> &Proof {
        &self.to
    }
    /// The copy of theorem `i`, or NONE.
    pub fn thm(&self, i: Thm) -> Thm {
        self.thms[i as usize]
    }

    /// Lets `th` take the place of theorem `i`. It may say something else, but
    /// what follows from `i` is run then.
    pub fn link(&mut self, i: Thm, th: Thm) -> Result<()> {
        let (h, c) = (self.hyps(self.from.hyps_id(i))?, self.term(self.from.concl(i))?);
        if self.to.hyps_id(th) == h && self.to.concl(th) == c {
            self.same.set(i);
        }
        self.thms[i as usize] = th;
        Ok(())
    }

    /// States theorem `i` in the target without a proof, see
    /// [`Proof::given_from`].
    pub fn given(&mut self, i: Thm, number: Thm) -> Result<Thm> {
        let hyps = self.from.terms.hyps(self.from.hyps_id(i)).iter().map(|&t| self.hyp(t)).collect::<Result<Vec<Tm>>>()?;
        let c = self.term(self.from.concl(i))?;
        let th = self.to.given_from(number, c, &hyps)?;
        self.link(i, th)?;
        Ok(th)
    }

    /// Copies the axiom or definition `i`.
    pub fn definition(&mut self, i: Thm) -> Result<Thm> {
        let from = self.from;
        let th = match from.rule(i) {
            Rule::Axiom => {
                let t = self.term(from.arg(i, 0))?;
                self.to.axiom(t)?
            }
            Rule::Define => {
                let t = self.term(from.arg(i, 0))?;
                self.to.define(t)?
            }
            Rule::TypeDef => {
                let (y, t) = (self.ty(from.arg(i, 0))?, self.term(from.arg(i, 1))?);
                let j = from.arg(i, 2);
                let mut th = self.premise(j)?;
                if !self.same.get(j) {
                    // the same with other bound names
                    let goal = self.term(from.concl(j))?;
                    let e = self.to.refl(goal)?;
                    th = self.to.eq_mp(e, th)?;
                }
                self.to.type_def(y, t, th, from.typedef_names(i))?
            }
            _ => return Err("not a definition".into()),
        };
        self.link(i, th)?;
        Ok(th)
    }

    /// Copies inference `i`, which is no definition; its premises must be
    /// there. If `known` has a theorem for the resulting sequent (up to
    /// alpha-equivalence), that one takes its place.
    pub fn infer(&mut self, i: Thm, known: impl FnOnce(&Proof, (Hyps, Tm)) -> Option<Thm>) -> Result<Thm> {
        let from = self.from;
        let rule = from.rule(i);
        if rule.is_definition() || rule == Rule::Given {
            return Err("this line is no inference".into());
        }
        let mut args = Vec::with_capacity(from.args(i).len());
        // terms come before the premise in ABS, else after
        if rule == Rule::Abs {
            args.push(self.term(from.arg(i, 0))?);
        }
        let mut same = rule != Rule::TypeDefRep;
        for &j in from.premises(i) {
            same &= self.same.get(j);
            args.push(self.premise(j)?);
        }
        if rule != Rule::Abs {
            for &t in from.term_args(i) {
                args.push(self.term(t)?);
            }
            for &y in from.type_args(i) {
                args.push(self.ty(y)?);
            }
        }
        if !same {
            let th = self.to.infer_new(rule, &args, known)?;
            self.link(i, th)?;
            return Ok(th);
        }
        let (h, c) = (self.hyps(from.hyps_id(i))?, self.term(from.concl(i))?);
        let a = self.to.terms.alpha(c);
        if let Some(th) = known(&self.to, (h, a)) {
            self.link(i, th)?;
            return Ok(th);
        }
        let th = self.to.push(rule, &args, h, c);
        self.same.set(i);
        self.thms[i as usize] = th;
        Ok(th)
    }

    fn premise(&self, i: Thm) -> Result<Thm> {
        match self.thms[i as usize] {
            NONE => Err(Error::from("premise is not there yet")),
            j => Ok(j),
        }
    }

    // ---- images ----

    fn name(&mut self, n: Name) -> Name {
        if self.names[n as usize] == 0 {
            self.names[n as usize] = !self.to.terms.name(self.from.name_str(n));
        }
        !self.names[n as usize]
    }
    fn ty(&mut self, y: Ty) -> Result<Ty> {
        if self.types[y as usize] == 0 {
            self.types[y as usize] = !match self.from.terms.ty(y) {
                Type::Var(n) => {
                    let n = self.name(n);
                    self.to.type_var(n)
                }
                Type::App(n, args) => {
                    let args = args.iter().map(|&a| self.ty(a)).collect::<Result<Vec<_>>>()?;
                    let n = self.name(n);
                    self.to.type_operator(n, &args)?
                }
            };
        }
        Ok(!self.types[y as usize])
    }
    /// A named term.
    fn term(&mut self, t: Tm) -> Result<Tm> {
        if self.terms[t as usize] == 0 {
            self.terms[t as usize] = !match self.from.term(t) {
                Term::Var { name, ty } => {
                    let (n, y) = (self.name(name), self.ty(ty)?);
                    self.to.var(n, y)
                }
                Term::Const { name, ty } => {
                    let (n, y) = (self.name(name), self.ty(ty)?);
                    self.to.constant(n, y)?
                }
                Term::App { fun, arg } => {
                    let (f, x) = (self.term(fun)?, self.term(arg)?);
                    self.to.app(f, x)
                }
                Term::Abs { var, body } => {
                    let (v, b) = (self.term(var)?, self.term(body)?);
                    self.to.abs(v, b)
                }
                _ => return Err("nameless term in a proof".into()),
            };
        }
        Ok(!self.terms[t as usize])
    }
    /// A named form of a hypothesis.
    fn hyp(&mut self, t: Tm) -> Result<Tm> {
        let t = self.from.known_named(t).ok_or("a hypothesis has no bound names")?;
        self.term(t)
    }
    fn hyps(&mut self, h: Hyps) -> Result<Hyps> {
        if self.hyps[h as usize] == 0 {
            let elems = self.from.terms.hyps(h).iter().map(|&t| self.hyp(t)).collect::<Result<Vec<Tm>>>()?;
            self.hyps[h as usize] = !self.to.hyps_of(&elems);
        }
        Ok(!self.hyps[h as usize])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `|- (\v. v) = (\v. v)`, and the same again by TRANS.
    fn identity(p: &mut Proof, v: &str) -> (Thm, Thm) {
        let (n, b) = (p.name(v), p.bool_ty);
        let v = p.var(n, b);
        let t = p.abs(v, v);
        let a = p.refl(t).unwrap();
        (a, p.trans(a, a).unwrap())
    }

    #[test]
    fn a_statement_is_taken_over_only_if_the_premises_say_the_same() {
        let mut from = Proof::new();
        let (a, b) = identity(&mut from, "x");
        for v in ["x", "y"] {
            let mut to = Proof::new();
            let (th, expected) = identity(&mut to, v);
            let mut j = Joiner::new(&from, to);
            assert!(j.infer(b, |_, _| None).is_err(), "the premise is missing");
            j.link(a, th).unwrap();
            assert_eq!(j.same.get(a), v == "x");
            let new = j.infer(b, |_, _| None).unwrap();
            assert_eq!(j.same.get(b), v == "x");
            let to = j.finish();
            // with the bound name of the premise that is there
            assert_eq!(to.concl(new), to.concl(expected));
        }
    }

    #[test]
    fn a_known_theorem_takes_the_place_of_a_new_one() {
        let mut from = Proof::new();
        let (a, b) = identity(&mut from, "x");
        let mut j = Joiner::new(&from, Proof::new());
        let first = j.infer(a, |_, _| None).unwrap();
        assert_eq!(j.infer(b, |_, _| Some(first)).unwrap(), first);
        assert_eq!((j.thm(b), j.proof().len()), (first, 1));
    }

    #[test]
    fn a_given_theorem_is_not_copied() {
        let mut from = Proof::new();
        let (n, b) = (from.name("p"), from.bool_ty);
        let p = from.var(n, b);
        let th = from.given_from(7, p, &[p]).unwrap();
        let mut j = Joiner::new(&from, Proof::new());
        assert!(j.infer(th, |_, _| None).is_err());
        j.given(th, 3).unwrap();
        let to = j.finish();
        assert_eq!((to.rule(0), to.arg(0, 0), to.hyps(to.hyps_id(0)).len()), (Rule::Given, 3, 1));
    }
}
