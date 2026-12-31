//! Runs inferences whose premises somebody else has derived or will derive.
//!
//! A proof can be checked in pieces, on several threads, if it is known what
//! each theorem says. Here a proof in memory says it, the *stated* proof. A
//! [`Piece`] has a kernel of its own with its own terms, and runs inferences
//! that others give it. A premise that it has not derived itself is taken
//! with the statement in the stated proof.
//!
//! **What an answer means.** Write S(i) for the statement of theorem i in the
//! stated proof: its hypotheses as a set up to bound names, and its
//! conclusion with these. If [`Piece::run`] accepts a rule with these
//! arguments for theorem i, the rule gives S(i) from premises that say S(j),
//! for the numbers j among the arguments. This is all. In particular, S(j)
//! need not be a theorem, and nothing in the stated proof is believed. The
//! caller has to show that each premise is accepted somewhere, too, and that
//! nothing goes in circles. `optimize::trace::pieces` does this, with a proof.
//!
//! Why it holds: terms, types and statements are copied from the stated proof
//! node by node with the functions that check types, constants and operators,
//! so a copy is the same term. The stated proof keeps its numbers, as it is
//! borrowed. Results are computed by the same function as in
//! [`Proof::infer`] and compared as a whole.
//!
//! Constants and types have to be defined before they are used, and a piece
//! can't see what others define. So all definitions are in one piece, which
//! starts from nothing and takes no premise that it has not derived.
//! The others know the constants and types of that piece when it was complete,
//! and refuse definitions.
//!
//! No theorem leaves a piece: its kernel holds statements that are not derived.

use crate::proof::{Error, Proof, Result, Rule, Thm};
use crate::terms::*;
use crate::util::{Sparse, NONE};

pub struct Piece<'a> {
    stated: &'a Proof,
    /// Private, since it has theorems that nobody has derived here.
    own: Proof,
    /// can there be definitions? Then all premises must be derived here.
    first: bool,
    /// for names, types, terms, hypothesis sets and theorems of the stated
    /// proof the numbers here, or NONE
    names: Vec<Name>,
    types: Vec<Ty>,
    terms: Sparse,
    hyps: Sparse,
    thms: Sparse,
}

impl<'a> Piece<'a> {
    /// The piece with all definitions.
    pub fn first(stated: &'a Proof) -> Self {
        Self::with(stated, Proof::new(), true)
    }

    /// Another piece, which knows the constants and types of `first`. That
    /// must be complete.
    pub fn after(first: &Piece<'a>) -> Self {
        Self::with(first.stated, first.own.only_constants(), false)
    }

    fn with(stated: &'a Proof, own: Proof, first: bool) -> Self {
        Piece {
            stated,
            own,
            first,
            names: vec![NONE; stated.name_count()],
            types: vec![NONE; stated.type_count()],
            terms: Sparse::default(),
            hyps: Sparse::default(),
            thms: Sparse::default(),
        }
    }

    /// Runs a rule and fails if it does not give what the stated proof says for
    /// theorem `i`. The arguments are those of [`Rule`], with the numbers of
    /// the stated proof. For a type definition, the last one is left out, and
    /// `names` has the names; for `Define`, it is the name.
    pub fn run(&mut self, i: Thm, rule: Rule, args: &[u32], names: &str) -> Result<()> {
        if !self.first && (rule.is_definition() || rule == Rule::TypeDefRep) {
            return Err("a definition after the last definition".into());
        }
        if rule.is_definition() && self.stated.rule(i) != rule {
            return Err("another kind of definition than stated".into());
        }
        let wrong = || Error::from("wrong number of arguments");
        let j = match (rule, args) {
            (Rule::Axiom, &[t]) => {
                let t = self.term(t)?;
                self.own.axiom(t)?
            }
            (Rule::Define, &[t]) => {
                let t = self.term(t)?;
                let j = self.own.define(t)?;
                if self.own.name_str(self.own.arg(j, 1)) != names {
                    return Err("the name field is not the constant's name".into());
                }
                j
            }
            (Rule::TypeDef, &[y, t, th]) => {
                let (y, t, own) = (self.ty(y)?, self.term(t)?, self.thm(th)?);
                // others look there for the element of the new type
                let old = self.stated.premises(i)[0];
                if self.stated.typedef_names(i) != names || self.stated.concl(old) != self.stated.concl(th) {
                    return Err("another type definition than stated".into());
                }
                self.own.type_def(y, t, own, names)?
            }
            (Rule::Axiom | Rule::Define | Rule::TypeDef, _) => return Err(wrong()),
            _ => {
                if !names.is_empty() {
                    return Err("a name after an inference".into());
                }
                let mut own = Vec::with_capacity(args.len());
                // only ABS has a term before its premise
                let split = if rule == Rule::Abs { 1 } else { 0 };
                let premises = split..split + rule.premises(args).len();
                for (k, &x) in args.iter().enumerate() {
                    own.push(match rule {
                        _ if premises.contains(&k) => self.thm(x)?,
                        Rule::InstType => self.ty(x)?,
                        _ => self.term(x)?,
                    });
                }
                self.own.infer(rule, &own)?
            }
        };
        let (h, c) = self.statement(i)?;
        if self.own.hyps_id(j) != h {
            return Err("other hypotheses than stated".into());
        }
        if self.own.concl(j) != c {
            return Err("another conclusion than stated".into());
        }
        self.thms.set(i, j);
        Ok(())
    }

    /// Theorem `j` of the stated proof, a premise.
    fn thm(&mut self, j: Thm) -> Result<Thm> {
        let own = self.thms.get(j);
        if own != NONE {
            return Ok(own);
        }
        if self.first {
            return Err("a premise is not derived".into());
        }
        let (h, c) = self.statement(j)?;
        let own = self.own.given(h, c);
        self.thms.set(j, own);
        Ok(own)
    }

    fn statement(&mut self, i: Thm) -> Result<(Hyps, Tm)> {
        if i >= self.stated.len() {
            return Err("no such theorem is stated".into());
        }
        let c = self.term(self.stated.concl(i))?;
        let h = self.stated.hyps_id(i);
        let mut own = if h == NO_HYPS { NO_HYPS } else { self.hyps.get(h) };
        if own == NONE {
            let elements = self.stated.hyps(h).iter().map(|&t| self.term(t)).collect::<Result<Vec<_>>>()?;
            own = self.own.hyps_of(&elements);
            self.hyps.set(h, own);
        }
        Ok((own, c))
    }

    fn name(&mut self, n: Name) -> Name {
        let own = &mut self.names[n as usize];
        if *own == NONE {
            *own = self.own.name(self.stated.name_str(n));
        }
        *own
    }

    /// A type of the stated proof. Fails if an operator is not defined.
    pub fn ty(&mut self, y: Ty) -> Result<Ty> {
        if self.types[y as usize] == NONE {
            self.types[y as usize] = match self.stated.ty(y) {
                Type::Var(n) => {
                    let n = self.name(n);
                    self.own.type_var(n)
                }
                Type::App(n, args) => {
                    let args = args.iter().map(|&a| self.ty(a)).collect::<Result<Vec<_>>>()?;
                    let n = self.name(n);
                    self.own.type_operator(n, &args)?
                }
            };
        }
        Ok(self.types[y as usize])
    }

    /// Fails if the term `t` of the stated proof does not have the type `y`, or
    /// if something in them is not defined.
    pub fn has_type(&mut self, t: Tm, y: Ty) -> Result<()> {
        let (t, y) = (self.term(t)?, self.ty(y)?);
        match self.own.type_of(t) == y {
            true => Ok(()),
            false => Err("the type field is wrong".into()),
        }
    }

    /// A term of the stated proof. Fails if a constant is not defined.
    pub fn term(&mut self, t: Tm) -> Result<Tm> {
        let own = self.terms.get(t);
        if own != NONE {
            return Ok(own);
        }
        let own = match self.stated.term(t) {
            Term::Var { name, ty } => {
                let (n, y) = (self.name(name), self.ty(ty)?);
                self.own.var(n, y)
            }
            Term::Const { name, ty } => {
                let (n, y) = (self.name(name), self.ty(ty)?);
                self.own.constant(n, y)?
            }
            Term::App { fun, arg } => {
                let (f, x) = (self.term(fun)?, self.term(arg)?);
                if !self.own.app_fits(f, x) {
                    return Err("the types of an application do not fit".into());
                }
                self.own.app(f, x)
            }
            Term::Abs { var, body } => {
                let (v, b) = (self.term(var)?, self.term(body)?);
                if !self.own.is_var(v) {
                    return Err("abstraction over a term that is no variable".into());
                }
                self.own.abs(v, b)
            }
            Term::Bound { index, ty } => {
                let y = self.ty(ty)?;
                self.own.bound(index, y)
            }
            Term::Lam { ty, body } => {
                let (y, b) = (self.ty(ty)?, self.term(body)?);
                self.own.lam(y, b)
            }
        };
        self.terms.set(t, own);
        Ok(own)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A premise is taken as it is stated, except in the first piece.
    #[test]
    fn statements_are_compared() {
        let mut p = Proof::new();
        let [x, y] = ["x", "y"].map(|s| p.name(s)).map(|n| p.var(n, p.bool_ty));
        let e = p.eq(x, y);
        let a = p.assume(e).unwrap();
        let r = p.refl(x).unwrap();
        let t = p.trans(r, a).unwrap();
        let hyp = p.assume(x).unwrap();
        let mut first = Piece::first(&p);
        assert!(first.run(t, Rule::Trans, &[r, a], "").is_err());
        first.run(r, Rule::Refl, &[x], "").unwrap();
        first.run(a, Rule::Assume, &[e], "").unwrap();
        first.run(t, Rule::Trans, &[r, a], "").unwrap();
        let mut other = Piece::after(&first);
        other.run(t, Rule::Trans, &[r, a], "").unwrap();
        for (i, rule, args) in [
            (t, Rule::Trans, vec![a, r]),
            (t, Rule::Trans, vec![r, r]),
            (r, Rule::Refl, vec![y]),
            (a, Rule::Trans, vec![r]),
            // the right conclusion with a hypothesis too few
            (hyp, Rule::EqMp, vec![r, r]),
            (r, Rule::Trans, vec![r, 77]),
            (77, Rule::Refl, vec![x]),
            (t, Rule::Axiom, vec![e]),
        ] {
            assert!(Piece::after(&first).run(i, rule, &args, "").is_err(), "{rule:?} {args:?}");
        }
    }

    /// If the stated proof says something wrong about a theorem, the piece that
    /// runs its inference refuses it, whatever other pieces do with it.
    #[test]
    fn a_wrong_statement_is_refused() {
        let mut p = Proof::new();
        let [x, y] = ["x", "y"].map(|s| p.name(s)).map(|n| p.var(n, p.bool_ty));
        let (e, f) = (p.eq(x, y), p.eq(y, x));
        let a = p.assume(e).unwrap();
        let b = p.assume(f).unwrap();
        let r = p.trans(a, b).unwrap();
        p.trans(r, a).unwrap();
        let (h, abs, other) = (p.hyps_id(b), p.abs(x, x), p.abs(y, y));
        let same = p.refl(abs).unwrap();
        // the same up to a bound name
        let named = p.eq(abs, other);
        for (i, hyps, concl) in [(a, h, e), (a, NO_HYPS, e), (b, h, e), (r, h, p.concl(r)), (r, p.hyps_id(r), e), (same, NO_HYPS, named)] {
            let mut wrong = p.clone();
            (wrong.hyps[i as usize], wrong.concls[i as usize]) = (hyps, concl);
            let first = Piece::first(&wrong);
            for j in 0..p.len() {
                let run = Piece::after(&first).run(j, p.rule(j), p.args(j), "");
                let uses = p.premises(j).contains(&i);
                assert!(if j == i { run.is_err() } else { uses || run.is_ok() }, "{i} {j}");
            }
        }
    }
}
