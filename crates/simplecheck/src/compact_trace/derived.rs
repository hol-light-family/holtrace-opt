//! Compact derived rules, built from primitive HOL inferences.

use crate::kernel::{Proof, Result, Term, Thm, Tm};

pub fn sym(p: &mut Proof, th: Thm) -> Result<Thm> {
    let (a, _) = p.sides(p.concl(th))?;
    let same = p.refl(a)?;
    conv(p, th, same, same)
}

/// From a = b, a = r, and r = s, derive b = s.
pub fn conv(p: &mut Proof, c: Thm, th: Thm, d: Thm) -> Result<Thm> {
    let (a, _) = p.sides(p.concl(th))?;
    let eq = p.eq_const(p.type_of(a));
    let eq = p.refl(eq)?;
    let e = p.mk_comb(eq, c)?;
    let e = p.mk_comb(e, d)?;
    p.eq_mp(e, th)
}

/// Discharge a hypothesis of b using a.
pub fn cut(p: &mut Proof, a: Thm, b: Thm) -> Result<Thm> {
    let e = p.deduct(a, b)?;
    p.eq_mp(e, a)
}

pub fn beta_conv(p: &mut Proof, term: Tm) -> Result<Thm> {
    let (f, x) = p.dest_app(term)?;
    let (v, _) = p.dest_abs(f)?;
    let redex = p.apply(f, v)?;
    let th = p.beta(redex)?;
    if v == x {
        Ok(th)
    } else {
        p.inst(th, &[(v, x)])
    }
}

/// The M record supplies [a] |- (a op b) = b for some constant op.
#[derive(Clone, Copy)]
pub struct ModusPonens {
    theorem: Thm,
    op: Tm,
    a: Tm,
    b: Tm,
}

impl ModusPonens {
    pub fn new(p: &Proof, theorem: Thm) -> Option<Self> {
        let (l, b) = p.dest_eq(p.concl(theorem))?;
        let (op, a, r) = p.binary(l).ok()?;
        let valid = a != b && r == b && matches!(p.term(op), Term::Const { .. }) && p.is_var(a) && p.is_var(b) && p.hyps(theorem) == [a];
        valid.then_some(Self { theorem, op, a, b })
    }

    pub fn split(self, p: &Proof, term: Tm) -> Result<(Tm, Tm)> {
        let (op, a, b) = p.binary(term)?;
        if op != self.op {
            return Err("expected an implication".into());
        }
        Ok((a, b))
    }

    pub fn implication(self, p: &mut Proof, a: Tm, b: Tm) -> Result<Tm> {
        let f = p.apply(self.op, a)?;
        p.apply(f, b)
    }

    pub fn apply(self, p: &mut Proof, imp: Thm, premise: Thm) -> Result<Thm> {
        let (a, b) = self.split(p, p.concl(imp))?;
        let e = p.inst(self.theorem, &[(self.a, a), (self.b, b)])?;
        let e = cut(p, premise, e)?;
        p.eq_mp(e, imp)
    }
}
