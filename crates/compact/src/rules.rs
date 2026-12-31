//! The rules that expressions can use beyond the kernel's: a few derived
//! rules as in HOL Light's `equal.ml` and `bool.ml`, and theorems as rules.
//! All of them call the kernel for every step.

use crate::goal::{apply, dest_abs, dest_app, sides, Goal};
use crate::lemma::{dest_binary, Lemma};
use crate::net::{Net, Use};
use inspect::util::FastMap;
use inspect::{Error, Proof, Result, Term, Thm, Tm};
use std::rc::Rc;

/// SYM: from a = b conclude b = a.
pub fn sym(p: &mut Proof, th: Thm) -> Result<Thm> {
    let (a, _) = sides(p, p.concl(th))?;
    let same = p.refl(a)?;
    conv(p, th, same, same)
}

/// From `c`: a = b, `th`: a = r and `d`: r = s conclude b = s.
pub fn conv(p: &mut Proof, c: Thm, th: Thm, d: Thm) -> Result<Thm> {
    let (a, _) = sides(p, p.concl(th))?;
    let eq = p.eq_const(p.type_of(a));
    let eq = p.refl(eq)?;
    let e = p.mk_comb(eq, c)?;
    let e = p.mk_comb(e, d)?;
    p.eq_mp(e, th)
}

/// PROVE_HYP: from `a`: G |- p and `b`: H |- q conclude G, H - p |- q.
pub fn cut(p: &mut Proof, a: Thm, b: Thm) -> Result<Thm> {
    let e = p.deduct(a, b)?;
    p.eq_mp(e, a)
}

/// BETA_CONV: |- (\v. b) t = b[t/v].
pub fn beta_conv(p: &mut Proof, t: Tm) -> Result<Thm> {
    let (f, x) = dest_app(p, t)?;
    let (v, _) = dest_abs(p, f)?;
    if v == x {
        return p.beta(t);
    }
    let general = apply(p, f, v)?;
    let general = p.beta(general)?;
    p.inst(general, &[(v, x)])
}

/// Modus ponens for an implication OP that comes with a theorem
/// `[p] |- (p OP q) = q`. Any constant with such a theorem will do.
#[derive(Clone, Copy)]
pub struct ModusPonens {
    pub thm: Thm,
    p: Tm,
    q: Tm,
    pub implies: Tm,
}

impl ModusPonens {
    pub fn new(p: &Proof, thm: Thm) -> Option<ModusPonens> {
        let (l, q) = p.dest_eq(p.concl(thm))?;
        let Term::App { fun, arg } = p.term(l) else { return None };
        let Term::App { fun: implies, arg: a } = p.term(fun) else { return None };
        let form = matches!(p.term(implies), Term::Const { .. }) && p.is_var(a) && p.is_var(q) && a != q && arg == q;
        (form && *p.hyps(p.hyps_id(thm)) == [a]).then_some(ModusPonens { thm, p: a, q, implies })
    }
    pub fn split(&self, p: &Proof, t: Tm) -> Result<(Tm, Tm)> {
        dest_binary(p, Some(self.implies), t).ok_or(Error::from("an implication is expected"))
    }
    /// `a OP b`
    pub fn implication(&self, p: &mut Proof, a: Tm, b: Tm) -> Result<Tm> {
        let f = apply(p, self.implies, a)?;
        apply(p, f, b)
    }
    /// MP: from `imp`: G |- a OP b and `th`: H |- a conclude G, H |- b.
    pub fn apply(&self, p: &mut Proof, imp: Thm, th: Thm) -> Result<Thm> {
        let (a, b) = self.split(p, p.concl(imp))?;
        let e = p.inst(self.thm, &[(self.p, a), (self.q, b)])?;
        let e = cut(p, th, e)?;
        p.eq_mp(e, imp)
    }
}

/// The theorems that are used as rules, and those that `,` finds.
#[derive(Default)]
pub struct Table {
    lemmas: FastMap<Thm, Rc<Lemma>>,
    net: Net,
    pub implies: Option<Tm>,
}

impl Table {
    pub fn lemma(&mut self, p: &mut Proof, thm: Thm) -> Rc<Lemma> {
        self.lemmas.entry(thm).or_insert_with(|| Rc::new(Lemma::new(p, thm))).clone()
    }
    /// For a theorem that is used once. If a rule in the table needs it, the
    /// table still has it.
    pub fn forget(&mut self, thm: Thm) {
        self.lemmas.remove(&thm);
    }
    /// From now on `find` can find this rule for goals like this one.
    pub fn enter(&mut self, p: &mut Proof, u: Use, goal: Goal) {
        let l = self.lemma(p, u.lemma);
        let plan = l.plan(p, self.implies, u.family, u.premises, goal.mode());
        if let Some((side, pattern)) = plan.and_then(|x| x.pattern) {
            self.net.enter(p, side, pattern, u, l);
        }
    }
    /// Leaves no rule for `find`.
    pub fn clear(&mut self) {
        self.net = Net::default();
    }
    /// The rule that was entered whose conclusion fits the goal.
    pub fn find(&self, p: &mut Proof, goal: Goal) -> Option<Use> {
        let (side, t) = goal.exact().key(p)?;
        self.net.find(p, side, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derived_rules_conclude_what_they_say() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let bb = p.fun_ty(b, b);
        let mut var = |s: &str, ty| {
            let n = p.name(s);
            p.var(n, ty)
        };
        let (x, y, z, w, f) = (var("x", b), var("y", b), var("z", b), var("w", b), var("f", bb));
        let mut assume_eq = |a, b| {
            let t = p.eq(a, b);
            p.assume(t).unwrap()
        };
        let (xy, xz, zw) = (assume_eq(x, y), assume_eq(x, z), assume_eq(z, w));
        let yx = sym(&mut p, xy).unwrap();
        assert_eq!(p.concl(yx), p.eq(y, x));
        let yw = conv(&mut p, xy, xz, zw).unwrap();
        assert_eq!(p.concl(yw), p.eq(y, w));
        assert_eq!(p.hyps(p.hyps_id(yw)).len(), 3);
        // (\x. f x) y = f y
        let fx = p.app(f, x);
        let l = p.abs(x, fx);
        for t in [x, y] {
            let redex = p.app(l, t);
            let th = beta_conv(&mut p, redex).unwrap();
            let ft = p.app(f, t);
            assert_eq!(p.concl(th), p.eq(redex, ft));
        }
        assert!(beta_conv(&mut p, fx).is_err());
        let a = p.assume(x).unwrap();
        let th = p.eq_mp(xy, a).unwrap();
        let q = p.eq(z, z);
        let r = p.refl(z).unwrap();
        // z = z proves nothing about x: the hypotheses stay
        let c = cut(&mut p, r, th).unwrap();
        assert_eq!((p.concl(c), p.hyps_id(c)), (y, p.hyps_id(th)));
        assert_ne!(q, y);
    }
}
