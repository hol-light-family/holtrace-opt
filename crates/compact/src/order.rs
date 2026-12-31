//! HOL Light's order on terms, in which it lists the hypotheses of a theorem.
//!
//! The kernel here keeps hypotheses as sets of nameless terms ordered by
//! their ids, which depend on the history of the term table. A format that
//! numbers hypotheses needs an order that does not. This is `alphaorder` of
//! HOL Light's `fusion.ml`, restated for nameless terms: constants, bound
//! variables, free variables, applications, abstractions; names compare
//! before types, and all parts from left to right.

use inspect::{Hyps, Proof, Term, Tm, Ty, Type};
use std::cmp::Ordering;

/// What constants and type operators are called where the terms are compared.
pub trait Names {
    fn constant<'a>(&'a self, s: &'a str) -> &'a str {
        s
    }
    fn operator<'a>(&'a self, s: &'a str) -> &'a str {
        s
    }
}

/// The names that they have in the proof.
pub struct OwnNames;
impl Names for OwnNames {}

/// Compares two nameless terms.
pub fn compare(p: &Proof, a: Tm, b: Tm) -> Ordering {
    compare_as(p, &OwnNames, a, b)
}

/// The same if constants and type operators have other names.
pub fn compare_as(p: &Proof, names: &impl Names, a: Tm, b: Tm) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let types = |s, t| compare_types(p, names, s, t);
    let terms = |s, t| compare_as(p, names, s, t);
    match (p.term(a), p.term(b)) {
        (Term::Const { name: m, ty: s }, Term::Const { name: n, ty: t }) => {
            names.constant(p.name_str(m)).cmp(names.constant(p.name_str(n))).then_with(|| types(s, t))
        }
        (Term::Var { name: m, ty: s }, Term::Var { name: n, ty: t }) => p.name_str(m).cmp(p.name_str(n)).then_with(|| types(s, t)),
        (Term::Bound { index: i, ty: s }, Term::Bound { index: j, ty: t }) => i.cmp(&j).then_with(|| types(s, t)),
        (Term::App { fun: f, arg: x }, Term::App { fun: g, arg: y }) => terms(f, g).then_with(|| terms(x, y)),
        (Term::Lam { ty: s, body: b }, Term::Lam { ty: t, body: c }) => types(s, t).then_with(|| terms(b, c)),
        (x, y) => rank(x).cmp(&rank(y)),
    }
}

fn rank(t: Term) -> u8 {
    match t {
        Term::Const { .. } => 0,
        Term::Bound { .. } => 1,
        Term::Var { .. } => 2,
        Term::App { .. } => 3,
        Term::Lam { .. } | Term::Abs { .. } => 4,
    }
}

fn compare_types(p: &Proof, names: &impl Names, a: Ty, b: Ty) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    match (p.ty(a), p.ty(b)) {
        (Type::Var(m), Type::Var(n)) => p.name_str(m).cmp(p.name_str(n)),
        (Type::Var(_), Type::App(..)) => Ordering::Less,
        (Type::App(..), Type::Var(_)) => Ordering::Greater,
        (Type::App(m, xs), Type::App(n, ys)) => names.operator(p.name_str(m)).cmp(names.operator(p.name_str(n))).then_with(|| {
            let differ = xs.iter().zip(ys).map(|(&x, &y)| compare_types(p, names, x, y)).find(|c| c.is_ne());
            differ.unwrap_or(xs.len().cmp(&ys.len()))
        }),
    }
}

/// The hypotheses in order.
pub fn sorted(p: &Proof, h: Hyps) -> Vec<Tm> {
    let mut v = p.hyps(h).to_vec();
    v.sort_by(|&a, &b| compare(p, a, b));
    v
}

/// Hypothesis number `n` in order. Linear in their number.
pub fn nth(p: &Proof, h: Hyps, n: usize) -> Option<Tm> {
    let mut v = p.hyps(h).to_vec();
    if n >= v.len() {
        return None;
    }
    Some(*v.select_nth_unstable_by(n, |&a, &b| compare(p, a, b)).1)
}

/// The number of the hypothesis `t` in order.
pub fn position(p: &Proof, h: Hyps, t: Tm) -> Option<usize> {
    p.hyps_contain(h, t).then(|| p.hyps(h).iter().filter(|&&x| compare(p, x, t).is_lt()).count())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_order_is_that_of_hol_light() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let bb = p.fun_ty(b, b);
        let vars: Vec<Tm> = [("x", b), ("a", b), ("a", bb)]
            .iter()
            .map(|&(s, y)| {
                let n = p.name(s);
                p.var(n, y)
            })
            .collect();
        let (x, a, f) = (vars[0], vars[1], vars[2]);
        let eq = p.eq_const(b);
        let fa = p.app(f, a);
        let fx = p.app(f, x);
        let xa = p.eq(x, a);
        let l = p.abs(x, x);
        let l = p.alpha(l);
        let k = p.abs(x, a);
        let k = p.alpha(k);
        // applications compare by their functions first, and a variable is
        // less than an application; bound variables come before free ones
        let expected = [eq, a, f, x, fa, fx, xa, l, k];
        for (i, &s) in expected.iter().enumerate() {
            for (j, &t) in expected.iter().enumerate() {
                assert_eq!(compare(&p, s, t), i.cmp(&j), "{} and {}", p.show(s, 0), p.show(t, 0));
            }
        }
        let h = p.hyps_of(&[fx, xa, fa, a]);
        assert_eq!(sorted(&p, h), [a, fa, fx, xa]);
        for (i, &t) in [a, fa, fx, xa].iter().enumerate() {
            assert_eq!(nth(&p, h, i), Some(t));
            assert_eq!(position(&p, h, t), Some(i));
        }
        assert_eq!((nth(&p, h, 4), position(&p, h, x)), (None, None));
    }
}
