//! Literal factors and signs around a term.

use super::facts::Facts;
use super::forms::Named;
use super::language::{app, binary, unary, Reader};
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::{Result, Rule, Thm, Tm};

/// How a part of a sum is multiplied, from outside.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Step {
    /// `--x`
    Neg,
    /// `s * x`
    Left,
    /// `x * s`
    Right,
}

/// A part of a sum: a core with literal factors.
pub struct Side {
    pub steps: Vec<Step>,
    pub factors: Vec<Tm>,
    pub core: Tm,
}

impl Facts {
    /// Splits off literal factors and signs, up to a term for which `stop`
    /// holds.
    pub fn side(&self, s: &Steps, r: &mut Reader, named: &Named, mut t: Tm, stop: impl Fn(&mut Reader, Tm) -> bool) -> Side {
        let l = self.l;
        let (mut steps, mut factors) = (vec![], vec![]);
        loop {
            if r.scalar(s, named, t).is_some() || stop(r, t) {
                break;
            }
            if let Some(x) = unary(s, l.neg, t) {
                steps.push(Step::Neg);
                t = x;
            } else if let Some((x, y)) = binary(s, l.mul, t) {
                if r.scalar(s, named, x).is_some() {
                    steps.push(Step::Left);
                    factors.push(x);
                    t = y;
                } else if r.scalar(s, named, y).is_some() {
                    steps.push(Step::Right);
                    factors.push(y);
                    t = x;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        Side { steps, factors, core: t }
    }

    /// The product of the factors and signs of a side, as the rule states it.
    pub fn factor(&self, s: &mut Steps, side: &Side) -> Tm {
        let l = self.l;
        let mut factors = side.factors.iter().rev();
        let mut t = None;
        for step in side.steps.iter().rev() {
            t = Some(match (step, t) {
                (Step::Neg, None) => {
                    let one = l.make_literal(s, 1);
                    s.app(l.neg, one)
                }
                (Step::Neg, Some(t)) => s.app(l.neg, t),
                (_, None) => *factors.next().expect("a factor for each product"),
                (_, Some(t)) => {
                    let x = *factors.next().expect("a factor for each product");
                    l.binary(s, l.mul, x, t)
                }
            });
        }
        t.expect("a side with steps")
    }

    /// The two sides of a congruence.
    pub fn ends(&self, s: &Steps, th: Thm) -> Result<(Tm, Tm)> {
        self.l.dest_congruence(s, s.concl(th)).map(|x| (x.0, x.1)).ok_or("not a congruence".into())
    }

    /// From t = x and x == y: t == y.
    pub fn rewrite_left(&self, s: &mut Steps, eq: Thm, x: Tm, y: Tm, th: Thm) -> Result<Thm> {
        let (t, _) = s.dest_eq(s.concl(eq)).ok_or("not an equation")?;
        let e = self.law(s, "C_EQ", &[("x", t), ("y", x)], &[eq])?;
        self.law(s, "C_TRANS", &[("x", t), ("y", x), ("z", y)], &[e, th])
    }

    pub fn assume_congruence(&self, s: &mut Steps, x: Tm, y: Tm) -> Result<Thm> {
        let t = self.l.congruence(s, x, y, self.modulus);
        s.infer(Rule::Assume, &[t])
    }

    /// `steps(core) = factor * core`, and the factor.
    pub fn derive_factor(&self, s: &mut Steps, side: &Side) -> Result<(Equation, Tm)> {
        let l = self.l;
        let mut factors = side.factors.iter().rev().copied();
        let core = side.core;
        let mut e = Equation::same(core);
        let mut factor: Option<Tm> = None;
        for step in side.steps.iter().rev() {
            match step {
                Step::Neg => {
                    let neg = s.refl(l.neg)?;
                    let from = s.app(l.neg, e.from);
                    let to = s.app(l.neg, e.to);
                    let inner = match e.thm {
                        None => Equation::same(from),
                        Some(th) => Equation { from, to, thm: Some(s.infer(Rule::Comb, &[neg, th])?) },
                    };
                    let th = match factor {
                        None => self.law(s, "E_NEG", &[("x", core)], &[])?,
                        Some(f) => self.law(s, "E_NEGM", &[("x", f), ("y", core)], &[])?,
                    };
                    let outer = s.equation(th)?;
                    e = s.trans(inner, outer)?;
                    factor = Some(app(s, e.to).and_then(|x| app(s, x.0)).ok_or("no product")?.1);
                }
                Step::Left | Step::Right => {
                    let x = factors.next().ok_or("no factor")?;
                    let from = e.from;
                    let op = s.app(l.mul, x);
                    let inner = match e.thm {
                        None => {
                            let t = s.app(op, e.from);
                            Equation::same(t)
                        }
                        Some(th) => {
                            let r = s.refl(op)?;
                            let th = s.infer(Rule::Comb, &[r, th])?;
                            s.equation(th)?
                        }
                    };
                    let outer = match factor {
                        None => inner,
                        Some(f) => {
                            let th = self.law(s, "E_ASSOC", &[("x", x), ("y", f), ("z", core)], &[])?;
                            let e = s.equation(th)?;
                            s.trans(inner, e)?
                        }
                    };
                    e = if *step == Step::Left {
                        outer
                    } else {
                        let th = self.law(s, "E_COMM", &[("x", from), ("y", x)], &[])?;
                        let c = s.equation(th)?;
                        s.trans(c, outer)?
                    };
                    factor = Some(factor.map_or(x, |f| l.binary(s, l.mul, x, f)));
                }
            }
        }
        Ok((e, factor.ok_or("no factor")?))
    }
}
