//! Rules for sums, derived from the laws.
//!
//! A proof about a long sum repeats the same few arguments for every
//! summand. Each of them is carried out once, on variables, and gives a rule:
//! a theorem whose hypotheses are the premises. Using it takes one INST, and
//! DEDUCT_ANTISYM and EQ_MP for each premise. There is one rule for every
//! combination of cases, so that no step is spent on what does not change.

use super::monomials::Facts;
use super::ring::{Polynomials, Ring, Shape};
use crate::passes::reprove::numerals::Numerals;
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Result, Thm, Tm, Ty};
use std::ops::{Deref, DerefMut};

/// What all proofs of equations between sums have in common.
pub struct Tools {
    pub numerals: Numerals,
    pub polynomials: Polynomials,
    pub facts: Facts,
    rules: FastMap<(Ty, Case), Thm>,
}

impl Tools {
    pub fn new(numerals: Numerals, facts: Facts) -> Self {
        let polynomials = Polynomials::new(numerals.digits);
        Tools { numerals, polynomials, facts, rules: FastMap::default() }
    }
}

/// The means to prove equations between sums. It dereferences to the
/// inferences it makes.
pub struct Prover<'p, 'a> {
    pub steps: &'p mut Steps<'a>,
    pub tools: &'p mut Tools,
}

impl<'a> Deref for Prover<'_, 'a> {
    type Target = Steps<'a>;
    fn deref(&self) -> &Steps<'a> {
        self.steps
    }
}
impl DerefMut for Prover<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.steps
    }
}

/// A rule and its case. The rules are explained where they are derived. Parts
/// that may be missing are in brackets.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Case {
    Sum(SumCase),
    Product(ProductCase),
    Minus(MinusCase),
    Insert(Spot),
    Combine {
        spot: Spot,
        tail: bool,
        zero: bool,
    },
    Take {
        spot: Spot,
        tail: bool,
        changed: bool,
    },
    /// Is there a number before the first and the second summand?
    Coefficients {
        first: bool,
        second: bool,
        total: Total,
    },
    Swap,
    Power,
}

/// The sum of two coefficients.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Total {
    Zero,
    One,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SumCase {
    pub factor: bool,
    pub rest: bool,
    pub swapped: bool,
    /// is there a first premise?
    pub first: bool,
    pub second: Second,
}

/// The second premise of a rule about a sum.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Second {
    None,
    Summand,
    Sum,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ProductCase {
    pub factor: bool,
    pub rest: bool,
    pub swapped: bool,
    /// are there premises about the product and about the sum?
    pub product: bool,
    pub sum: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MinusCase {
    /// `a - b`, not `-- a`
    pub difference: bool,
    pub factor: bool,
    pub rest: bool,
    pub sum: bool,
}

/// A place in a sum of lists `h0 + (h1 + .. (list [+ r]))`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Spot {
    /// the number of lists before it
    pub above: usize,
    /// are there lists behind it? They are one variable, `r`.
    pub below: bool,
}

impl<'p, 'a> Prover<'p, 'a> {
    pub fn new(steps: &'p mut Steps<'a>, tools: &'p mut Tools) -> Self {
        Prover { steps, tools }
    }

    /// The rule for a case, derived when it is first needed.
    pub fn derived(&mut self, g: &Ring, case: Case) -> Result<Thm> {
        if let Some(&th) = self.tools.rules.get(&(g.ty, case)) {
            return Ok(th);
        }
        let sharing = self.set_sharing(true);
        let e = self.derive(g, case);
        self.set_sharing(sharing);
        let th = e?.thm.ok_or("a rule without effect")?;
        self.tools.rules.insert((g.ty, case), th);
        Ok(th)
    }

    fn derive(&mut self, g: &Ring, case: Case) -> Result<Equation> {
        match case {
            Case::Sum(q) => self.derive_sum(g, q),
            Case::Product(q) => self.derive_product(g, q),
            Case::Minus(q) => self.derive_minus(g, q),
            Case::Insert(spot) => self.derive_insert(g, spot),
            Case::Combine { spot, tail, zero } => self.derive_combine(g, spot, tail, zero),
            Case::Take { spot, tail, changed } => self.derive_take(g, spot, tail, changed),
            Case::Coefficients { first, second, total } => self.derive_coefficients(g, first, second, total),
            Case::Swap => self.derive_swap(g),
            Case::Power => self.derive_power(g),
        }
    }

    // ---- steps with a law ----

    /// x + y = y + x
    pub fn add_comm(&mut self, g: &Ring, x: Tm, y: Tm) -> Result<Equation> {
        self.apply(g.laws.add_comm, &[(g.vars.x, Some(x)), (g.vars.y, Some(y))], &[])
    }
    /// x * y = y * x
    pub fn mul_comm(&mut self, g: &Ring, x: Tm, y: Tm) -> Result<Equation> {
        self.apply(g.laws.mul_comm, &[(g.vars.x, Some(x)), (g.vars.y, Some(y))], &[])
    }
    /// (x + y) + z = x + (y + z)
    fn add_assoc(&mut self, g: &Ring, x: Tm, y: Tm, z: Tm) -> Result<Equation> {
        self.apply(g.laws.add_assoc, &[(g.vars.x, Some(x)), (g.vars.y, Some(y)), (g.vars.z, Some(z))], &[])
    }
    /// x * (y * z) = (x * y) * z
    fn mul_assoc(&mut self, g: &Ring, x: Tm, y: Tm, z: Tm) -> Result<Equation> {
        self.apply(g.laws.mul_assoc, &[(g.vars.x, Some(x)), (g.vars.y, Some(y)), (g.vars.z, Some(z))], &[])
    }
    /// x * (y + z) = x * y + x * z
    fn distrib(&mut self, g: &Ring, x: Tm, y: Tm, z: Tm) -> Result<Equation> {
        self.apply(g.laws.distrib, &[(g.vars.x, Some(x)), (g.vars.y, Some(y)), (g.vars.z, Some(z))], &[])
    }
    /// 0 + x = x
    pub fn zero_add(&mut self, g: &Ring, x: Tm) -> Result<Equation> {
        self.apply(g.laws.zero_add, &[(g.vars.x, Some(x))], &[])
    }
    /// x + 0 = x
    pub fn add_zero(&mut self, g: &Ring, x: Tm) -> Result<Equation> {
        self.apply(g.laws.add_zero, &[(g.vars.x, Some(x))], &[])
    }
    /// x * 0 = 0
    pub fn mul_zero(&mut self, g: &Ring, x: Tm) -> Result<Equation> {
        self.apply(g.laws.mul_zero, &[(g.vars.x, Some(x))], &[])
    }
    /// 1 * x = x
    pub fn one_mul(&mut self, g: &Ring, x: Tm) -> Result<Equation> {
        self.apply(g.laws.one_mul, &[(g.vars.x, Some(x))], &[])
    }
    /// x * 1 = x
    fn mul_one(&mut self, g: &Ring, x: Tm) -> Result<Equation> {
        self.apply(g.laws.mul_one, &[(g.vars.x, Some(x))], &[])
    }
    /// a - b = a + -- &1 * b, or -- a = -- &1 * a without b
    pub fn minus(&mut self, g: &Ring, a: Tm, b: Option<Tm>) -> Result<Equation> {
        let law = if b.is_some() { g.laws.sub } else { g.laws.neg };
        self.apply(law.ok_or("no law about minus")?, &[(g.vars.x, Some(a)), (g.vars.y, b)], &[])
    }

    /// The right side of that law.
    pub fn minus_form(&mut self, g: &Ring, a: Tm, b: Option<Tm>) -> Result<Tm> {
        let law = if b.is_some() { g.laws.sub } else { g.laws.neg };
        let (_, right) = self.dest_eq(self.concl(law.ok_or("no law about minus")?)).ok_or("not an equation")?;
        let pairs: Vec<(Tm, Tm)> = std::iter::once((g.vars.x, a)).chain(b.map(|b| (g.vars.y, b))).collect();
        Ok(self.subst(&pairs, right))
    }

    /// From a = b: [k *] a [+ r] = [k *] b [+ r].
    pub fn inside(&mut self, g: &Ring, k: Option<Tm>, e: Equation, r: Option<Tm>) -> Result<Equation> {
        let e = match k {
            Some(k) => self.binary(g.mul, Equation::same(k), e)?,
            None => e,
        };
        match r {
            Some(r) => self.binary(g.add, e, Equation::same(r)),
            None => Ok(e),
        }
    }

    /// The premise `from = to` of a rule, or no premise and no change.
    fn premise(&mut self, there: bool, from: Tm, to: Tm) -> Result<Equation> {
        if there {
            self.assume_eq(from, to)
        } else {
            Ok(Equation::same(from))
        }
    }

    // ---- rules for the walk through a term ----

    /// From [k *] b [+ r] = s and [k *] a + s = l:
    ///
    ///   [k *] (a + b) [+ r] = l
    ///
    /// If `swapped`, a is moved before b: from [k *] a [+ r] = s and
    /// [k *] b + s = l. The second premise can also be only [k *] a = t; then
    /// the right side is t + s. Without a premise its left side stays.
    fn derive_sum(&mut self, g: &Ring, q: SumCase) -> Result<Equation> {
        let v = g.vars;
        let (k, r) = (q.factor.then_some(v.k), q.rest.then_some(v.r));
        let mut e = Equation::same(g.plus(self, v.a, v.b));
        let (mut a, mut b) = (v.a, v.b);
        if q.swapped {
            e = self.add_comm(g, a, b)?;
            (a, b) = (b, a);
        }
        if let Some(k) = k {
            let d = self.distrib(g, k, a, b)?;
            e = self.inside(g, Some(k), e, None)?;
            e = self.trans(e, d)?;
            (a, b) = (g.times(self, k, a), g.times(self, k, b));
        }
        if let Some(r) = r {
            let d = self.add_assoc(g, a, b, r)?;
            e = self.inside(g, None, e, Some(r))?;
            e = self.trans(e, d)?;
            b = g.plus(self, b, r);
        }
        let first = self.premise(q.first, b, v.s)?;
        let first = self.binary(g.add, Equation::same(a), first)?;
        e = self.trans(e, first)?;
        let second = match q.second {
            Second::None => return Ok(e),
            Second::Summand => {
                let t = self.assume_eq(a, v.t)?;
                let s = if q.first { v.s } else { b };
                self.binary(g.add, t, Equation::same(s))?
            }
            Second::Sum => self.assume_eq(e.to, v.l)?,
        };
        self.trans(e, second)
    }

    /// From k * c = j and j * a [+ r] = l:
    ///
    ///   [k *] (c * a) [+ r] = l
    ///
    /// If `swapped`, the left side has a * c instead. Without k, c is j.
    fn derive_product(&mut self, g: &Ring, q: ProductCase) -> Result<Equation> {
        let v = g.vars;
        let mut e = if q.swapped { self.mul_comm(g, v.a, v.c)? } else { Equation::same(g.times(self, v.c, v.a)) };
        if q.factor {
            let d = self.mul_assoc(g, v.k, v.c, v.a)?;
            e = self.inside(g, Some(v.k), e, None)?;
            e = self.trans(e, d)?;
            let product = g.times(self, v.k, v.c);
            let j = self.premise(q.product, product, v.j)?;
            let j = self.binary(g.mul, j, Equation::same(v.a))?;
            e = self.trans(e, j)?;
        }
        let e = self.inside(g, None, e, q.rest.then_some(v.r))?;
        let last = self.premise(q.sum, e.to, v.l)?;
        self.trans(e, last)
    }

    /// From [k *] (a + -- &1 * b) [+ r] = l: [k *] (a - b) [+ r] = l; the same
    /// for -- a and -- &1 * a.
    fn derive_minus(&mut self, g: &Ring, q: MinusCase) -> Result<Equation> {
        let v = g.vars;
        let e = self.minus(g, v.a, q.difference.then_some(v.b))?;
        let e = self.inside(g, q.factor.then_some(v.k), e, q.rest.then_some(v.r))?;
        let last = self.premise(q.sum, e.to, v.l)?;
        self.trans(e, last)
    }

    // ---- rules for a sum of lists ----

    /// The variable for list number `i` from the front.
    pub fn list_var(&mut self, g: &Ring, i: usize) -> Tm {
        let name = self.name(&format!("h{i}"));
        self.var(name, g.ty)
    }

    /// The sum h0 + (h1 + .. (list [+ r])). None if nothing is left.
    fn lists(&mut self, g: &Ring, spot: Spot, list: Option<Tm>) -> Option<Tm> {
        let mut t = match (list, spot.below) {
            (Some(l), true) => Some(g.plus(self, l, g.vars.r)),
            (None, true) => Some(g.vars.r),
            (l, false) => l,
        };
        for i in (0..spot.above).rev() {
            let h = self.list_var(g, i);
            t = Some(t.map_or(h, |t| g.plus(self, h, t)));
        }
        t
    }

    /// t = x + rest for a variable x that is a summand of t. The rest keeps
    /// its form; it is None if t is x.
    fn extract(&mut self, g: &Ring, t: Tm, x: Tm) -> Result<(Equation, Option<Tm>)> {
        if t == x {
            return Ok((Equation::same(t), None));
        }
        let Shape::Add(a, b) = g.shape(self, &self.tools.numerals.digits, t) else { return Err("not a summand".into()) };
        if a == x {
            return Ok((Equation::same(t), Some(b)));
        }
        if self.is_free(x, a) {
            // (x + q) + b = x + (q + b)
            let (e, q) = self.extract(g, a, x)?;
            let q = q.ok_or("not a summand")?;
            let e = self.binary(g.add, e, Equation::same(b))?;
            let d = self.add_assoc(g, x, q, b)?;
            return Ok((self.trans(e, d)?, Some(g.plus(self, q, b))));
        }
        let (e, q) = self.extract(g, b, x)?;
        let e = self.binary(g.add, Equation::same(a), e)?;
        let (d, rest) = match q {
            None => (self.add_comm(g, a, x)?, a),
            Some(q) => {
                // a + (x + q) = x + (a + q)
                let swap = self.derived(g, Case::Swap)?;
                let d = self.apply(swap, &[(g.vars.x, Some(a)), (g.vars.y, Some(x)), (g.vars.z, Some(q))], &[])?;
                (d, g.plus(self, a, q))
            }
        };
        Ok((self.trans(e, d)?, Some(rest)))
    }

    /// x + (y + z) = y + (x + z)
    fn derive_swap(&mut self, g: &Ring) -> Result<Equation> {
        let v = g.vars;
        let e = self.add_assoc(g, v.x, v.y, v.z)?;
        let e = self.sym(e)?;
        let comm = self.add_comm(g, v.x, v.y)?;
        let comm = self.inside(g, None, comm, Some(v.z))?;
        let e = self.trans(e, comm)?;
        let d = self.add_assoc(g, v.y, v.x, v.z)?;
        self.trans(e, d)
    }

    /// Puts x in front of the list a at the spot:
    /// x + (h0 + .. (a [+ r])) = h0 + .. ((x + a) [+ r])
    fn derive_insert(&mut self, g: &Ring, spot: Spot) -> Result<Equation> {
        let list = g.plus(self, g.vars.x, g.vars.a);
        let t = self.lists(g, spot, Some(list)).ok_or("no list")?;
        let (e, _) = self.extract(g, t, g.vars.x)?;
        self.sym(e)
    }

    /// Adds x to the first summand of the list at the spot. From x + y = z:
    /// x + (h0 + .. ((y [+ v]) [+ r])) = h0 + .. ((z [+ v]) [+ r]). If `zero`,
    /// z is 0 and is left out of the result.
    fn derive_combine(&mut self, g: &Ring, spot: Spot, tail: bool, zero: bool) -> Result<Equation> {
        let v = g.vars;
        let tail = tail.then_some(v.v);
        let list = |s: &mut Self, y: Tm| tail.map_or(y, |v| g.plus(s, y, v));
        let t = list(self, v.y);
        let t = self.lists(g, spot, Some(t)).ok_or("no list")?;
        // x + (y + rest) = (x + y) + rest
        let (e, rest) = self.extract(g, t, v.y)?;
        let rest = rest.ok_or("a single summand needs no rule")?;
        let e = self.binary(g.add, Equation::same(v.x), e)?;
        let d = self.add_assoc(g, v.x, v.y, rest)?;
        let d = self.sym(d)?;
        let e = self.trans(e, d)?;
        let sum = g.plus(self, v.x, v.y);
        let sum = self.assume_eq(sum, if zero { g.zero } else { v.z })?;
        let sum = self.binary(g.add, sum, Equation::same(rest))?;
        let e = self.trans(e, sum)?;
        let last = if zero {
            self.zero_add(g, rest)?
        } else {
            let t = list(self, v.z);
            let t = self.lists(g, spot, Some(t)).ok_or("no list")?;
            let (e, _) = self.extract(g, t, v.z)?;
            self.sym(e)?
        };
        self.trans(e, last)
    }

    /// Takes the first summand off the list at the spot. From
    /// h0 + .. ([v] [+ r]) = s: h0 + .. ((x [+ v]) [+ r]) = x + s.
    fn derive_take(&mut self, g: &Ring, spot: Spot, tail: bool, changed: bool) -> Result<Equation> {
        let v = g.vars;
        let list = if tail { g.plus(self, v.x, v.v) } else { v.x };
        let t = self.lists(g, spot, Some(list)).ok_or("no list")?;
        let (e, rest) = self.extract(g, t, v.x)?;
        let last = self.premise(changed, rest.ok_or("a single summand needs no rule")?, v.s)?;
        let last = self.binary(g.add, Equation::same(v.x), last)?;
        self.trans(e, last)
    }

    // ---- rules for monomials ----

    /// From c + k = j: c * a + k * a = j * a. A number 1 is left out before a,
    /// and if j is 0, the right side is 0.
    fn derive_coefficients(&mut self, g: &Ring, first: bool, second: bool, total: Total) -> Result<Equation> {
        let v = g.vars;
        // to the common factor a in front
        let mut turn = |there: bool, c: Tm| {
            if there {
                return self.mul_comm(g, c, v.a);
            }
            let e = self.mul_one(g, v.a)?;
            self.sym(e)
        };
        let (a, b) = (turn(first, v.c)?, turn(second, v.k)?);
        let e = self.binary(g.add, a, b)?;
        let (c, k) = (if first { v.c } else { g.one }, if second { v.k } else { g.one });
        let d = self.distrib(g, v.a, c, k)?;
        let d = self.sym(d)?;
        let e = self.trans(e, d)?;
        // a * (c + k) = a * j
        let sum = g.plus(self, c, k);
        let j = match total {
            Total::Zero => g.zero,
            Total::One => g.one,
            Total::Other => v.j,
        };
        let sum = self.assume_eq(sum, j)?;
        let sum = self.inside(g, Some(v.a), sum, None)?;
        let e = self.trans(e, sum)?;
        let last = match total {
            Total::Zero => self.mul_zero(g, v.a)?,
            Total::One => self.mul_one(g, v.a)?,
            Total::Other => self.mul_comm(g, v.a, v.j)?,
        };
        self.trans(e, last)
    }

    /// From m + n = p, x pow m = a, x pow n = b and a * b = c: x pow p = c.
    fn derive_power(&mut self, g: &Ring) -> Result<Equation> {
        let v = g.vars;
        let e = self.equation(g.laws.pow_add.ok_or("no law about powers")?)?;
        let Shape::Mul(x, y) = self.shape(g, e.from) else { return Err("pow_add has another form".into()) };
        let e = self.sym(e)?;
        let (a, b) = (self.assume_eq(x, v.a)?, self.assume_eq(y, v.b)?);
        let product = self.binary(g.mul, a, b)?;
        let e = self.trans(e, product)?;
        let c = self.assume_eq(product.to, v.c)?;
        self.trans(e, c)
    }
}
