//! Equations about one or two summands.

use super::ring::{field, Monomial, Ring, Shape};
use super::rules::{Case, ProductCase, Prover, Total};
use crate::passes::reprove::numerals::Digits;
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::{Result, Thm, Tm, NO_HYPS};

/// Powers with a larger exponent are not evaluated.
const MAX_EXPONENT: u64 = 4096;

/// Equations of the old proof with a sum, a product or a power on the left
/// and something else on the right, such as 3 * 5 = 15.
///
/// They cost nothing, and they have the form that the old proof goes on with.
pub struct Facts {
    /// left side, right side (both nameless) and theorem, sorted; the oldest
    /// theorem for each equation
    list: Vec<(Tm, Tm, Thm)>,
}

impl Facts {
    /// One look at every theorem.
    pub fn new<'g>(s: &mut Steps, rings: impl Iterator<Item = &'g Ring>, digits: &Digits) -> Facts {
        let rings: Vec<&Ring> = rings.collect();
        let mut list = vec![];
        for i in (0..s.old).filter(|&i| s.hyps_id(i) == NO_HYPS).collect::<Vec<_>>() {
            let Some((l, r)) = s.dest_eq(s.concl(i)) else { continue };
            let Some(g) = rings.iter().find(|g| g.ty == s.type_of(l)) else { continue };
            let compound = matches!(g.shape(s, digits, l), Shape::Add(..) | Shape::Mul(..) | Shape::Pow(..));
            if compound && !matches!(g.shape(s, digits, r), Shape::Add(..) | Shape::Sub(..)) {
                list.push((s.alpha(l), s.alpha(r), i));
            }
        }
        list.sort_unstable();
        list.dedup_by_key(|f| (f.0, f.1));
        Facts { list }
    }

    /// Right sides and theorems for a left side, from before the goal.
    fn about<'a>(&'a self, left: Tm, goal: Thm) -> impl Iterator<Item = (Tm, Thm)> + 'a {
        let start = self.list.partition_point(|f| f.0 < left);
        self.list[start..].iter().take_while(move |f| f.0 == left).filter(move |f| f.2 < goal).map(|f| (f.1, f.2))
    }
}

/// In these functions `form` is the form in which the result is wanted, if
/// that is known.
impl Prover<'_, '_> {
    pub fn shape(&self, g: &Ring, t: Tm) -> Shape {
        g.shape(self, &self.tools.numerals.digits, t)
    }

    pub fn monomial(&mut self, g: &Ring, t: Tm) -> Option<Monomial> {
        self.tools.polynomials.monomial(self.steps, g, t)
    }

    pub fn value(&mut self, g: &Ring, t: Tm) -> u64 {
        self.tools.polynomials.value(self.steps, g, t)
    }

    /// Is `t` made of numbers only?
    fn is_constant(&mut self, g: &Ring, t: Tm) -> bool {
        self.monomial(g, t).is_some_and(Monomial::is_constant)
    }

    fn is_literal(&self, g: &Ring, t: Tm) -> bool {
        g.literal(self, &self.tools.numerals.digits, t).is_some()
    }

    /// Splits c * x into a number c and x. The number can be missing.
    fn coefficient(&mut self, g: &Ring, t: Tm) -> (Option<Tm>, Tm) {
        match self.shape(g, t) {
            Shape::Mul(c, x) if self.is_constant(g, c) => (Some(c), x),
            _ => (None, t),
        }
    }

    /// An equation of the old proof from `t` to the wanted form or, except for
    /// 0, to some other monomial with the value `m`; a number must be equal to
    /// a literal.
    fn fact(&mut self, g: &Ring, t: Tm, m: Monomial, form: Option<Tm>) -> Result<Option<Equation>> {
        let (left, form) = (self.alpha(t), form.map(|w| self.alpha(w)));
        let mut found = None;
        for (right, th) in self.tools.facts.about(left, self.steps.goal()) {
            if Some(right) == form {
                return self.equation(th).map(Some);
            }
            if found.is_none() && right != left && !m.is_zero() {
                let named = self.steps.dest_eq(self.steps.concl(th)).map_or(right, |e| e.1);
                let good = if m.is_constant() {
                    g.literal(self.steps, &self.tools.numerals.digits, named).is_some()
                } else {
                    self.tools.polynomials.monomial(self.steps, g, named) == Some(m)
                };
                if good {
                    found = Some(th);
                }
            }
        }
        found.map(|th| self.equation(th)).transpose()
    }

    /// a * b = t for two monomials, not 0.
    pub fn product(&mut self, g: &Ring, a: Tm, b: Tm, form: Option<Tm>) -> Result<Equation> {
        let (Some(ma), Some(mb)) = (self.monomial(g, a), self.monomial(g, b)) else { return Err("not a monomial".into()) };
        let t = g.times(self, a, b);
        if form.is_some_and(|w| self.alpha_eq(w, t)) {
            return Ok(Equation::same(t));
        }
        if let Some(e) = self.fact(g, t, ma.times(mb), form)? {
            return Ok(e);
        }
        match (ma.is_constant(), mb.is_constant()) {
            (true, true) => return self.constant_product(g, a, b),
            (false, true) => {
                let e = self.mul_comm(g, a, b)?;
                let l = self.product(g, b, a, form)?;
                return self.trans(e, l);
            }
            (false, false) => return Err("a product of two factors that are no numbers".into()),
            (true, false) => {}
        }
        // a * (c * x) = (a * c) * x for a number c
        let (swapped, c, x) = match self.shape(g, b) {
            Shape::Mul(c, x) if self.is_constant(g, c) => (false, c, x),
            Shape::Mul(x, c) if self.is_constant(g, c) => (true, c, x),
            _ => {
                let n = self.normal(g, b)?;
                if n.thm.is_none() {
                    return Ok(Equation::same(t));
                }
                let e = self.binary(g.mul, Equation::same(a), n)?;
                let l = self.product(g, a, n.to, form)?;
                return self.trans(e, l);
            }
        };
        let j = self.product(g, a, c, None)?;
        let e = self.product(g, j.to, x, form)?;
        self.factor(g, Some(a), (swapped, c, x), None, j, e)
    }

    /// From k * c = j and j * a [+ r] = l: [k *] (c * a) [+ r] = l, or the
    /// same with a * c if `swapped`. Without k, j is c = c.
    pub fn factor(
        &mut self,
        g: &Ring,
        k: Option<Tm>,
        (swapped, c, a): (bool, Tm, Tm),
        r: Option<Tm>,
        j: Equation,
        l: Equation,
    ) -> Result<Equation> {
        let case = ProductCase { factor: k.is_some(), rest: r.is_some(), swapped, product: j.thm.is_some(), sum: l.thm.is_some() };
        let (rule, v) = (self.derived(g, Case::Product(case))?, g.vars);
        let pairs = [(v.k, k), (v.c, Some(c)), (v.a, Some(a)), (v.r, r), (v.j, Some(j.to)), (v.l, Some(l.to))];
        self.apply(rule, &pairs, &[j, l])
    }

    /// a + b = t for two monomials of the same kind; t is 0 if they cancel.
    pub fn sum(&mut self, g: &Ring, a: Tm, b: Tm, form: Option<Tm>) -> Result<Equation> {
        let (Some(ma), Some(mb)) = (self.monomial(g, a), self.monomial(g, b)) else { return Err("not a monomial".into()) };
        let m = Monomial { coeff: field::add(ma.coeff, mb.coeff), kind: ma.kind };
        let (m, form) = if m.is_zero() { (Monomial { coeff: 0, kind: 0 }, Some(g.zero)) } else { (m, form) };
        let t = g.plus(self, a, b);
        if let Some(e) = self.fact(g, t, m, form)? {
            return Ok(e);
        }
        let t = g.plus(self, b, a);
        if let Some(e) = self.fact(g, t, m, form)? {
            let comm = self.add_comm(g, a, b)?;
            return self.trans(comm, e);
        }
        if ma.is_constant() {
            return self.constant_sum(g, a, b);
        }
        // c * x + k * x = (c + k) * x
        let ((c, x), (k, y)) = (self.coefficient(g, a), self.coefficient(g, b));
        if self.alpha_eq(x, y) {
            let j = self.constant_sum(g, c.unwrap_or(g.one), k.unwrap_or(g.one))?;
            let total = match j.to {
                t if t == g.zero => Total::Zero,
                t if t == g.one => Total::One,
                _ => Total::Other,
            };
            let rule = self.derived(g, Case::Coefficients { first: c.is_some(), second: k.is_some(), total })?;
            let v = g.vars;
            return self.apply(rule, &[(v.c, c), (v.k, k), (v.a, Some(x)), (v.j, Some(j.to))], &[j]);
        }
        // write y as x, or both in another form
        let e = self.reform(g, y, Some(x))?;
        let (a, b) =
            if e.thm.is_some() { (Equation::same(a), self.inside(g, k, e, None)?) } else { (self.normal(g, a)?, self.normal(g, b)?) };
        if a.thm.is_none() && b.thm.is_none() {
            return Err("summands of one kind in different forms".into());
        }
        let e = self.binary(g.add, a, b)?;
        let l = self.sum(g, a.to, b.to, form)?;
        self.trans(e, l)
    }

    /// t = the wanted form, if there is a way; else t stays.
    pub fn reform(&mut self, g: &Ring, t: Tm, form: Option<Tm>) -> Result<Equation> {
        let same = Equation::same(t);
        let Some(w) = form else { return Ok(same) };
        let Some(m) = self.monomial(g, w) else { return Ok(same) };
        if self.alpha_eq(t, w) || self.monomial(g, t) != Some(m) {
            return Ok(same);
        }
        if let Some(e) = self.fact(g, t, m, form)? {
            if self.alpha_eq(e.to, w) {
                return Ok(e);
            }
        }
        if let (Shape::Mul(a, b), Shape::Mul(c, d)) = (self.shape(g, t), self.shape(g, w)) {
            if self.alpha_eq(a, d) && self.alpha_eq(b, c) {
                return self.mul_comm(g, a, b);
            }
        }
        // both sides have the same normal form
        let (a, b) = (self.normal(g, t)?, self.normal(g, w)?);
        if !self.alpha_eq(a.to, b.to) {
            return Ok(same);
        }
        let b = self.sym(b)?;
        self.trans(a, b)
    }

    /// The normal form of a monomial: a literal, or c * x with a literal c in
    /// front of an x without numbers. If c is 1 it is left out.
    fn normal(&mut self, g: &Ring, t: Tm) -> Result<Equation> {
        if self.is_constant(g, t) {
            return self.evaluate(g, t);
        }
        // t = c * x
        let e = match self.shape(g, t) {
            Shape::Neg(a) => self.minus(g, a, None)?,
            Shape::Mul(x, c) if self.is_constant(g, c) => self.mul_comm(g, x, c)?,
            _ => Equation::same(t),
        };
        let (Some(c), x) = self.coefficient(g, e.to) else { return Ok(Equation::same(t)) };
        // x = [d *] y
        let n = self.normal(g, x)?;
        let inside = self.inside(g, Some(c), n, None)?;
        let e = self.trans(e, inside)?;
        let (d, y) = self.coefficient(g, n.to);
        let j = match d {
            Some(d) => {
                let cd = g.times(self, c, d);
                self.evaluate(g, cd)?
            }
            None => self.evaluate(g, c)?,
        };
        let l = if j.to == g.one { self.one_mul(g, y)? } else { Equation::same(g.times(self, j.to, y)) };
        let last = match d {
            Some(d) => self.factor(g, Some(c), (false, d, y), None, j, l)?,
            None => {
                let e = self.inside_left(g, j, y)?;
                self.trans(e, l)?
            }
        };
        self.trans(e, last)
    }

    /// From a = b: a * x = b * x.
    fn inside_left(&mut self, g: &Ring, e: Equation, x: Tm) -> Result<Equation> {
        self.binary(g.mul, e, Equation::same(x))
    }

    // ---- numbers ----

    /// t = the literal, for a number t that is a product, a power or has a
    /// sign.
    pub fn evaluate(&mut self, g: &Ring, t: Tm) -> Result<Equation> {
        if self.is_literal(g, t) {
            return Ok(Equation::same(t));
        }
        let m = self.monomial(g, t).ok_or("not a number")?;
        if let Some(e) = self.fact(g, t, m, None)? {
            return Ok(e);
        }
        let e = match self.shape(g, t) {
            Shape::Mul(a, b) => {
                let (a, b) = (self.evaluate(g, a)?, self.evaluate(g, b)?);
                let e = self.binary(g.mul, a, b)?;
                let l = self.literal_product(g, a.to, b.to)?;
                self.trans(e, l)?
            }
            Shape::Neg(a) => {
                let e = self.minus(g, a, None)?;
                let l = self.evaluate(g, e.to)?;
                self.trans(e, l)?
            }
            Shape::Pow(x, n) => self.power(g, x, n)?,
            _ => return Err("a number that is no literal".into()),
        };
        Ok(e)
    }

    /// x pow n = c for a literal x.
    fn power(&mut self, g: &Ring, x: Tm, n: Tm) -> Result<Equation> {
        let (v, digits) = (g.vars, self.tools.numerals.digits);
        if !self.is_literal(g, x) {
            return Err("a power of a number that is no literal".into());
        }
        let k = digits.small_value(self, n).filter(|&k| k <= MAX_EXPONENT).ok_or("a large exponent")?;
        if k < 2 {
            let law = if k == 0 { g.laws.pow_zero } else { g.laws.pow_one };
            return self.apply(law.ok_or("no law about powers")?, &[(v.x, Some(x))], &[]);
        }
        let (m, l) = (digits.numeral(self, k / 2), digits.numeral(self, k - k / 2));
        let sum = self.tools.numerals.sum(self.steps, m, l)?;
        let pow = self.app(g.pow.ok_or("no powers")?, x);
        let (a, b) = (self.app(pow, m), self.app(pow, l));
        let (a, b) = (self.evaluate(g, a)?, self.evaluate(g, b)?);
        let c = self.literal_product(g, a.to, b.to)?;
        let rule = self.derived(g, Case::Power)?;
        let pairs = [(v.x, x), (v.m, m), (v.n, l), (v.p, n), (v.a, a.to), (v.b, b.to), (v.c, c.to)];
        self.apply(rule, &pairs.map(|(v, t)| (v, Some(t))), &[sum, a, b, c])
    }

    /// a * b = c for two numbers. Powers of the same number give a power.
    fn constant_product(&mut self, g: &Ring, a: Tm, b: Tm) -> Result<Equation> {
        let v = g.vars;
        if let (Shape::Pow(x, m), Shape::Pow(y, n), Some(law)) = (self.shape(g, a), self.shape(g, b), g.laws.pow_add) {
            if self.alpha_eq(x, y) {
                let e = self.tools.numerals.sum(self.steps, m, n)?;
                return self.apply(law, &[(v.x, Some(x)), (v.m, Some(m)), (v.n, Some(n)), (v.p, Some(e.to))], &[e]);
            }
        }
        let t = g.times(self, a, b);
        self.evaluate(g, t)
    }

    /// a + b = c for two numbers.
    fn constant_sum(&mut self, g: &Ring, a: Tm, b: Tm) -> Result<Equation> {
        let (a, b) = (self.evaluate(g, a)?, self.evaluate(g, b)?);
        let e = self.binary(g.add, a, b)?;
        let l = self.literal_sum(g, a.to, b.to)?;
        self.trans(e, l)
    }

    fn literal(&self, g: &Ring, t: Tm) -> Result<(bool, Tm)> {
        g.literal(self, &self.tools.numerals.digits, t).ok_or("a number that is no literal".into())
    }

    fn literal_product(&mut self, g: &Ring, a: Tm, b: Tm) -> Result<Equation> {
        let v = g.vars;
        let ((minus_a, m), (minus_b, n)) = (self.literal(g, a)?, self.literal(g, b)?);
        let e = self.tools.numerals.product(self.steps, m, n)?;
        let Some(laws) = &g.laws.signs else { return Ok(e) };
        let law = match (minus_a, minus_b) {
            (false, false) => laws.mul_pp,
            (false, true) => laws.mul_pn,
            (true, false) => laws.mul_np,
            (true, true) => laws.mul_nn,
        };
        self.apply(law, &[(v.m, Some(m)), (v.n, Some(n)), (v.p, Some(e.to))], &[e])
    }

    fn literal_sum(&mut self, g: &Ring, a: Tm, b: Tm) -> Result<Equation> {
        let ((minus_a, x), (minus_b, y)) = (self.literal(g, a)?, self.literal(g, b)?);
        let Some(laws) = &g.laws.signs else { return self.tools.numerals.sum(self.steps, x, y) };
        // compare the numbers, for different signs the positive one first
        let (positive, negative) = if minus_a { (y, x) } else { (x, y) };
        let (less, d) = self.tools.numerals.difference(self.steps, positive, negative)?;
        // the laws are about natural numbers m + n = p
        let (law, m, n) = match (minus_a, minus_b, less) {
            (false, false, _) => (laws.add_pp, x, y),
            (true, true, _) => (laws.add_nn, x, y),
            (false, true, false) => (laws.add_pn, d, y),
            (false, true, true) => (laws.sub_pn, d, x),
            (true, false, false) => (laws.add_np, d, x),
            (true, false, true) => (laws.sub_np, d, y),
        };
        let e = self.tools.numerals.sum(self.steps, m, n)?;
        let v = g.vars;
        self.apply(law, &[(v.m, Some(m)), (v.n, Some(n)), (v.p, Some(e.to))], &[e])
    }
}
