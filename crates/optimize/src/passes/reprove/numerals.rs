//! Sums and products of binary numerals.
//!
//! The recorded laws are about one digit, for example
//! `x + y = z |- BIT0 x + BIT1 y = BIT1 z`. Applied four times to variables
//! they give a rule for four digits, which then costs three inferences for
//! each use. The rules are made when they are first needed.

use super::laws::Laws;
use super::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Proof, Result, Term, Terms, Thm, Tm, Ty};

/// The constants of binary numerals, `NUMERAL (BIT1 (BIT0 .. _0))`.
#[derive(Clone, Copy, Debug)]
pub struct Digits {
    pub numeral: Tm,
    pub bit0: Tm,
    pub bit1: Tm,
    pub zero: Tm,
}

impl Digits {
    /// Splits `BIT0 t` and `BIT1 t` into the lowest digit and `t`.
    pub fn split(&self, k: &Terms, t: Tm) -> Option<(bool, Tm)> {
        match k.term(t) {
            Term::App { fun, arg } if fun == self.bit0 => Some((false, arg)),
            Term::App { fun, arg } if fun == self.bit1 => Some((true, arg)),
            _ => None,
        }
    }

    /// The digits of a closed numeral without `NUMERAL`, lowest first.
    pub fn read(&self, k: &Terms, mut t: Tm) -> Option<Vec<bool>> {
        let mut digits = vec![];
        while t != self.zero {
            let (digit, rest) = self.split(k, t)?;
            digits.push(digit);
            t = rest;
        }
        Some(digits)
    }

    /// The number with these digits, without `NUMERAL`.
    pub fn write(&self, k: &mut Proof, digits: &[bool]) -> Tm {
        let top = digits.iter().rposition(|&d| d).map_or(0, |i| i + 1);
        self.prepend(k, &digits[..top], self.zero)
    }

    /// The digits in front of the number `t`.
    pub fn prepend(&self, k: &mut Proof, digits: &[bool], t: Tm) -> Tm {
        digits.iter().rev().fold(t, |t, &d| k.app(if d { self.bit1 } else { self.bit0 }, t))
    }

    /// `t` for `NUMERAL t`, if that is closed.
    pub fn of_numeral(&self, k: &Terms, t: Tm) -> Option<Tm> {
        let Term::App { fun, arg } = k.term(t) else { return None };
        if fun != self.numeral {
            return None;
        }
        let mut rest = arg;
        while rest != self.zero {
            rest = self.split(k, rest)?.1;
        }
        Some(arg)
    }

    /// The numeral for `n`.
    pub fn numeral(&self, k: &mut Proof, n: u64) -> Tm {
        let digits: Vec<bool> = (0..64).map(|i| n >> i & 1 == 1).collect();
        let t = self.write(k, &digits);
        k.app(self.numeral, t)
    }

    /// The value of a numeral if it is below 2^62.
    pub fn small_value(&self, k: &Terms, numeral: Tm) -> Option<u64> {
        let digits = self.read(k, self.of_numeral(k, numeral)?)?;
        let top = digits.iter().rposition(|&d| d).map_or(0, |i| i + 1);
        (top <= 62).then(|| digits[..top].iter().rev().fold(0, |n, &d| 2 * n + d as u64))
    }
}

/// Digits per step.
const CHUNK: usize = 4;

/// What is evaluated: x + y, SUC (x + y) or SUC x.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Op {
    Add,
    AddSuc,
    Suc,
}

/// A rule for the lowest digits of the operands.
#[derive(Clone, Copy)]
struct DigitRule {
    thm: Thm,
    /// what its hypothesis says about the higher digits, if it has one
    rest: Option<Op>,
}

/// Arithmetic on numerals. `x`, `y` and so on are terms without `NUMERAL`
/// unless a function says something else.
#[derive(Clone)]
pub struct Numerals {
    pub digits: Digits,
    /// the type of the natural numbers
    pub ty: Ty,
    laws: DigitLaws,
    v: Vars,
    pub(super) add: Tm,
    pub(super) mul: Tm,
    pub(super) suc: Tm,
    sum_rules: FastMap<(Op, Tm, Tm), DigitRule>,
    /// by the lowest digits of the second factor
    product_rules: FastMap<Tm, Thm>,
    products: FastMap<(Tm, Tm), Thm>,
    sums: Option<FastMap<(Op, Tm, Tm), Equation>>,
}

#[derive(Clone)]
struct DigitLaws {
    /// by the digits of the operands, without and with SUC
    add: [[[Thm; 2]; 2]; 2],
    add_zero: Thm,
    zero_add: Thm,
    suc_add_zero: Thm,
    suc_zero_add: Thm,
    suc_zero: Thm,
    suc_0: Thm,
    suc_1: Thm,
    mul_0: Thm,
    mul_split: Thm,
    mul_one: Thm,
    mul_zero: Thm,
    mul_comm: Thm,
    numeral_add: Thm,
    numeral_mul: Thm,
}

#[derive(Clone, Copy)]
struct Vars {
    x: Tm,
    y: Tm,
    z: Tm,
    w: Tm,
    c: Tm,
    u: Tm,
    p: Tm,
    e: Tm,
}

impl Numerals {
    /// Fails if the laws do not hold in the proof, for example because it has
    /// no numerals.
    pub fn new(laws: &Laws, s: &mut Steps) -> Result<Numerals> {
        let mut law = |name: &str| laws.get(s, name);
        let mut add = [[[0; 2]; 2]; 2];
        for (name, add) in ["digit_add", "digit_suc_add"].into_iter().zip(&mut add) {
            for (a, add) in add.iter_mut().enumerate() {
                for (b, add) in add.iter_mut().enumerate() {
                    *add = law(&format!("{name}_{a}{b}"))?;
                }
            }
        }
        let laws = DigitLaws {
            add,
            add_zero: law("digit_add_zero")?,
            zero_add: law("digit_zero_add")?,
            suc_add_zero: law("digit_suc_add_zero")?,
            suc_zero_add: law("digit_suc_zero_add")?,
            suc_zero: law("digit_suc_zero")?,
            suc_0: law("digit_suc_0")?,
            suc_1: law("digit_suc_1")?,
            mul_0: law("digit_mul_0")?,
            mul_split: law("digit_mul_split")?,
            mul_one: law("digit_mul_one")?,
            mul_zero: law("digit_mul_zero")?,
            mul_comm: law("digit_mul_comm")?,
            numeral_add: law("numeral_add")?,
            numeral_mul: law("numeral_mul")?,
        };
        // read the constants from the statements
        let app = |t: Tm| match s.term(t) {
            Term::App { fun, arg } => Ok((fun, arg)),
            _ => Err("a law about digits has another form"),
        };
        let sides = |i: Thm| s.dest_eq(s.concl(i)).ok_or("a law about digits is not an equation");
        let (sum, z) = sides(laws.add[0][0][1])?; // BIT0 x + BIT1 y = BIT1 z
        let (add_x, _) = app(sum)?;
        let (add, x) = app(add_x)?;
        let (bit0, bit1) = (app(x)?.0, app(z)?.0);
        let (suc, zero) = app(sides(laws.suc_zero)?.0)?; // SUC _0 = ..
        let (mul, _) = app(app(sides(laws.mul_zero)?.0)?.0)?; // x * _0 = ..
        let (numeral, _) = app(sides(laws.numeral_add)?.1)?; // .. = NUMERAL z
        let ty = s.type_of(z);
        let mut var = |name| {
            let name = s.name(name);
            s.var(name, ty)
        };
        let v = Vars { x: var("x"), y: var("y"), z: var("z"), w: var("w"), c: var("c"), u: var("u"), p: var("p"), e: var("e") };
        Ok(Numerals {
            digits: Digits { numeral, bit0, bit1, zero },
            ty,
            laws,
            v,
            add,
            mul,
            suc,
            sum_rules: FastMap::default(),
            product_rules: FastMap::default(),
            products: FastMap::default(),
            sums: None,
        })
    }

    // ---- numerals with the constant NUMERAL ----

    /// `m + n = p` for two numerals.
    pub fn sum(&mut self, s: &mut Steps, m: Tm, n: Tm) -> Result<Equation> {
        let (x, y) = self.operands(s, m, n)?;
        let e = self.evaluate(s, Op::Add, x, y)?;
        s.apply(self.laws.numeral_add, &[(self.v.x, Some(x)), (self.v.y, Some(y)), (self.v.z, Some(e.to))], &[e])
    }

    /// `m * n = p` for two numerals.
    pub fn product(&mut self, s: &mut Steps, m: Tm, n: Tm) -> Result<Equation> {
        let (x, y) = self.operands(s, m, n)?;
        let e = self.multiply(s, x, y)?;
        s.apply(self.laws.numeral_mul, &[(self.v.x, Some(x)), (self.v.y, Some(y)), (self.v.z, Some(e.to))], &[e])
    }

    /// Is m less than n, and the numeral of the difference.
    pub fn difference(&self, s: &mut Steps, m: Tm, n: Tm) -> Result<(bool, Tm)> {
        let (x, y) = self.operands(s, m, n)?;
        let (x, y) = (self.digits.read(s, x).unwrap_or_default(), self.digits.read(s, y).unwrap_or_default());
        let digit = |v: &[bool], i: usize| *v.get(i).unwrap_or(&false);
        let n = x.len().max(y.len());
        let less = (0..n).rev().map(|i| (digit(&x, i), digit(&y, i))).find(|(a, b)| a != b).is_some_and(|(a, _)| !a);
        let (big, small) = if less { (y, x) } else { (x, y) };
        let mut borrow = false;
        let mut d = vec![];
        for i in 0..n {
            let (a, b) = (digit(&big, i), digit(&small, i));
            d.push(a ^ b ^ borrow);
            borrow = !a & (b | borrow) | b & borrow;
        }
        let d = self.digits.write(s, &d);
        Ok((less, s.app(self.digits.numeral, d)))
    }

    fn operands(&self, s: &Steps, m: Tm, n: Tm) -> Result<(Tm, Tm)> {
        match (self.digits.of_numeral(s, m), self.digits.of_numeral(s, n)) {
            (Some(x), Some(y)) => Ok((x, y)),
            _ => Err("not a numeral".into()),
        }
    }

    // ---- sums ----

    /// From y * x = z: x * y = z.
    pub fn commute(&self, s: &mut Steps, e: Equation, x: Tm, y: Tm) -> Result<Equation> {
        s.apply(self.laws.mul_comm, &[(self.v.x, Some(x)), (self.v.y, Some(y)), (self.v.z, Some(e.to))], &[e])
    }

    pub(super) fn with_sum_cache(mut self) -> Self {
        self.sums = Some(FastMap::default());
        self
    }

    /// The value of x + y.
    pub fn add(&mut self, s: &mut Steps, x: Tm, y: Tm) -> Result<Equation> {
        self.evaluate(s, Op::Add, x, y)
    }

    /// Splits off the lowest digits and replaces the rest by `v`. A short
    /// number stays as it is.
    fn split(&self, s: &mut Steps, x: Tm, v: Tm) -> (Tm, Option<Tm>) {
        let (mut digits, mut rest) = (vec![], x);
        while let Some((d, t)) = self.digits.split(s, rest).filter(|_| digits.len() < CHUNK) {
            digits.push(d);
            rest = t;
        }
        if rest == self.digits.zero {
            return (x, None);
        }
        (self.digits.prepend(s, &digits, v), Some(rest))
    }

    fn operation(&self, s: &mut Steps, op: Op, x: Tm, y: Tm) -> Tm {
        let sum = match op {
            Op::Suc => x,
            _ => {
                let f = s.app(self.add, x);
                s.app(f, y)
            }
        };
        if op == Op::Add {
            sum
        } else {
            s.app(self.suc, sum)
        }
    }

    /// The value of x + y, SUC (x + y) or SUC x; `y` is ignored in the last
    /// case.
    pub(super) fn evaluate(&mut self, s: &mut Steps, op: Op, x: Tm, y: Tm) -> Result<Equation> {
        let key = (op, x, y);
        if let Some(&e) = self.sums.as_ref().and_then(|sums| sums.get(&key)).filter(|e| e.thm.is_none_or(|th| s.after(th) <= s.goal())) {
            return Ok(e);
        }
        let e = self.evaluate_new(s, op, x, y)?;
        if let Some(sums) = &mut self.sums {
            sums.insert(key, e);
        }
        Ok(e)
    }

    fn evaluate_new(&mut self, s: &mut Steps, op: Op, x: Tm, y: Tm) -> Result<Equation> {
        let v = self.v;
        let (low_x, high_x) = self.split(s, x, v.x);
        let (low_y, high_y) = if op == Op::Suc { (self.digits.zero, None) } else { self.split(s, y, v.y) };
        let key = (op, low_x, low_y);
        let rule = match self.sum_rules.get(&key) {
            Some(&r) => r,
            None => {
                let sharing = s.set_sharing(true);
                let r = self.digit_rule(s, op, low_x, low_y);
                s.set_sharing(sharing);
                *self.sum_rules.entry(key).or_insert(r?)
            }
        };
        let rest = match rule.rest {
            None => None,
            // only one operand has higher digits
            Some(Op::Suc) => Some(self.evaluate(s, Op::Suc, high_x.or(high_y).unwrap_or(self.digits.zero), self.digits.zero)?),
            Some(op) => {
                let zero = self.digits.zero;
                Some(self.evaluate(s, op, high_x.unwrap_or(zero), high_y.unwrap_or(zero))?)
            }
        };
        let premises = rest.as_slice();
        s.apply(rule.thm, &[(v.x, high_x), (v.y, high_y), (v.z, rest.map(|e| e.to))], premises)
    }

    /// Evaluates digit by digit. Where only variables are left, the value is
    /// assumed to be `z`.
    fn digit_rule(&self, s: &mut Steps, op: Op, x: Tm, y: Tm) -> Result<DigitRule> {
        let (v, l, zero) = (self.v, &self.laws, self.digits.zero);
        let digits = self.digits;
        // the law, terms for x and y in it, and what its premise needs
        let (law, x, y, next) = match (op, digits.split(s, x), digits.split(s, y)) {
            (Op::Suc, None, _) if x == zero => (l.suc_zero, zero, zero, None),
            (Op::Suc, Some((false, x)), _) => (l.suc_0, x, zero, None),
            (Op::Suc, Some((true, x)), _) => (l.suc_1, x, zero, Some(Op::Suc)),
            (Op::Add, ..) if x == zero => (l.zero_add, y, zero, None),
            (Op::Add, ..) if y == zero => (l.add_zero, x, zero, None),
            (Op::AddSuc, ..) if x == zero => (l.suc_zero_add, y, zero, Some(Op::Suc)),
            (Op::AddSuc, ..) if y == zero => (l.suc_add_zero, x, zero, Some(Op::Suc)),
            (_, Some((a, x)), Some((b, y))) => {
                let carry = op == Op::AddSuc;
                let next = if a as u8 + b as u8 + carry as u8 >= 2 { Op::AddSuc } else { Op::Add };
                (l.add[carry as usize][a as usize][b as usize], x, y, Some(next))
            }
            _ => {
                let from = self.operation(s, op, x, y);
                let e = s.assume_eq(from, v.z)?;
                return Ok(DigitRule { thm: e.thm.ok_or("no assumption")?, rest: Some(op) });
            }
        };
        let (premise, rest) = match next {
            None => (None, None),
            Some(op) => {
                let r = self.digit_rule(s, op, x, y)?;
                (Some(s.equation(r.thm)?), r.rest)
            }
        };
        let premises = premise.as_slice();
        let e = s.apply(law, &[(v.x, Some(x)), (v.y, Some(y)), (v.z, premise.map(|e| e.to))], premises)?;
        Ok(DigitRule { thm: e.thm.ok_or("no theorem")?, rest })
    }

    // ---- products ----

    /// The value of x * y, digit by digit of y.
    pub fn multiply(&mut self, s: &mut Steps, x: Tm, y: Tm) -> Result<Equation> {
        if let Some(&th) = self.products.get(&(x, y)) {
            return s.equation(th);
        }
        let e = self.multiply_new(s, x, y)?;
        if let Some(th) = e.thm {
            self.products.insert((x, y), th);
        }
        Ok(e)
    }

    fn multiply_new(&mut self, s: &mut Steps, x: Tm, y: Tm) -> Result<Equation> {
        let v = self.v;
        let zero = self.digits.zero;
        let one = s.app(self.digits.bit1, zero);
        if y == zero {
            return s.apply(self.laws.mul_zero, &[(v.x, Some(x))], &[]);
        }
        if y == one {
            return s.apply(self.laws.mul_one, &[(v.x, Some(x))], &[]);
        }
        if x == zero || x == one {
            let e = self.multiply(s, y, x)?;
            return s.apply(self.laws.mul_comm, &[(v.x, Some(x)), (v.y, Some(y)), (v.z, Some(e.to))], &[e]);
        }
        let (low, high) = self.split(s, y, v.y);
        if let Some(high) = high {
            // x * (D + 16 h) = 16 (x * h) + x * D for the digits D
            let rule = self.product_rule(s, low)?;
            let p = self.multiply(s, x, high)?;
            let digits = self.low_digits(s, low);
            let mut pairs = vec![(v.x, Some(x)), (v.y, Some(high)), (v.p, Some(p.to))];
            if !digits.contains(&true) {
                return s.apply(rule, &pairs, &[p]);
            }
            let low = self.digits.write(s, &digits);
            let e = self.multiply(s, x, low)?;
            let shifted = self.digits.prepend(s, &vec![false; digits.len()], p.to);
            let z = self.evaluate(s, Op::Add, shifted, e.to)?;
            pairs.extend([(v.e, Some(e.to)), (v.z, Some(z.to))]);
            return s.apply(rule, &pairs, &[p, e, z]);
        }
        match self.digits.split(s, y) {
            Some((false, half)) => {
                let e = self.multiply(s, x, half)?;
                s.apply(self.laws.mul_0, &[(v.x, Some(x)), (v.y, Some(half)), (v.z, Some(e.to))], &[e])
            }
            Some((true, half)) => {
                // x * (w + 1) = x * w + x
                let w = s.app(self.digits.bit0, half);
                let u = self.evaluate(s, Op::Add, w, one)?;
                let (p, e) = (self.multiply(s, x, w)?, self.multiply(s, x, one)?);
                let z = self.evaluate(s, Op::Add, p.to, e.to)?;
                let pairs = [(v.x, x), (v.w, w), (v.c, one), (v.u, y), (v.p, p.to), (v.e, e.to), (v.z, z.to)];
                s.apply(self.laws.mul_split, &pairs.map(|(v, t)| (v, Some(t))), &[u, p, e, z])
            }
            None => Err("not a numeral".into()),
        }
    }

    fn low_digits(&self, s: &Steps, mut t: Tm) -> Vec<bool> {
        let mut digits = vec![];
        while let Some((d, rest)) = self.digits.split(s, t) {
            digits.push(d);
            t = rest;
        }
        digits
    }

    /// For `low` = D y with digits D: from x * y = p, x * D = e and
    /// 0..0 p + e = z follows x * D y = z. If all digits are 0, the last two
    /// premises are missing and the result is x * 0..0 y = 0..0 p.
    fn product_rule(&mut self, s: &mut Steps, low: Tm) -> Result<Thm> {
        if let Some(&th) = self.product_rules.get(&low) {
            return Ok(th);
        }
        let sharing = s.set_sharing(true);
        let th = self.derive_product_rule(s, low);
        s.set_sharing(sharing);
        self.product_rules.insert(low, th.clone()?);
        th
    }

    fn derive_product_rule(&self, s: &mut Steps, low: Tm) -> Result<Thm> {
        let v = self.v;
        let digits = self.low_digits(s, low);
        let product = |s: &mut Steps, x: Tm, y: Tm| {
            let f = s.app(self.mul, x);
            s.app(f, y)
        };
        // x * 0..0 y = 0..0 p
        let xy = product(s, v.x, v.y);
        let mut shifted = s.assume_eq(xy, v.p)?;
        let mut y = v.y;
        for _ in &digits {
            shifted = s.apply(self.laws.mul_0, &[(v.x, Some(v.x)), (v.y, Some(y)), (v.z, Some(shifted.to))], &[shifted])?;
            y = s.app(self.digits.bit0, y);
        }
        if !digits.contains(&true) {
            return shifted.thm.ok_or("no theorem".into());
        }
        let c = self.digits.write(s, &digits);
        let u = self.digit_rule(s, Op::Add, y, c)?;
        let u = s.equation(u.thm)?;
        let xc = product(s, v.x, c);
        let e = s.assume_eq(xc, v.e)?;
        let sum = self.operation(s, Op::Add, shifted.to, v.e);
        let z = s.assume_eq(sum, v.z)?;
        let pairs = [(v.w, y), (v.c, c), (v.u, u.to), (v.p, shifted.to), (v.e, v.e), (v.z, v.z)];
        let th = s.apply(self.laws.mul_split, &pairs.map(|(v, t)| (v, Some(t))), &[u, shifted, e, z])?;
        th.thm.ok_or("no theorem".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::reprove::laws::library;
    use crate::random::Random;
    use inspect::util::with_big_stack;
    use inspect::NO_HYPS;

    /// The recorded laws are also the proof in which the test works.
    fn with_numerals(f: impl FnOnce(&mut Steps, &mut Numerals) + Send) {
        with_big_stack(|| {
            let (mut p, _) = library();
            let mut s = Steps::new(&mut p);
            let laws = Laws::new(&mut s).unwrap();
            let mut n = Numerals::new(&laws, &mut s).unwrap();
            f(&mut s, &mut n);
        })
    }

    #[test]
    fn arithmetic_on_numerals_is_right() {
        with_numerals(|s, n| {
            let numeral = |s: &mut Steps, n: &Numerals, value: u128| {
                let digits: Vec<bool> = (0..128).map(|i| value >> i & 1 == 1).collect();
                let t = n.digits.write(s, &digits);
                s.app(n.digits.numeral, t)
            };
            let binary = |s: &mut Steps, op: Tm, x: Tm, y: Tm| {
                let f = s.app(op, x);
                s.app(f, y)
            };
            let mut random = Random::new(1);
            let mut any = || random.bits() as u128 >> random.below(64);
            let small = [0, 1, 2, 3, 15, 16, 17, 31, 32, 255, 256, 257, 4096, u64::MAX as u128];
            let mut pairs: Vec<(u128, u128)> = small.iter().flat_map(|&a| small.map(|b| (a, b))).collect();
            pairs.extend((0..300).map(|_| (any(), any())));
            pairs.extend((0..50).map(|_| (any() << 60 | any() >> 4, any() << 50)));
            for (a, b) in pairs {
                let (x, y) = (numeral(s, n, a), numeral(s, n, b));
                let check = |s: &mut Steps, e: Equation, from: Tm, to: Tm| {
                    assert_eq!((e.from, e.to), (from, to), "{a} and {b}");
                    if let Some(th) = e.thm {
                        assert_eq!((s.hyps_id(th), s.concl(th)), (NO_HYPS, s.eq(from, to)));
                    }
                };
                let sum = n.sum(s, x, y).unwrap();
                let (from, to) = (binary(s, n.add, x, y), numeral(s, n, a + b));
                check(s, sum, from, to);
                let (less, difference) = n.difference(s, x, y).unwrap();
                assert_eq!((less, difference), (a < b, numeral(s, n, a.abs_diff(b))), "{a} - {b}");
                if let Some(c) = a.checked_mul(b) {
                    let product = n.product(s, x, y).unwrap();
                    let (from, to) = (binary(s, n.mul, x, y), numeral(s, n, c));
                    check(s, product, from, to);
                }
            }
        });
    }
}
