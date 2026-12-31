//! Integer terms seen as linear forms modulo a number.

use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::numerals::Digits;
use crate::passes::reprove::steps::Steps;
use inspect::util::FastMap;
use inspect::{Proof, Result, Term, Terms, Thm, Tm, Ty};
use std::rc::Rc;

/// The operators, read from the statements of the laws.
#[derive(Clone, Copy)]
pub struct Language {
    pub int: Ty,
    pub add: Tm,
    pub mul: Tm,
    pub neg: Tm,
    pub sub: Tm,
    pub rem: Tm,
    pub pow: Tm,
    /// `EXP` and `MOD` of the natural numbers
    pub exp: Tm,
    pub modulo_num: Tm,
    /// `&` of the natural numbers
    pub of_num: Tm,
    /// `(x == y) (mod n)` is `congruent x y (modulo n)`
    pub congruent: Tm,
    pub modulo: Tm,
    pub digits: Digits,
}

/// A summand of a linear form: its atom, or `UNIT` for a constant.
pub const UNIT: Tm = Tm::MAX;

/// Atoms with coefficients between 0 and the modulus, sorted by atom.
pub type Linear = Rc<Vec<(Tm, u64)>>;

pub fn app(k: &Terms, t: Tm) -> Option<(Tm, Tm)> {
    match k.term(t) {
        Term::App { fun, arg } => Some((fun, arg)),
        _ => None,
    }
}

/// Splits `op x y`.
pub fn binary(k: &Terms, op: Tm, t: Tm) -> Option<(Tm, Tm)> {
    let (f, y) = app(k, t)?;
    let (g, x) = app(k, f)?;
    (g == op).then_some((x, y))
}

pub fn unary(k: &Terms, op: Tm, t: Tm) -> Option<Tm> {
    app(k, t).filter(|x| x.0 == op).map(|x| x.1)
}

impl Language {
    pub fn new(laws: &Laws, s: &mut Steps, digits: Digits) -> Result<Language> {
        const FORM: &str = "a law about congruences has another form";
        let concl = |s: &mut Steps, name: &str| laws.statement(s, name);
        let t = concl(s, "C_REFL")?;
        let (e, m) = app(s, t).ok_or(FORM)?; // (x == x) (mod n)
        let (e, x) = app(s, e).ok_or(FORM)?;
        let congruent = app(s, e).ok_or(FORM)?.0;
        let modulo = app(s, m).ok_or(FORM)?.0;
        let op = |s: &Steps, t: Tm| app(s, t).and_then(|x| app(s, x.0)).map(|x| x.0).ok_or(FORM);
        let left = |s: &Steps, t: Tm| s.dest_eq(t).map(|x| x.0).ok_or(FORM);
        let t = concl(s, "A_COMM")?; // x + y = y + x
        let add = op(s, left(s, t)?)?;
        let t = concl(s, "E_COMM")?; // x * y = y * x
        let mul = op(s, left(s, t)?)?;
        let t = concl(s, "E_SUB")?; // x - y = x + --y
        let sub = op(s, left(s, t)?)?;
        let t = concl(s, "E_NEG")?; // --x = --(&1) * x
        let neg = app(s, left(s, t)?).ok_or(FORM)?.0;
        let t = concl(s, "C_REM")?;
        let (e, _) = app(s, t).ok_or(FORM)?; // (x == x rem n) (mod n)
        let rem = op(s, app(s, e).ok_or(FORM)?.1)?;
        let t = concl(s, "L_RED")?;
        let (e, _) = app(s, t).ok_or(FORM)?; // (&(NUMERAL p) == ..) (mod ..)
        let of_num = app(s, app(s, e).ok_or(FORM)?.1).ok_or(FORM)?.0;
        let t = concl(s, "P_ONE")?; // (x pow 1 == x) (mod n)
        let (e, _) = app(s, t).ok_or(FORM)?;
        let t = app(s, e).and_then(|x| app(s, x.0)).ok_or(FORM)?.1;
        let pow = op(s, t)?;
        let t = concl(s, "P_NUM")?; // (&((NUMERAL b EXP NUMERAL e) MOD NUMERAL n) == c) (mod ..)
        let (e, _) = app(s, t).ok_or(FORM)?;
        let t = app(s, e).and_then(|x| app(s, x.0)).ok_or(FORM)?.1;
        let t = app(s, t).ok_or(FORM)?.1;
        let modulo_num = op(s, t)?;
        let exp = op(s, app(s, t).and_then(|x| app(s, x.0)).ok_or(FORM)?.1)?;
        Ok(Language { pow, exp, modulo_num, int: s.type_of(x), add, mul, neg, sub, rem, of_num, congruent, modulo, digits })
    }

    pub fn binary(&self, k: &mut Proof, op: Tm, x: Tm, y: Tm) -> Tm {
        let f = k.app(op, x);
        k.app(f, y)
    }

    /// `(x == y) (mod n)`.
    pub fn congruence(&self, k: &mut Proof, x: Tm, y: Tm, n: Tm) -> Tm {
        let (e, m) = (self.binary(k, self.congruent, x, y), k.app(self.modulo, n));
        k.app(e, m)
    }

    /// Splits `(x == y) (mod n)` into x, y, n.
    pub fn dest_congruence(&self, k: &Terms, t: Tm) -> Option<(Tm, Tm, Tm)> {
        let (e, m) = app(k, t)?;
        let n = unary(k, self.modulo, m)?;
        let (x, y) = binary(k, self.congruent, e)?;
        Some((x, y, n))
    }

    /// The value of `&n` for a numeral n below 2^62.
    pub fn literal(&self, k: &Terms, t: Tm) -> Option<u64> {
        self.digits.small_value(k, unary(k, self.of_num, t)?)
    }

    /// The digits of a number, without `NUMERAL`.
    pub fn number(&self, k: &mut Proof, mut n: u64) -> Tm {
        let mut digits = vec![];
        while n > 0 {
            digits.push(n & 1 == 1);
            n >>= 1;
        }
        self.digits.write(k, &digits)
    }

    /// `&n`
    pub fn make_literal(&self, k: &mut Proof, n: u64) -> Tm {
        let t = self.number(k, n);
        let t = k.app(self.digits.numeral, t);
        k.app(self.of_num, t)
    }
}

/// Reads terms as linear forms modulo one number.
pub struct Reader {
    pub l: Language,
    pub n: u64,
    /// the literal `&n`
    pub modulus: Tm,
    /// powers of this number are read as residues
    pub base: Option<u64>,
    scalars: FastMap<Tm, Option<u64>>,
    forms: FastMap<Tm, Linear>,
}

impl Reader {
    pub fn new(l: Language, n: u64, modulus: Tm) -> Self {
        Reader { l, n, modulus, base: None, scalars: FastMap::default(), forms: FastMap::default() }
    }

    pub fn times(&self, a: u64, b: u64) -> u64 {
        (a as u128 * b as u128 % self.n as u128) as u64
    }

    /// The value modulo n of a term made of literals. `named` gives closed
    /// terms for which the proof states a literal.
    pub fn scalar(&mut self, k: &Terms, named: &FastMap<Tm, (Tm, Thm)>, t: Tm) -> Option<u64> {
        if let Some(&v) = self.scalars.get(&t) {
            return v;
        }
        let l = self.l;
        let v = if k.has_vars(t) {
            None
        } else if let Some(v) = l.literal(k, t) {
            Some(v % self.n)
        } else if let Some(x) = unary(k, l.neg, t) {
            self.scalar(k, named, x).map(|v| (self.n - v) % self.n)
        } else if let Some((x, y)) = binary(k, l.mul, t) {
            self.scalar(k, named, x).and_then(|a| Some((a, self.scalar(k, named, y)?))).map(|(a, b)| self.times(a, b))
        } else if let Some((_, e, _)) = self.power(k, t).filter(|x| Some(x.0) == self.base) {
            Some(self.pow(self.base.unwrap_or(0), e))
        } else if let Some(v) = self.remainder(k, t).and_then(|x| self.scalar(k, named, x)) {
            Some(v)
        } else {
            named.get(&t).and_then(|x| l.literal(k, x.0)).map(|v| v % self.n)
        };
        self.scalars.insert(t, v);
        v
    }

    pub fn linear(&mut self, k: &Terms, named: &FastMap<Tm, (Tm, Thm)>, t: Tm) -> Linear {
        if let Some(f) = self.forms.get(&t) {
            return f.clone();
        }
        let l = self.l;
        let f = if let Some(v) = self.scalar(k, named, t) {
            Rc::new(if v == 0 { vec![] } else { vec![(UNIT, v)] })
        } else if let Some((x, y)) = binary(k, l.add, t) {
            let (a, b) = (self.linear(k, named, x), self.linear(k, named, y));
            self.combine(&a, 1, &b)
        } else if let Some((x, y)) = binary(k, l.sub, t) {
            let (a, b) = (self.linear(k, named, x), self.linear(k, named, y));
            self.combine(&a, self.n - 1, &b)
        } else if let Some(x) = unary(k, l.neg, t) {
            let a = self.linear(k, named, x);
            self.combine(&Rc::default(), self.n - 1, &a)
        } else if let Some((s, x)) = self.product(k, named, t) {
            let a = self.linear(k, named, x);
            self.combine(&Rc::default(), s, &a)
        } else if let Some(x) = self.remainder(k, t) {
            self.linear(k, named, x)
        } else {
            Rc::new(vec![(t, 1)])
        };
        self.forms.insert(t, f.clone());
        f
    }

    /// A product with one literal factor: its value and the other factor.
    pub fn product(&mut self, k: &Terms, named: &FastMap<Tm, (Tm, Thm)>, t: Tm) -> Option<(u64, Tm)> {
        let (x, y) = binary(k, self.l.mul, t)?;
        match (self.scalar(k, named, x), self.scalar(k, named, y)) {
            (Some(s), None) => Some((s, y)),
            (None, Some(s)) => Some((s, x)),
            _ => None,
        }
    }

    pub fn pow(&self, mut b: u64, mut e: u64) -> u64 {
        let mut x = 1 % self.n;
        while e > 0 {
            if e & 1 == 1 {
                x = self.times(x, b);
            }
            b = self.times(b, b);
            e >>= 1;
        }
        x
    }

    /// Base and exponent of `&b pow e`, or of `&((b EXP e) MOD n)` (true).
    pub fn power(&self, k: &Terms, t: Tm) -> Option<(u64, u64, bool)> {
        let l = &self.l;
        let small = |t| l.digits.small_value(k, t);
        if let Some((b, e)) = binary(k, l.pow, t) {
            return Some((l.literal(k, b)?, small(e)?, false)).filter(|x| x.0 < self.n);
        }
        let (x, n) = binary(k, l.modulo_num, unary(k, l.of_num, t)?)?;
        let (b, e) = binary(k, l.exp, x)?;
        (small(n)? == self.n).then_some((small(b)?, small(e)?, true)).filter(|x| x.0 < self.n)
    }

    /// Adds the values of the literal factors of a term, as often as they
    /// occur.
    pub fn factors(&mut self, k: &Terms, named: &FastMap<Tm, (Tm, Thm)>, t: Tm, out: &mut Vec<u64>, bases: &mut FastMap<u64, u32>) {
        let l = self.l;
        let mut todo = vec![t];
        while let Some(t) = todo.pop() {
            if let Some((x, y)) = binary(k, l.mul, t) {
                self.power_bases(k, x, bases);
                self.power_bases(k, y, bases);
            }
            if let Some((c, x)) = self.product(k, named, t) {
                out.push(c);
                todo.push(x);
            } else if let Some((x, y)) = [l.add, l.sub].iter().find_map(|&op| binary(k, op, t)) {
                todo.extend([x, y]);
            } else if let Some(x) = unary(k, l.neg, t).or_else(|| self.remainder(k, t)) {
                todo.push(x);
            }
        }
    }

    /// Counts the bases of the powers in a closed product.
    fn power_bases(&self, k: &Terms, t: Tm, bases: &mut FastMap<u64, u32>) {
        if k.has_vars(t) {
            return;
        }
        if let Some((b, ..)) = self.power(k, t) {
            *bases.entry(b).or_default() += 1;
        } else if let Some((x, y)) = binary(k, self.l.mul, t) {
            self.power_bases(k, x, bases);
            self.power_bases(k, y, bases);
        } else if let Some(x) = self.remainder(k, t).or_else(|| unary(k, self.l.neg, t)) {
            self.power_bases(k, x, bases);
        }
    }

    /// x of `x rem n`.
    pub fn remainder(&self, k: &Terms, t: Tm) -> Option<Tm> {
        binary(k, self.l.rem, t).filter(|x| x.1 == self.modulus).map(|x| x.0)
    }

    /// a + s * b
    fn combine(&self, a: &Linear, s: u64, b: &Linear) -> Linear {
        if a.is_empty() && s == 1 {
            return b.clone();
        }
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() || j < b.len() {
            let (x, y) = (a.get(i), b.get(j));
            let atom = x.map_or(UNIT, |x| x.0).min(y.map_or(UNIT, |y| y.0));
            let mut c = 0;
            if let Some(x) = x.filter(|x| x.0 == atom) {
                c = x.1;
                i += 1;
            }
            if let Some(y) = y.filter(|y| y.0 == atom) {
                c = ((c as u128 + self.times(s, y.1) as u128) % self.n as u128) as u64;
                j += 1;
            }
            if c != 0 {
                out.push((atom, c));
            }
        }
        Rc::new(out)
    }
}
