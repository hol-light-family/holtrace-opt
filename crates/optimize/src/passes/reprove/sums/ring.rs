//! Number types, and their terms seen as polynomials.

use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::numerals::Digits;
use crate::passes::reprove::steps::Steps;
use inspect::util::{mix64, FastMap};
use inspect::{Proof, Result, Term, Terms, Thm, Tm, Ty};

/// The laws of a number type, see `laws.ml`. What only some types have is
/// optional.
#[derive(Clone, Debug)]
pub struct RingLaws {
    pub add_comm: Thm,
    pub add_assoc: Thm,
    pub mul_comm: Thm,
    pub mul_assoc: Thm,
    pub distrib: Thm,
    pub zero_add: Thm,
    pub add_zero: Thm,
    pub mul_zero: Thm,
    pub one_mul: Thm,
    pub mul_one: Thm,
    pub pow_zero: Option<Thm>,
    pub pow_one: Option<Thm>,
    pub pow_add: Option<Thm>,
    pub sub: Option<Thm>,
    pub neg: Option<Thm>,
    pub signs: Option<SignLaws>,
}

/// Sums and products of `&n` and `-- &n`. The letters stand for the signs.
#[derive(Clone, Debug)]
pub struct SignLaws {
    pub mul_pp: Thm,
    pub mul_pn: Thm,
    pub mul_np: Thm,
    pub mul_nn: Thm,
    pub add_pp: Thm,
    pub add_nn: Thm,
    pub add_pn: Thm,
    pub add_np: Thm,
    pub sub_pn: Thm,
    pub sub_np: Thm,
}

/// Variables of a number type, and `m`, `n`, `p` of the natural numbers. The
/// laws are stated with `x`, `y`, `z`, `m`, `n`, `p`.
#[derive(Clone, Copy, Debug)]
pub struct Vars {
    pub m: Tm,
    pub n: Tm,
    pub p: Tm,
    pub x: Tm,
    pub y: Tm,
    pub z: Tm,
    pub a: Tm,
    pub b: Tm,
    pub c: Tm,
    pub j: Tm,
    pub k: Tm,
    pub l: Tm,
    pub r: Tm,
    pub s: Tm,
    pub t: Tm,
    pub v: Tm,
}

impl Vars {
    fn new(k: &mut Proof, num: Ty, ty: Ty) -> Self {
        let mut var = |s, ty| {
            let name = k.name(s);
            k.var(name, ty)
        };
        let (m, n, p) = (var("m", num), var("n", num), var("p", num));
        let mut var = |s| var(s, ty);
        Vars {
            m,
            n,
            p,
            x: var("x"),
            y: var("y"),
            z: var("z"),
            a: var("a"),
            b: var("b"),
            c: var("c"),
            j: var("j"),
            k: var("k"),
            l: var("l"),
            r: var("r"),
            s: var("s"),
            t: var("t"),
            v: var("v"),
        }
    }
}

/// A number type: a commutative ring, or the natural numbers. The operators
/// are read from the statements of the laws, so no constant is known by name.
#[derive(Clone, Debug)]
pub struct Ring {
    pub ty: Ty,
    pub add: Tm,
    pub mul: Tm,
    pub zero: Tm,
    pub one: Tm,
    pub sub: Option<Tm>,
    pub neg: Option<Tm>,
    pub pow: Option<Tm>,
    pub div: Option<Tm>,
    /// the embedding of the natural numbers; None for these themselves
    pub of_num: Option<Tm>,
    pub laws: RingLaws,
    pub vars: Vars,
}

/// The outermost operation of a term.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Add(Tm, Tm),
    Mul(Tm, Tm),
    Sub(Tm, Tm),
    Neg(Tm),
    /// base and exponent, a numeral
    Pow(Tm, Tm),
    /// `n` or `&n` for a numeral
    Literal(Tm),
    /// two literals, which may be negative
    Quotient(Tm, Tm),
    Atom,
}

impl Ring {
    /// The number type whose laws have names that start with `prefix`; `num`
    /// is the type of the natural numbers. Fails if the laws do not hold in
    /// the proof.
    pub fn new(laws: &Laws, s: &mut Steps, num: Ty, prefix: &str) -> Result<Ring> {
        let mut law = |name: &str| laws.get(s, &format!("{prefix}_{name}"));
        let mut signs = || -> Result<SignLaws> {
            Ok(SignLaws {
                mul_pp: law("mul_pp")?,
                mul_pn: law("mul_pn")?,
                mul_np: law("mul_np")?,
                mul_nn: law("mul_nn")?,
                add_pp: law("add_pp")?,
                add_nn: law("add_nn")?,
                add_pn: law("add_pn")?,
                add_np: law("add_np")?,
                sub_pn: law("sub_pn")?,
                sub_np: law("sub_np")?,
            })
        };
        let signs = signs().ok();
        let div = law("div").ok();
        let laws = RingLaws {
            add_comm: law("add_comm")?,
            add_assoc: law("add_assoc")?,
            mul_comm: law("mul_comm")?,
            mul_assoc: law("mul_assoc")?,
            distrib: law("distrib")?,
            zero_add: law("zero_add")?,
            add_zero: law("add_zero")?,
            mul_zero: law("mul_zero")?,
            one_mul: law("one_mul")?,
            mul_one: law("mul_one")?,
            pow_zero: law("pow_zero").ok(),
            pow_one: law("pow_one").ok(),
            pow_add: law("pow_add").ok(),
            sub: law("sub").ok(),
            neg: law("neg").ok(),
            signs,
        };
        let left = |i: Thm| s.dest_eq(s.concl(i)).map(|e| e.0);
        let right = |i: Thm| s.dest_eq(s.concl(i)).map(|e| e.1);
        let function = |t: Tm| match s.term(t) {
            Term::App { fun, .. } => Some(fun),
            _ => None,
        };
        let operator = |t: Tm| function(function(t)?);
        let first = |t: Tm| match s.term(function(t)?) {
            Term::App { arg, .. } => Some(arg),
            _ => None,
        };
        let sum = left(laws.add_comm).ok_or("add_comm is not an equation")?;
        let ty = s.type_of(sum);
        Ok(Ring {
            ty,
            add: operator(sum).ok_or("add_comm has no operator")?,
            mul: left(laws.mul_comm).and_then(operator).ok_or("mul_comm has no operator")?,
            zero: right(laws.mul_zero).ok_or("mul_zero is not an equation")?,
            one: left(laws.one_mul).and_then(first).ok_or("one_mul has no first factor")?,
            sub: laws.sub.and_then(left).and_then(operator),
            neg: laws.neg.and_then(left).and_then(function),
            pow: laws.pow_add.and_then(right).and_then(operator),
            div: div.and_then(left).and_then(operator),
            of_num: laws.signs.as_ref().and_then(|l| right(l.mul_pp)).and_then(function),
            vars: Vars::new(s, num, ty),
            laws,
        })
    }

    pub fn shape(&self, k: &Terms, d: &Digits, t: Tm) -> Shape {
        let Term::App { fun, arg } = k.term(t) else { return Shape::Atom };
        if let Term::App { fun: op, arg: left } = k.term(fun) {
            if op == self.add {
                return Shape::Add(left, arg);
            }
            if op == self.mul {
                return Shape::Mul(left, arg);
            }
            if Some(op) == self.sub {
                return Shape::Sub(left, arg);
            }
            if Some(op) == self.pow && d.of_numeral(k, arg).is_some() {
                return Shape::Pow(left, arg);
            }
            if Some(op) == self.div && self.literal(k, d, left).is_some() && self.literal(k, d, arg).is_some() {
                return Shape::Quotient(left, arg);
            }
            return Shape::Atom;
        }
        match self.literal(k, d, t) {
            Some((false, n)) => Shape::Literal(n),
            _ if Some(fun) == self.neg => Shape::Neg(arg),
            _ => Shape::Atom,
        }
    }

    /// The numeral `n` in a literal `n`, `&n` or `-- &n`, and whether it is
    /// negated.
    pub fn literal(&self, k: &Terms, d: &Digits, t: Tm) -> Option<(bool, Tm)> {
        let Term::App { fun, arg } = k.term(t) else { return None };
        let (negative, t, fun, arg) = match k.term(arg) {
            Term::App { fun: f, arg: x } if Some(fun) == self.neg => (true, arg, f, x),
            _ => (false, t, fun, arg),
        };
        let numeral = match self.of_num {
            None => t,
            Some(f) if f == fun => arg,
            Some(_) => return None,
        };
        d.of_numeral(k, numeral).map(|_| (negative, numeral))
    }

    /// n for a term `&n`.
    pub fn embedded(&self, k: &Terms, t: Tm) -> Option<Tm> {
        match k.term(t) {
            Term::App { fun, arg } if Some(fun) == self.of_num => Some(arg),
            _ => None,
        }
    }

    pub fn plus(&self, k: &mut Proof, a: Tm, b: Tm) -> Tm {
        let f = k.app(self.add, a);
        k.app(f, b)
    }

    pub fn times(&self, k: &mut Proof, a: Tm, b: Tm) -> Tm {
        let f = k.app(self.mul, a);
        k.app(f, b)
    }
}

/// Arithmetic modulo the prime 2^61 - 1.
pub mod field {
    pub const P: u64 = (1 << 61) - 1;

    pub fn add(a: u64, b: u64) -> u64 {
        (a + b) % P
    }
    pub fn sub(a: u64, b: u64) -> u64 {
        (a + P - b) % P
    }
    pub fn mul(a: u64, b: u64) -> u64 {
        (a as u128 * b as u128 % P as u128) as u64
    }
    pub fn pow(mut a: u64, mut e: u64) -> u64 {
        let mut r = 1;
        while e > 0 {
            if e & 1 == 1 {
                r = mul(r, a);
            }
            a = mul(a, a);
            e >>= 1;
        }
        r
    }
    pub fn inverse(a: u64) -> u64 {
        pow(a, P - 2)
    }
}

/// A product without sums in it, or with a factor 0.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Monomial {
    /// the product of the literals, in [`field`]
    pub coeff: u64,
    /// a hash of the other factors that does not depend on their order; 0 if
    /// there are none
    pub kind: u64,
}

impl Monomial {
    pub const ONE: Monomial = Monomial { coeff: 1, kind: 0 };

    pub fn times(self, m: Monomial) -> Monomial {
        Monomial { coeff: field::mul(self.coeff, m.coeff), kind: self.kind.wrapping_add(m.kind) }
    }
    pub fn is_zero(self) -> bool {
        self.coeff == 0
    }
    pub fn is_constant(self) -> bool {
        self.kind == 0
    }
}

/// Values of terms at one random point, and the terms that are monomials.
///
/// An atom has a hash of its nameless form as its value, and any other term
/// the value of the polynomial in its atoms, in [`field`]. If two terms have
/// different values they are different polynomials. If the values agree they
/// are the same one, except with negligible probability; then an attempt to
/// prove it fails, and nothing worse happens. The same holds for the kinds
/// of monomials.
pub struct Polynomials {
    pub digits: Digits,
    values: FastMap<Tm, u64>,
    monomials: FastMap<Tm, Option<Monomial>>,
}

impl Polynomials {
    pub fn new(digits: Digits) -> Self {
        Polynomials { digits, values: FastMap::default(), monomials: FastMap::default() }
    }

    fn atom(k: &mut Proof, t: Tm) -> u64 {
        mix64(k.alpha(t) as u64 + 0x1234_5678)
    }

    pub fn value(&mut self, k: &mut Proof, g: &Ring, t: Tm) -> u64 {
        if let Some(&v) = self.values.get(&t) {
            return v;
        }
        let v = match g.shape(k, &self.digits, t) {
            Shape::Add(a, b) => field::add(self.value(k, g, a), self.value(k, g, b)),
            Shape::Mul(a, b) => field::mul(self.value(k, g, a), self.value(k, g, b)),
            Shape::Sub(a, b) => field::sub(self.value(k, g, a), self.value(k, g, b)),
            Shape::Neg(a) => field::sub(0, self.value(k, g, a)),
            Shape::Quotient(a, b) => field::mul(self.value(k, g, a), field::inverse(self.value(k, g, b))),
            Shape::Pow(a, e) => match self.digits.small_value(k, e) {
                Some(e) => field::pow(self.value(k, g, a), e),
                None => Self::atom(k, t) % field::P,
            },
            Shape::Literal(n) => {
                let digits = self.digits.of_numeral(k, n).and_then(|n| self.digits.read(k, n)).unwrap_or_default();
                digits.iter().rev().fold(0, |n, &d| field::add(field::add(n, n), d as u64))
            }
            Shape::Atom => Self::atom(k, t) % field::P,
        };
        self.values.insert(t, v);
        v
    }

    /// `t` as a monomial; None if there is a sum or a difference in it.
    pub fn monomial(&mut self, k: &mut Proof, g: &Ring, t: Tm) -> Option<Monomial> {
        if let Some(&m) = self.monomials.get(&t) {
            return m;
        }
        let m = match g.shape(k, &self.digits, t) {
            Shape::Add(..) | Shape::Sub(..) => None,
            Shape::Mul(a, b) => match (self.monomial(k, g, a), self.monomial(k, g, b)) {
                (Some(z), _) | (_, Some(z)) if z.is_zero() => Some(z),
                (Some(a), Some(b)) => Some(a.times(b)),
                _ => None,
            },
            Shape::Neg(a) => self.monomial(k, g, a).map(|a| Monomial { coeff: field::sub(0, a.coeff), ..a }),
            Shape::Pow(a, e) => match self.digits.small_value(k, e) {
                Some(e) => self.monomial(k, g, a).map(|a| Monomial { coeff: field::pow(a.coeff, e), kind: a.kind.wrapping_mul(e) }),
                None => Some(Monomial { coeff: 1, kind: Self::atom(k, t) }),
            },
            Shape::Literal(_) | Shape::Quotient(..) => Some(Monomial { coeff: self.value(k, g, t), kind: 0 }),
            Shape::Atom => Some(Monomial { coeff: 1, kind: Self::atom(k, t) }),
        };
        self.monomials.insert(t, m);
        m
    }
}
