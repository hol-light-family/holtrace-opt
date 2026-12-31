//! Numbers as linear forms in terms that are not analysed further.

use super::rational::Q;
use super::simplex::Row;
use crate::passes::reprove::numerals::Digits;
use crate::passes::reprove::sums::{Ring, Shape};
use inspect::util::{mix64, FastMap};
use inspect::{Proof, Tm};
use std::rc::Rc;

/// Powers with a larger exponent are not evaluated.
const MAX_EXPONENT: u64 = 120;

/// The sum of a constant and variables with coefficients.
#[derive(Clone, PartialEq, Debug)]
pub struct Form {
    pub row: Row,
    pub constant: Q,
}

impl Form {
    fn number(q: Q) -> Form {
        Form { row: vec![], constant: q }
    }

    fn times(&self, q: Q) -> Form {
        if q.is_zero() {
            return Form::number(q);
        }
        Form { row: self.row.iter().map(|&(v, c)| (v, c * q)).collect(), constant: self.constant * q }
    }

    /// `self + q * b`.
    pub fn plus(&self, q: Q, b: &Form) -> Form {
        let mut row = self.row.clone();
        row.extend(b.row.iter().map(|&(v, c)| (v, c * q)));
        row.sort_unstable_by_key(|x| x.0);
        row.dedup_by(|b, a| {
            let same = a.0 == b.0;
            if same {
                a.1 = a.1 + b.1;
            }
            same
        });
        row.retain(|x| !x.1.is_zero());
        Form { row, constant: self.constant + b.constant * q }
    }

    /// The number, if there are no variables.
    fn as_number(&self) -> Option<Q> {
        self.row.is_empty().then_some(self.constant)
    }
}

/// A term that stands for an unknown number, or a product of such terms.
#[derive(Clone, Copy, Debug)]
pub struct Variable {
    pub ring: usize,
    pub term: Tm,
    /// does not depend on the order of the factors
    kind: u64,
}

/// The linear forms of terms.
#[derive(Default)]
pub struct Forms {
    pub variables: Vec<Variable>,
    numbers: FastMap<(usize, u64), u32>,
    memo: FastMap<(usize, Tm), Option<Rc<Form>>>,
}

impl Forms {
    /// None if there is a product of two sums, or a number that is too large.
    pub fn form(&mut self, k: &mut Proof, d: &Digits, rings: &[Ring], ring: usize, t: Tm) -> Option<Rc<Form>> {
        if let Some(f) = self.memo.get(&(ring, t)) {
            return f.clone();
        }
        let f = self.new_form(k, d, rings, ring, t).filter(|f| !f.constant.is_lost() && f.row.iter().all(|x| !x.1.is_lost()));
        let f = f.map(Rc::new);
        self.memo.insert((ring, t), f.clone());
        f
    }

    fn new_form(&mut self, k: &mut Proof, d: &Digits, rings: &[Ring], ring: usize, t: Tm) -> Option<Form> {
        let g = &rings[ring];
        match g.shape(k, d, t) {
            Shape::Add(a, b) => {
                let (a, b) = (self.form(k, d, rings, ring, a)?, self.form(k, d, rings, ring, b)?);
                Some(a.plus(Q::ONE, &b))
            }
            Shape::Sub(a, b) => {
                let (a, b) = (self.form(k, d, rings, ring, a)?, self.form(k, d, rings, ring, b)?);
                Some(a.plus(-Q::ONE, &b))
            }
            Shape::Neg(a) => Some(self.form(k, d, rings, ring, a)?.times(-Q::ONE)),
            Shape::Mul(a, b) => {
                let (a, b) = (self.form(k, d, rings, ring, a)?, self.form(k, d, rings, ring, b)?);
                match (a.as_number(), b.as_number()) {
                    (Some(q), _) => Some(b.times(q)),
                    (_, Some(q)) => Some(a.times(q)),
                    _ => {
                        let ((v, p), (w, q)) = (monomial(&a)?, monomial(&b)?);
                        let (v, w) = (self.variables[v as usize], self.variables[w as usize]);
                        let t = g.times(k, v.term, w.term);
                        Some(self.variable(ring, t, v.kind.wrapping_add(w.kind)).times(p * q))
                    }
                }
            }
            Shape::Pow(a, e) => {
                let (a, e) = (self.form(k, d, rings, ring, a)?, d.small_value(k, e).filter(|&e| e <= MAX_EXPONENT)?);
                let power = |q: Q| (0..e).fold(Q::ONE, |p, _| p * q);
                if let Some(q) = a.as_number() {
                    return Some(Form::number(power(q)));
                }
                let (v, q) = monomial(&a)?;
                let v = self.variables[v as usize];
                (e > 0).then(|| self.variable(ring, t, v.kind.wrapping_mul(e)).times(power(q)))
            }
            Shape::Literal(n) => {
                let digits = d.read(k, d.of_numeral(k, n)?)?;
                let value = digits.iter().rev().try_fold(0i128, |n, &d| n.checked_mul(2)?.checked_add(d as i128));
                Some(Form::number(Q::integer(value?)))
            }
            Shape::Quotient(a, b) => {
                let (a, b) = (self.form(k, d, rings, ring, a)?, self.form(k, d, rings, ring, b)?);
                Some(Form::number(a.as_number()? / b.as_number()?))
            }
            Shape::Atom => {
                let kind = mix64(k.alpha(t) as u64);
                Some(self.variable(ring, t, kind))
            }
        }
    }

    /// `1 * x` for the variable x with this kind.
    fn variable(&mut self, ring: usize, term: Tm, kind: u64) -> Form {
        let n = *self.numbers.entry((ring, kind)).or_insert_with(|| {
            self.variables.push(Variable { ring, term, kind });
            self.variables.len() as u32 - 1
        });
        Form { row: vec![(n, Q::ONE)], constant: Q::ZERO }
    }
}

/// A single variable with its coefficient.
fn monomial(f: &Form) -> Option<(u32, Q)> {
    match f.row[..] {
        [x] if f.constant.is_zero() => Some(x),
        _ => None,
    }
}
