//! Fractions with 128 bits, for exact linear algebra.

use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// A fraction in lowest terms with a positive denominator. After an overflow
/// it is [`Q::LOST`], and so is everything computed from that.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Q {
    n: i128,
    d: i128,
}

fn gcd(a: u128, b: u128) -> u128 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        // the short division is much faster
        if let (Ok(mut a), Ok(mut b)) = (u64::try_from(a), u64::try_from(b)) {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            return a as u128;
        }
        (a, b) = (b, a % b);
    }
    a
}

impl Q {
    pub const ZERO: Q = Q { n: 0, d: 1 };
    pub const ONE: Q = Q { n: 1, d: 1 };
    pub const LOST: Q = Q { n: 0, d: 0 };

    fn new(n: Option<i128>, d: Option<i128>) -> Q {
        let (Some(n), Some(d)) = (n, d) else { return Q::LOST };
        if n == i128::MIN || d == i128::MIN || d == 0 {
            return Q::LOST;
        }
        if d == 1 {
            return Q { n, d };
        }
        let g = gcd(n.unsigned_abs(), d.unsigned_abs()) as i128;
        let g = if d < 0 { -g } else { g };
        Q { n: n / g, d: d / g }
    }

    pub fn integer(n: i128) -> Q {
        Q::new(Some(n), Some(1))
    }

    pub fn is_lost(self) -> bool {
        self.d == 0
    }

    pub fn is_zero(self) -> bool {
        self.n == 0 && self.d != 0
    }

    pub fn is_positive(self) -> bool {
        self.n > 0
    }

    pub fn is_negative(self) -> bool {
        self.n < 0
    }

    pub fn abs(self) -> Q {
        Q { n: self.n.abs(), d: self.d }
    }

    pub fn denominator(self) -> i128 {
        self.d
    }

    /// The number, if it is an integer.
    pub fn as_integer(self) -> Option<i128> {
        (self.d == 1).then_some(self.n)
    }
}

impl From<i128> for Q {
    fn from(n: i128) -> Q {
        Q::integer(n)
    }
}

impl Add for Q {
    type Output = Q;
    fn add(self, b: Q) -> Q {
        if self.n == 0 && self.d == 1 {
            return b;
        }
        if self.d == 1 && b.d == 1 {
            return Q::new(self.n.checked_add(b.n), Some(1));
        }
        let n = self.n.checked_mul(b.d).and_then(|x| b.n.checked_mul(self.d).and_then(|y| x.checked_add(y)));
        Q::new(n, self.d.checked_mul(b.d))
    }
}

impl Neg for Q {
    type Output = Q;
    fn neg(self) -> Q {
        Q { n: -self.n, d: self.d }
    }
}

impl Sub for Q {
    type Output = Q;
    fn sub(self, b: Q) -> Q {
        self + -b
    }
}

impl Mul for Q {
    type Output = Q;
    fn mul(self, b: Q) -> Q {
        if self.is_lost() || b.is_lost() {
            return Q::LOST;
        }
        if self.d == 1 && b.d == 1 {
            return Q::new(self.n.checked_mul(b.n), Some(1));
        }
        // cancel first, so that the products stay small
        let (g, h) = (gcd(self.n.unsigned_abs(), b.d as u128).max(1) as i128, gcd(b.n.unsigned_abs(), self.d as u128).max(1) as i128);
        Q::new((self.n / g).checked_mul(b.n / h), (self.d / h).checked_mul(b.d / g))
    }
}

impl Div for Q {
    type Output = Q;
    fn div(self, b: Q) -> Q {
        if b.n == 0 {
            return Q::LOST;
        }
        self * if b.n < 0 { Q { n: -b.d, d: -b.n } } else { Q { n: b.d, d: b.n } }
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, b: &Q) -> Option<Ordering> {
        if self.d == b.d && self.d != 0 {
            return Some(self.n.cmp(&b.n));
        }
        let d = *self - *b;
        (!d.is_lost()).then(|| d.n.cmp(&0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractions_are_exact_or_lost() {
        let mut r = crate::random::Random::new(7);
        for _ in 0..10_000 {
            let mut small = || Q::integer(r.below(41) as i128 - 20) / Q::integer(r.below(20) as i128 + 1);
            let (a, b, c) = (small(), small(), small());
            assert_eq!((a + b) * c, a * c + b * c);
            assert_eq!(a - b, -(b - a));
            assert!(b.is_zero() || a / b * b == a);
            assert_eq!(a < b, (b - a).is_positive());
        }
        let big = Q::integer(i128::MAX);
        assert!((big + big).is_lost() && (big * big).is_lost() && (big * big - big).is_lost());
        assert_eq!(big / big, Q::ONE);
    }
}
