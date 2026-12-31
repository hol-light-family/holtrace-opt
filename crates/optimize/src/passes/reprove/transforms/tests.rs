//! Tests on random transforms. The recorded laws are also the proof in which
//! the tests work.

use super::super::laws::library;
use super::*;
use crate::random::Random;
use inspect::util::with_big_stack;
use inspect::NO_HYPS;

/// Prime moduli and an element with a small order for each.
const FIELDS: &[(u64, u64)] = &[(3329, 17), (7681, 62), (257, 3), (8380417, 1753)];

struct Terms<'a, 'b> {
    s: &'a mut Steps<'b>,
    l: Language,
    c: Constants,
    r: Reader,
    random: Random,
    /// the summands without their weights
    atoms: Vec<Tm>,
}

impl Terms<'_, '_> {
    fn below(&mut self, n: u64) -> u64 {
        self.random.below(n as u32) as u64
    }

    fn binary(&mut self, op: Tm, x: Tm, y: Tm) -> Tm {
        self.l.binary(self.s, op, x, y)
    }

    fn numeral(&mut self, n: u64) -> Tm {
        self.l.digits.numeral(self.s, n)
    }

    fn literal(&mut self, n: u64) -> Tm {
        self.l.make_literal(self.s, n)
    }

    fn var(&mut self, name: &str, ty: inspect::Ty) -> Tm {
        let name = self.s.name(name);
        self.s.var(name, ty)
    }

    /// A number other than 0 as a term made of literals.
    fn scalar(&mut self, c: u64) -> Tm {
        let n = self.r.n;
        match self.below(4) {
            0 => {
                let x = self.literal(n - c);
                self.s.app(self.l.neg, x)
            }
            1 => {
                let a = 1 + self.below(n - 1);
                let b = self.divide(c, a);
                let (x, y) = (self.scalar(a), self.literal(b));
                self.binary(self.l.mul, x, y)
            }
            2 => self.literal(c + n),
            _ => self.literal(c),
        }
    }

    fn divide(&self, a: u64, b: u64) -> u64 {
        self.r.times(a, self.r.pow(b, self.r.n - 2))
    }

    /// `t` for `s * t` with the coefficient `s`, in one of many forms.
    fn scaled(&mut self, s: u64, t: Tm) -> Tm {
        if s == 1 && self.random.coin() {
            return t;
        }
        let c = self.scalar(s);
        if self.random.coin() {
            self.binary(self.l.mul, c, t)
        } else {
            self.binary(self.l.mul, t, c)
        }
    }

    /// The sum of `atom j * first * ratio^i` for all j = index + i * 2^given.
    fn nested(&mut self, index: usize, given: u32, first: u64, ratio: u64) -> Tm {
        if 1 << given == self.atoms.len() {
            return self.scaled(first, self.atoms[index]);
        }
        let n = self.r.n;
        let outer = if self.random.coin() { 1 } else { 1 + self.below(n - 1) };
        let (inner, square) = (self.divide(first, outer), self.r.times(ratio, ratio));
        let even = self.nested(index, given + 1, inner, square);
        let mut odd = self.r.times(inner, ratio);
        let factor = 1 + self.below(n - 1);
        let minus = self.random.coin();
        if minus {
            odd = n - odd;
        }
        let part = self.divide(odd, factor);
        let part = self.nested(index + (1 << given), given + 1, part, square);
        let part = self.scaled(factor, part);
        let t = if minus {
            self.binary(self.l.sub, even, part)
        } else if self.random.coin() {
            self.binary(self.l.add, part, even)
        } else {
            self.binary(self.l.add, even, part)
        };
        let t = self.scaled(outer, t);
        if self.below(4) == 0 && self.s.dest_eq(t).is_none() {
            let m = self.r.modulus;
            return self.binary(self.l.rem, t, m);
        }
        t
    }

    /// `isum (0..2^k - 1) (\j. x (2 * j + 1) * (c * b pow (e * j + a)))`, or
    /// something like that; the first weight and the ratio.
    fn sum(&mut self, base: u64) -> (Tm, u64, u64) {
        let n = self.r.n;
        let (l, c) = (self.l, self.c.clone());
        let j = self.var("j", c.num);
        let x = self.var("x", c.int_fun);
        // the argument of x
        let step = 1 + self.below(3);
        let (two, start) = (self.numeral(step), self.below(5));
        let start = self.numeral(start);
        let at = self.binary(c.times, two, j);
        let at = self.binary(c.plus, at, start);
        let atom = |t: &mut Self, at: Tm| t.s.app(x, at);
        self.atoms = (0..self.atoms.len() as u64)
            .map(|i| {
                let v = self.l.digits.small_value(self.s, start).unwrap() + step * i;
                let v = self.numeral(v);
                atom(self, v)
            })
            .collect();
        let atom = atom(self, at);
        // the weight
        let (a, e, scale) = (self.below(300), 1 + self.below(300), 1 + self.below(n - 1));
        let (et, at) = (self.numeral(e), self.numeral(a));
        let exponent = if self.random.coin() { self.binary(c.times, et, j) } else { self.binary(c.times, j, et) };
        let exponent = self.binary(c.plus, exponent, at);
        let b = self.literal(base);
        let m = self.r.modulus;
        let mut weight = self.binary(l.pow, b, exponent);
        if self.random.coin() {
            weight = self.binary(l.rem, weight, m);
        }
        let mut first = self.r.pow(base, a);
        if self.random.coin() {
            weight = self.scaled(scale, weight);
            first = match weight {
                w if binary_factor(self, w) => self.r.times(first, scale),
                _ => first,
            };
        }
        let body = if self.random.coin() { self.binary(l.mul, atom, weight) } else { self.binary(l.mul, weight, atom) };
        let function = self.s.abs(j, body);
        let (zero, last) = (self.numeral(0), self.numeral(self.atoms.len() as u64 - 1));
        let range = self.binary(c.range, zero, last);
        let mut t = self.binary(c.sum, range, function);
        if self.random.coin() {
            t = self.binary(l.rem, t, m);
        }
        (t, first, self.r.pow(base, e))
    }
}

/// Is the weight a product?
fn binary_factor(t: &Terms, w: Tm) -> bool {
    crate::passes::reprove::congruence::language::binary(t.s, t.l.mul, w).is_some()
}

/// Runs `f` with what is needed to prove transforms, for all fields.
fn with_transforms(seed: u64, f: impl Fn(&mut Terms, &mut Modulus, &mut Numbers, u64) + Send) {
    with_big_stack(move || {
        for (i, &(n, base)) in FIELDS.iter().enumerate() {
            let (mut p, _) = library();
            let mut s = Steps::new(&mut p);
            let laws = Laws::new(&mut s).unwrap();
            let numerals = Numerals::new(&laws, &mut s).unwrap();
            let l = Language::new(&laws, &mut s, numerals.digits).unwrap();
            let c = Constants::new(&laws, &mut s, &l).unwrap();
            let rules = Rules::new(&laws, &mut s).unwrap();
            let tools = Tools::new(&mut s, &laws, numerals, l).unwrap();
            let mut numbers = Numbers::new(&s, &l, &c, &rules);
            let modulus = l.make_literal(&mut s, n);
            let mut m = Modulus::new(&mut s, &tools, &rules, &c, (n, modulus), base).unwrap();
            let r = Reader::new(l, n, modulus);
            let random = Random::new(seed + i as u64);
            f(&mut Terms { s: &mut s, l, c, r, random, atoms: vec![] }, &mut m, &mut numbers, base);
        }
    });
}

fn prove_transform(t: &mut Terms, m: &mut Modulus, numbers: &mut Numbers, nested: Tm, sum: Tm) -> Result<()> {
    let left = t.random.coin();
    let modulus = m.reader.modulus;
    let goal = Goal { modulus, nested, other: sum, left, sum, via: None };
    let th = prove(t.s, m, &FastMap::default(), numbers, &goal)?;
    let (x, y) = if left { (nested, sum) } else { (sum, nested) };
    assert_eq!(t.s.concl(th), t.l.congruence(t.s, x, y, modulus));
    assert_eq!(t.s.hyps_id(th), NO_HYPS);
    Ok(())
}

#[test]
fn nested_forms_are_sums() {
    with_transforms(1, |t, m, numbers, base| {
        for round in 0..24 {
            t.atoms = vec![0; 4 << (round % 4)];
            let (sum, first, ratio) = t.sum(base);
            let nested = t.nested(0, 0, first, ratio);
            prove_transform(t, m, numbers, nested, sum).unwrap();
        }
        assert!(m.parts.count > 24 * 3);
    });
}

#[test]
fn other_sums_have_no_proof() {
    with_transforms(2, |t, m, numbers, base| {
        for round in 0..16 {
            t.atoms = vec![0; 4 << (round % 3)];
            let (sum, first, ratio) = t.sum(base);
            let n = t.r.n;
            match round % 3 {
                0 => {
                    let nested = t.nested(0, 0, first % (n - 1) + 1, ratio);
                    assert!(prove_transform(t, m, numbers, nested, sum).is_err());
                }
                1 => {
                    let nested = t.nested(0, 0, first, n - ratio);
                    assert!(prove_transform(t, m, numbers, nested, sum).is_err());
                }
                _ => {
                    let i = t.below(t.atoms.len() as u64 - 1) as usize;
                    t.atoms.swap(i, i + 1);
                    let nested = t.nested(0, 0, first, ratio);
                    assert!(prove_transform(t, m, numbers, nested, sum).is_err());
                }
            }
        }
    });
}
