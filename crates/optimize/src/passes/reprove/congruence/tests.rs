//! Tests on random transforms. The recorded laws are also the proof in which
//! the tests work.

use super::super::laws::library;
use super::*;
use crate::outline::Outline;
use crate::pass::Context;
use crate::passes::reprove::{CONGRUENCE, REPROVE};
use crate::random::Random;
use crate::testing::run;
use inspect::util::with_big_stack;

/// Prime moduli and an element of a small group for each.
const FIELDS: &[(u64, u64)] = &[(3329, 17), (7681, 62), (17, 3), (8380417, 1753)];

struct Terms<'a, 'b> {
    s: &'a mut Steps<'b>,
    l: Language,
    n: u64,
    random: Random,
}

impl Terms<'_, '_> {
    fn below(&mut self, n: u64) -> u64 {
        self.random.below(n as u32) as u64
    }

    fn binary(&mut self, op: Tm, x: Tm, y: Tm) -> Tm {
        self.l.binary(self.s, op, x, y)
    }

    fn atom(&mut self, name: &str, i: usize) -> Tm {
        let name = self.s.name(&format!("{name}{i}"));
        self.s.var(name, self.l.int)
    }

    /// A term made of literals.
    fn scalar(&mut self, depth: u32) -> Tm {
        let n = self.n;
        let c = 1 + self.below(n - 1);
        match self.below(4) {
            0 if depth > 0 => {
                let x = self.scalar(depth - 1);
                self.s.app(self.l.neg, x)
            }
            1 if depth > 0 => {
                let (x, y) = (self.scalar(depth - 1), self.scalar(depth - 1));
                self.binary(self.l.mul, x, y)
            }
            2 => self.l.make_literal(self.s, c + n),
            _ => self.l.make_literal(self.s, c),
        }
    }

    /// A nested sum in which each atom occurs once.
    fn nested(&mut self, atoms: &[Tm]) -> Tm {
        let t = if atoms.len() == 1 {
            atoms[0]
        } else {
            let k = 1 + self.below(atoms.len() as u64 - 1) as usize;
            let (x, y) = (self.nested(&atoms[..k]), self.nested(&atoms[k..]));
            let op = if self.random.coin() { self.l.add } else { self.l.sub };
            self.binary(op, x, y)
        };
        match self.below(6) {
            0 => self.s.app(self.l.neg, t),
            1 | 2 => {
                let c = self.scalar(2);
                self.binary(self.l.mul, c, t)
            }
            3 => {
                let c = self.scalar(1);
                self.binary(self.l.mul, t, c)
            }
            4 => {
                let m = self.l.make_literal(self.s, self.n);
                self.binary(self.l.rem, t, m)
            }
            _ => t,
        }
    }

    /// `x * factor + ..` in a random order; the factors have these values.
    fn flat(&mut self, summands: &[(Tm, u64)], base: u64) -> Tm {
        let mut v = summands.to_vec();
        for i in (1..v.len()).rev() {
            v.swap(i, self.random.below(i as u32 + 1) as usize);
        }
        let terms: Vec<Tm> = v.into_iter().map(|(x, c)| self.summand(x, c, base)).collect();
        let (&last, rest) = terms.split_last().unwrap();
        rest.iter().rev().fold(last, |t, &x| self.binary(self.l.add, x, t))
    }

    fn summand(&mut self, x: Tm, c: u64, base: u64) -> Tm {
        let r = Reader::new(self.l, self.n, 0);
        // a power of the base with this value, with a large exponent
        let start = self.below(5000);
        let power = (start..start + 600).find(|&e| r.pow(base, e) == c);
        let factor = match power {
            Some(e) => {
                let (b, e) = (self.l.make_literal(self.s, base), self.l.number(self.s, e));
                let e = self.s.app(self.l.digits.numeral, e);
                let t = self.binary(self.l.pow, b, e);
                let m = self.l.make_literal(self.s, self.n);
                if self.random.coin() {
                    self.binary(self.l.rem, t, m)
                } else {
                    t
                }
            }
            None => self.l.make_literal(self.s, c),
        };
        self.binary(self.l.mul, x, factor)
    }
}

fn tools(s: &mut Steps) -> Tools {
    let laws = Laws::new(s).unwrap();
    let numerals = Numerals::new(&laws, s).unwrap();
    let l = Language::new(&laws, s, numerals.digits).unwrap();
    Tools::new(s, &laws, numerals, l).unwrap()
}

/// Runs `f` with what is needed to prove congruences.
fn with_tools(seed: u64, f: impl Fn(&mut Terms, &Tools) + Send) {
    with_big_stack(move || {
        let (mut p, _) = library();
        let mut s = Steps::new(&mut p);
        let tools = tools(&mut s);
        f(&mut Terms { l: tools.l, s: &mut s, n: 0, random: Random::new(seed) }, &tools);
    });
}

impl Terms<'_, '_> {
    /// Changes to this modulus. `base` is a number whose powers occur.
    fn modulo(&mut self, tools: &Tools, n: u64, base: u64) -> Modulus {
        self.n = n;
        let m = self.l.make_literal(self.s, n);
        let r = reader(self.l, self.s, (n, m), &[], Some(base));
        Modulus::new(tools, self.s, r)
    }
}

/// Proves x == y in the way of the pass.
fn prove_congruence(t: &mut Terms, m: &mut Modulus, x: Tm, y: Tm) -> Result<Thm> {
    let known = Known { equations: FastMap::default(), named: FastMap::default() };
    let modulus = m.reader.modulus;
    let goal = Goal { modulus, left: x, right: y, via: None, atoms: FastMap::default() };
    let th = prove(t.s, &mut m.reader, &known, &mut m.forms, &goal)?;
    assert_eq!(t.s.concl(th), t.l.congruence(t.s, x, y, modulus));
    assert_eq!(t.s.hyps_id(th), NO_HYPS);
    Ok(th)
}

/// The coefficients of the atoms, by reading the term.
fn coefficients(t: &Terms, r: &mut Reader, x: Tm) -> Vec<(Tm, u64)> {
    r.linear(t.s, &FastMap::default(), x).to_vec()
}

#[test]
fn nested_forms_equal_flat_ones() {
    with_tools(1, |t, tools| {
        let mut proved = 0;
        for round in 0..60 {
            let (n, base) = FIELDS[round % FIELDS.len()];
            let mut m = t.modulo(tools, n, base);
            let atoms: Vec<Tm> = (0..1 + round % 13).map(|i| t.atom("x", i)).collect();
            let x = t.nested(&atoms);
            let c = coefficients(t, &mut m.reader, x);
            if c.len() != atoms.len() {
                continue; // a coefficient is 0
            }
            let y = t.flat(&c, base);
            if coefficients(t, &mut m.reader, y).len() != c.len() {
                continue; // a power that was not read
            }
            prove_congruence(t, &mut m, x, y).unwrap();
            proved += 1;
        }
        assert!(proved > 30, "{proved}");
    });
}

#[test]
fn wrong_congruences_have_no_proof() {
    with_tools(2, |t, tools| {
        let (n, base) = FIELDS[0];
        let mut m = t.modulo(tools, n, base);
        let atoms: Vec<Tm> = (0..8).map(|i| t.atom("x", i)).collect();
        for _ in 0..20 {
            let x = t.nested(&atoms);
            let mut c = coefficients(t, &mut m.reader, x);
            let i = t.below(c.len() as u64) as usize;
            c[i].1 = c[i].1 % (n - 1) + 1;
            let y = t.flat(&c, base);
            assert!(prove_congruence(t, &mut m, x, y).is_err());
        }
    });
}

#[test]
fn products_and_powers() {
    with_tools(3, |t, tools| {
        for &(n, base) in FIELDS {
            let Modulus { reader: mut r, mut forms } = t.modulo(tools, n, base);
            let m = r.modulus;
            for _ in 0..600 {
                let (a, b) = (1 + t.below(n - 1), 1 + t.below(n - 1));
                let a = if t.random.coin() { r.pow(base, a) } else { a };
                let b = if t.random.coin() { r.pow(base, b) } else { b };
                let (c, th) = forms.facts.product(t.s, a, b).unwrap();
                assert_eq!(c, r.times(a, b));
                let (x, y, z) = (t.l.make_literal(t.s, a), t.l.make_literal(t.s, b), t.l.make_literal(t.s, c));
                let xy = t.binary(t.l.mul, x, y);
                assert_eq!(t.s.concl(th), t.l.congruence(t.s, xy, z, m));
                assert_eq!(t.s.hyps_id(th), NO_HYPS);
            }
            if r.base.is_some() {
                for e in [0, 1, 2, 255, 256, 257, 511, 512, 30000] {
                    let (b, x) = (t.l.make_literal(t.s, base), t.l.number(t.s, e));
                    let x = t.s.app(t.l.digits.numeral, x);
                    let x = t.binary(t.l.pow, b, x);
                    let th = forms.facts.scalar(t.s, &mut r, &FastMap::default(), x).unwrap();
                    let v = t.l.make_literal(t.s, r.pow(base, e));
                    assert_eq!(t.s.concl(th), t.l.congruence(t.s, x, v, m));
                    assert_eq!(t.s.hyps_id(th), NO_HYPS);
                }
            }
        }
    });
}

/// The pass finds a proof that goes in circles, and makes a shorter one from
/// laws that this proof has.
#[test]
fn the_pass_replaces_a_long_proof() {
    with_big_stack(|| {
        let (mut p, laws) = library();
        let mut named = laws.named;
        let mut s = Steps::new(&mut p);
        let tools = tools(&mut s);
        let mut t = Terms { l: tools.l, s: &mut s, n: 0, random: Random::new(4) };
        let (n, base) = FIELDS[0];
        let mut m = t.modulo(&tools, n, base);
        let atoms: Vec<Tm> = (0..8).map(|i| t.atom("x", i)).collect();
        let x = t.nested(&atoms);
        let c = coefficients(&t, &mut m.reader, x);
        let y = t.flat(&c, base);
        let mut th = prove_congruence(&mut t, &mut m, x, y).unwrap();
        let same = s.refl(s.concl(th)).unwrap();
        for _ in 0..5000 {
            th = s.infer(Rule::EqMp, &[same, th]).unwrap();
        }
        named.push((th, "transform".into()));
        drop(s);
        let o = Outline { named, ..Outline::default() };
        for pass in [&CONGRUENCE, &REPROVE] {
            let mut cx = Context::new(pass);
            let (_, new) = run(pass, &mut cx, &p, &o);
            assert!(cx.counts.0.get(Congruences::PROVED).is_some_and(|&n| n > 0));
            assert!(new.proof.len() + 4000 < p.len());
        }
    });
}
