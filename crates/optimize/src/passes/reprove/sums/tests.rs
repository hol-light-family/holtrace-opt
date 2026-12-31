//! Tests on random sums. The recorded laws are also the proof in which the
//! tests work, because it has all number types.

use super::*;
use crate::outline::{Copier, Outline};
use crate::pass::Context;
use crate::passes::reprove::laws::library;
use crate::passes::reprove::numerals::Digits;
use crate::passes::reprove::{REPROVE, SUMS};
use crate::random::Random;
use crate::testing::run;
use inspect::util::with_big_stack;
use inspect::{Proof, Terms, NO_HYPS};
use std::collections::BTreeMap;

/// Runs `f` with all that is needed to prove sums in this proof.
fn with_prover_in<T>(p: &mut Proof, f: impl FnOnce(&mut Prover, &[Ring]) -> T) -> T {
    let mut s = Steps::new(p);
    let laws = Laws::new(&mut s).unwrap();
    let Sums { rings, mut tools } = Sums::new(&mut s, &laws).unwrap();
    f(&mut Prover::new(&mut s, &mut tools), &rings)
}

fn with_prover(f: impl FnOnce(&mut Prover, &[Ring]) + Send) {
    with_big_stack(|| with_prover_in(&mut library().0, f))
}

// ---- terms ----

fn numeral(p: &mut Prover, n: u128) -> Tm {
    let digits: Vec<bool> = (0..128).map(|i| n >> i & 1 == 1).collect();
    let d = p.tools.numerals.digits;
    let t = d.write(p, &digits);
    p.app(d.numeral, t)
}

fn literal(p: &mut Prover, g: &Ring, n: i64) -> Tm {
    let t = numeral(p, n.unsigned_abs() as u128);
    let t = g.of_num.map_or(t, |f| p.app(f, t));
    if n < 0 {
        p.app(g.neg.unwrap(), t)
    } else {
        t
    }
}

fn power_of_two(p: &mut Prover, g: &Ring, n: u32) -> Tm {
    let (two, n) = (literal(p, g, 2), numeral(p, n as u128));
    let f = p.app(g.pow.unwrap(), two);
    p.app(f, n)
}

fn atom(p: &mut Prover, g: &Ring, i: usize) -> Tm {
    let name = p.name(&format!("x{i}"));
    p.var(name, g.ty)
}

/// The sum of the summands, bracketed to the right.
fn sum_of(p: &mut Prover, g: &Ring, summands: &[Tm]) -> Tm {
    let (&last, rest) = summands.split_last().unwrap();
    rest.iter().rev().fold(last, |t, &x| g.plus(p, x, t))
}

/// A polynomial: the atoms of each monomial, sorted, and its coefficient.
type Polynomial = BTreeMap<Vec<Tm>, i128>;

/// The polynomial for a term, by multiplying out.
fn polynomial(k: &Terms, d: &Digits, g: &Ring, t: Tm) -> Polynomial {
    let of = |t| polynomial(k, d, g, t);
    let constant = |n: i128| BTreeMap::from([(vec![], n)]);
    let add = |mut a: Polynomial, b: Polynomial, sign: i128| {
        for (m, c) in b {
            *a.entry(m).or_insert(0) += sign * c;
        }
        a
    };
    let mul = |a: &Polynomial, b: &Polynomial| {
        let mut r = Polynomial::new();
        for (m, c) in a {
            for (n, d) in b {
                let mut mn = [&m[..], &n[..]].concat();
                mn.sort_unstable();
                *r.entry(mn).or_insert(0) += c * d;
            }
        }
        r
    };
    let mut r = match g.shape(k, d, t) {
        Shape::Add(a, b) => add(of(a), of(b), 1),
        Shape::Sub(a, b) => add(of(a), of(b), -1),
        Shape::Neg(a) => add(constant(0), of(a), -1),
        Shape::Mul(a, b) => mul(&of(a), &of(b)),
        Shape::Pow(a, n) => (0..d.small_value(k, n).unwrap()).fold(constant(1), |r, _| mul(&r, &of(a))),
        Shape::Literal(n) => constant(d.small_value(k, n).unwrap() as i128),
        Shape::Quotient(..) => panic!("no quotients in the tests"),
        Shape::Atom => BTreeMap::from([(vec![t], 1)]),
    };
    r.retain(|_, c| *c != 0);
    r
}

/// Checks that `e` was proved without hypotheses.
fn assert_proved(p: &mut Prover, e: Equation) {
    let goal = p.eq(e.from, e.to);
    match e.thm {
        None => assert_eq!(e.from, e.to),
        Some(th) => assert_eq!((p.hyps_id(th), p.concl(th)), (NO_HYPS, goal), "{}", p.show_thm(th, 300)),
    }
}

/// Random expressions with sums in them.
struct Expressions<'g> {
    g: &'g Ring,
    random: Random,
    /// Coefficients are powers of 2, and no two summands are of one kind.
    powers: bool,
    atoms: usize,
}

impl Expressions<'_> {
    fn coefficient(&mut self, p: &mut Prover) -> Tm {
        let n = self.random.below(9);
        if self.powers || self.random.below(8) == 0 {
            return power_of_two(p, self.g, n);
        }
        let negative = self.g.neg.is_some() && self.random.coin();
        literal(p, self.g, if negative { -(n as i64) } else { n as i64 })
    }

    fn summand(&mut self, p: &mut Prover) -> Tm {
        if self.powers {
            self.atoms += 1;
            let x = atom(p, self.g, self.atoms);
            return self.maybe_times(p, x);
        }
        let x = match self.random.below(8) {
            0 => return self.coefficient(p),
            7 => {
                let (x, y) = (atom(p, self.g, 7), atom(p, self.g, 8));
                self.g.times(p, x, y)
            }
            i => atom(p, self.g, i as usize % 5),
        };
        self.maybe_times(p, x)
    }

    /// x, c * x or x * c
    fn maybe_times(&mut self, p: &mut Prover, x: Tm) -> Tm {
        let c = self.coefficient(p);
        match self.random.below(4) {
            0 => x,
            1 => self.g.times(p, x, c),
            _ => self.g.times(p, c, x),
        }
    }

    fn expression(&mut self, p: &mut Prover, depth: u32) -> Tm {
        if depth == 0 || self.random.below(8) == 0 {
            return self.summand(p);
        }
        let a = self.expression(p, depth - 1);
        match (self.random.below(8), self.g.neg, self.g.sub) {
            (0..=2, ..) => self.maybe_times(p, a),
            (3, Some(neg), _) if !self.powers => p.app(neg, a),
            (4, _, Some(sub)) if !self.powers => {
                let b = self.expression(p, depth - 1);
                let f = p.app(sub, a);
                p.app(f, b)
            }
            _ => {
                let b = self.expression(p, depth - 1);
                self.g.plus(p, a, b)
            }
        }
    }

    /// The summands of a sum that is bracketed to the right, in another order,
    /// and some of them with the number behind.
    fn rearrange(&mut self, p: &mut Prover, t: Tm) -> Tm {
        let mut summands = vec![];
        let mut rest = Some(t);
        while let Some(t) = rest {
            let first;
            (first, rest) = match p.shape(self.g, t) {
                Shape::Add(a, b) => (a, Some(b)),
                _ => (t, None),
            };
            summands.push(match p.shape(self.g, first) {
                Shape::Mul(c, x) if self.random.below(4) == 0 => self.g.times(p, x, c),
                _ => first,
            });
        }
        self.random.shuffle(&mut summands);
        sum_of(p, self.g, &summands)
    }
}

// ---- the laws ----

#[test]
fn all_number_types_have_all_their_laws() {
    with_prover(|_, rings| {
        let [num, int, real] = rings else { panic!("{} number types", rings.len()) };
        assert!(num.pow.is_some() && num.sub.is_none() && num.neg.is_none() && num.of_num.is_none());
        for g in [int, real] {
            assert!(g.pow.is_some() && g.sub.is_some() && g.neg.is_some() && g.of_num.is_some());
        }
        assert!(int.div.is_none() && real.div.is_some());
    });
}

#[test]
fn a_proof_without_reals_gets_no_laws_about_them() {
    with_big_stack(|| {
        // leave out the reals, and all that needs them, such as the integers
        let (p, o) = library();
        let mut c = Copier::new(&p);
        for i in 0..p.len() {
            if p.rule(i) != Rule::TypeDef || !p.typedef_names(i).starts_with("]real]") {
                let _ = c.thm(i, &o);
            }
        }
        let mut p = c.to;
        let given = |p: &Proof| (0..p.len()).filter(|&i| p.rule(i).is_definition()).count();
        let before = given(&p);
        with_prover_in(&mut p, |_, rings| assert_eq!(rings.len(), 1));
        assert_eq!(given(&p), before);
    });
}

// ---- sums ----

/// Sorts random sums and compares the results as polynomials.
fn sort_random_sums(powers: bool) {
    with_prover(|p, rings| {
        for (g, seed) in rings.iter().flat_map(|g| (0..150).map(move |seed| (g, seed))) {
            let mut x = Expressions { g, random: Random::new(seed), powers, atoms: 0 };
            let depth = x.random.below(6);
            let t = x.expression(p, depth);
            let e = Walk::new(p, g, Order::default()).sort(t).unwrap_or_else(|e| panic!("{e}: {}", p.show(t, 500)));
            assert_proved(p, e);
            assert_eq!(e.from, t);
            assert!(Order::of(p, g, e.to).is_some(), "not a sum of different monomials: {}", p.show(e.to, 300));
            let digits = p.tools.numerals.digits;
            let value = polynomial(p, &digits, g, t);
            assert_eq!(value, polynomial(p, &digits, g, e.to), "{}", p.show(t, 500));

            // the same into a given order, and the other way round
            let r = x.rearrange(p, e.to);
            for (l, r) in [(t, r), (r, t), (r, e.to)] {
                let e = prove(p, g, l, r).unwrap_or_else(|e| panic!("{e}: {} = {}", p.show(l, 500), p.show(r, 500)));
                assert_proved(p, e);
                assert_eq!((e.from, e.to), (l, r));
            }
        }
    });
}

#[test]
fn sums_with_numbers_as_coefficients_are_sorted() {
    sort_random_sums(false);
}

#[test]
fn sums_with_powers_as_coefficients_are_sorted() {
    sort_random_sums(true);
}

/// The worst order: from right to left each summand but the last comes behind
/// all others, so that it starts a list of its own.
#[test]
fn a_long_sum_is_turned_round_with_few_steps() {
    with_prover(|p, rings| {
        for g in rings {
            let mut cost = vec![];
            for n in [50, 200] {
                let mut summands: Vec<Tm> = (0..n).map(|i| atom(p, g, i)).collect();
                let l = sum_of(p, g, &summands);
                summands[..n - 1].reverse();
                let r = sum_of(p, g, &summands);
                let before = p.len();
                let e = prove(p, g, l, r).unwrap();
                assert_proved(p, e);
                assert_eq!((e.from, e.to), (l, r));
                cost.push(p.len() - before);
            }
            // the first one includes the rules
            assert!(cost[0] < 4000 && cost[1] < 20 * 200, "{cost:?}");
        }
    });
}

#[test]
fn different_sums_are_not_proved_equal() {
    with_prover(|p, rings| {
        for g in rings {
            let (x, y, two) = (atom(p, g, 1), atom(p, g, 2), literal(p, g, 2));
            let l = g.plus(p, x, y);
            let r = g.times(p, two, x);
            assert!(prove(p, g, l, r).is_err());
            assert_ne!(p.value(g, l), p.value(g, r));
        }
    });
}

// ---- the whole pass ----

/// x1 + (x2 + ..) = the same sum backwards, by exchanging neighbours below
/// all the sums around them. Takes about n^3 inferences.
fn reverse_slowly(p: &mut Prover, g: &Ring, n: usize) -> Thm {
    let mut summands: Vec<Tm> = (1..=n).map(|i| atom(p, g, i)).collect();
    let mut all = Equation::same(sum_of(p, g, &summands));
    for end in (1..n).rev() {
        for i in 0..end {
            let (x, y) = (summands[i], summands[i + 1]);
            let mut e = if i + 2 == n {
                p.add_comm(g, x, y).unwrap()
            } else {
                let rest = sum_of(p, g, &summands[i + 2..]);
                let swap = p.derived(g, rules::Case::Swap).unwrap();
                p.apply(swap, &[(g.vars.x, Some(x)), (g.vars.y, Some(y)), (g.vars.z, Some(rest))], &[]).unwrap()
            };
            for &above in summands[..i].iter().rev() {
                e = p.binary(g.add, Equation::same(above), e).unwrap();
            }
            all = p.trans(all, e).unwrap();
            summands.swap(i, i + 1);
        }
    }
    all.thm.unwrap()
}

#[test]
fn a_long_winded_proof_gets_shorter() {
    with_big_stack(|| {
        for at in 0..3 {
            let (mut p, _) = library();
            let th = with_prover_in(&mut p, |p, rings| reverse_slowly(p, &rings[at], 16));
            let o = Outline { named: vec![(th, "reversed".into())], ..Outline::default() };
            for pass in [&SUMS, &REPROVE] {
                let mut cx = Context::new(pass);
                let (before, after) = run(pass, &mut cx, &p, &o);
                let saved = before.proof.len() - after.proof.len();
                assert!(saved > 1000, "{} -> {}", before.proof.len(), after.proof.len());
            }
        }
    });
}

#[test]
fn proofs_without_numerals_stay_as_they_are() {
    with_big_stack(|| {
        for seed in 0..20 {
            let (p, o) = crate::testing::random_proof(seed, 200);
            let (before, after) = crate::testing::check(&SUMS, &p, &o);
            assert_eq!(before, after);
        }
    });
}
