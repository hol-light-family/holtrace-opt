//! Tests on random statements about random points. The recorded laws are also
//! the proof in which the tests work.

use super::super::laws::library;
use super::super::LINEAR as PASS;
use super::*;
use crate::outline::Outline;
use crate::pass::Context;
use crate::random::Random;
use crate::testing::run;
use inspect::util::with_big_stack;

/// The connectives, and the relations of a number type.
#[derive(Clone, Copy)]
struct Operators {
    not: Tm,
    and: Tm,
    or: Tm,
    imp: Tm,
    iff: Tm,
    at_most: Tm,
    less: Tm,
    at_least: Tm,
    greater: Tm,
    equal: Tm,
}

impl Operators {
    fn new(s: &mut Steps, laws: &Laws, name: &str) -> Operators {
        fn operator(s: &Steps, t: Tm) -> Tm {
            match s.term(t) {
                inspect::Term::App { fun, .. } => match s.term(fun) {
                    inspect::Term::App { fun, .. } => fun,
                    _ => fun,
                },
                _ => panic!("no operator"),
            }
        }
        let mut law = |name: String| laws.statement(s, &name).unwrap();
        let [not, and, or, imp, equal] = ["B_NOT_NOT", "B_AND", "B_OR", "B_IMP", &format!("{name}_ANTI")].map(|n| law(n.into()));
        let [at_least, greater] = ["GE", "GT"].map(|n| law(format!("{name}_{n}")));
        let left = |t: Tm| s.dest_eq(t).unwrap().0;
        let right = |t: Tm| s.dest_eq(t).unwrap().1;
        Operators {
            not: operator(s, left(not)),
            and: operator(s, and),
            or: operator(s, or),
            imp: operator(s, right(imp)),
            iff: operator(s, imp),
            at_most: operator(s, right(at_least)),
            less: operator(s, right(greater)),
            at_least: operator(s, left(at_least)),
            greater: operator(s, left(greater)),
            equal: operator(s, equal),
        }
    }
}

/// A term with its value at the point.
#[derive(Clone, Copy)]
struct Number {
    t: Tm,
    value: i64,
}

/// Terms and formulas over one number type, and a point.
struct Point<'a, 'b> {
    s: &'a mut Steps<'b>,
    ring: Ring,
    digits: super::super::numerals::Digits,
    o: Operators,
    random: Random,
    atoms: Vec<Number>,
}

impl Point<'_, '_> {
    fn below(&mut self, n: u32) -> i64 {
        self.random.below(n) as i64
    }

    fn whole(&self) -> bool {
        self.ring.div.is_none()
    }

    /// Other values for the variables.
    fn move_on(&mut self) {
        let natural = self.ring.of_num.is_none();
        self.atoms = (0..5)
            .map(|i| {
                let name = self.s.name(["x", "y", "z", "a", "b"][i]);
                let value = self.below(20) - if natural { 0 } else { 10 };
                Number { t: self.s.var(name, self.ring.ty), value }
            })
            .collect();
    }

    fn apply(&mut self, op: Tm, x: Tm, y: Tm) -> Tm {
        let f = self.s.app(op, x);
        self.s.app(f, y)
    }

    fn literal(&mut self, n: i64) -> Number {
        let t = self.digits.numeral(self.s, n.unsigned_abs());
        let t = self.ring.of_num.map_or(t, |f| self.s.app(f, t));
        Number { t: if n < 0 { self.s.app(self.ring.neg.unwrap(), t) } else { t }, value: n }
    }

    fn plus(&mut self, x: Number, y: Number) -> Number {
        let (x, y) = if self.random.coin() { (x, y) } else { (y, x) };
        Number { t: self.apply(self.ring.add, x.t, y.t), value: x.value + y.value }
    }

    fn times(&mut self, c: i64, x: Number) -> Number {
        let n = self.literal(c);
        let (a, b) = if self.random.coin() { (n, x) } else { (x, n) };
        Number { t: self.apply(self.ring.mul, a.t, b.t), value: c * x.value }
    }

    /// A small linear expression.
    fn number(&mut self) -> Number {
        let mut n = if self.below(4) == 0 {
            let n = self.below(12);
            self.literal(n)
        } else {
            self.summand()
        };
        for _ in 0..self.below(3) {
            let x = self.summand();
            n = match (self.ring.sub, self.below(3)) {
                (Some(op), 0) => Number { t: self.apply(op, n.t, x.t), value: n.value - x.value },
                _ => self.plus(n, x),
            };
        }
        n
    }

    fn summand(&mut self) -> Number {
        let i = self.below(5) as usize;
        let (x, c) = (self.atoms[i], 2 + self.below(3));
        match (self.ring.neg, self.below(6)) {
            (Some(neg), 0) => Number { t: self.s.app(neg, x.t), value: -x.value },
            (Some(_), 1) => self.times(-c, x),
            (_, 2 | 3) => self.times(c, x),
            _ => x,
        }
    }

    // ---- formulas ----

    fn not(&mut self, t: Tm) -> Tm {
        self.s.app(self.o.not, t)
    }

    /// `l <= r`, or `l < r`, in one of its forms.
    fn order(&mut self, l: Tm, r: Tm, strict: bool) -> Tm {
        let o = self.o;
        let (yes, back, no) = if strict { (o.less, o.greater, o.at_most) } else { (o.at_most, o.at_least, o.less) };
        match self.below(3) {
            0 => self.apply(yes, l, r),
            1 => self.apply(back, r, l),
            _ => {
                let t = self.apply(no, r, l);
                self.not(t)
            }
        }
    }

    /// A relation that holds at the point: `l <= r` or, if it is strict,
    /// `l < r`.
    fn relation(&mut self) -> (Number, Number, bool) {
        let (l, r) = (self.number(), self.number());
        let (l, r) = if l.value <= r.value { (l, r) } else { (r, l) };
        (l, r, l.value < r.value && self.random.coin())
    }

    /// A formula that holds at the point.
    fn formula(&mut self, depth: u32) -> Tm {
        if depth == 0 {
            let (l, r) = (self.number(), self.number());
            let equation = self.below(4) == 0 || l.value == r.value;
            return match l.value.cmp(&r.value) {
                std::cmp::Ordering::Equal => self.apply(self.o.equal, l.t, r.t),
                _ if equation => {
                    let t = self.apply(self.o.equal, l.t, r.t);
                    self.not(t)
                }
                std::cmp::Ordering::Less => {
                    let strict = self.random.coin();
                    self.order(l.t, r.t, strict)
                }
                std::cmp::Ordering::Greater => {
                    let strict = self.random.coin();
                    self.order(r.t, l.t, strict)
                }
            };
        }
        let (a, b) = (self.formula(depth - 1), self.formula(depth - 1));
        let o = self.o;
        let swap = self.random.coin();
        let either = |t: &mut Self, op: Tm, a: Tm, b: Tm| if swap { t.apply(op, b, a) } else { t.apply(op, a, b) };
        match self.below(6) {
            0 => either(self, o.and, a, b),
            1 => either(self, o.iff, a, b),
            2 => {
                let b = self.not(b);
                either(self, o.or, a, b)
            }
            3 => {
                let b = self.not(b);
                self.apply(o.imp, b, a)
            }
            4 => {
                let (a, b) = (self.not(a), self.not(b));
                let t = either(self, o.or, a, b);
                self.not(t)
            }
            _ => {
                let b = self.not(b);
                let t = self.apply(o.imp, a, b);
                self.not(t)
            }
        }
    }

    /// The same formula in other words.
    fn rephrase(&mut self, t: Tm) -> Tm {
        let o = self.o;
        let inspect::Term::App { fun, arg: r } = self.s.term(t) else { return t };
        if fun == o.not {
            let r = self.rephrase(r);
            return self.not(r);
        }
        let inspect::Term::App { fun: op, arg: l } = self.s.term(fun) else { return t };
        if op == o.and || op == o.or {
            let (l, r) = (self.rephrase(l), self.rephrase(r));
            return match self.below(3) {
                0 => {
                    let (l, r) = (self.not(l), self.not(r));
                    let t = self.apply(if op == o.and { o.or } else { o.and }, l, r);
                    self.not(t)
                }
                1 => self.apply(op, r, l),
                _ => self.apply(op, l, r),
            };
        }
        if op == o.imp {
            let (l, r) = (self.rephrase(l), self.rephrase(r));
            let l = self.not(l);
            return self.apply(o.or, l, r);
        }
        if op == o.iff && self.s.type_of(l) == self.s.bool_ty {
            let (l, r) = (self.rephrase(l), self.rephrase(r));
            return self.apply(op, r, l);
        }
        match op {
            _ if op == o.at_most => self.order(l, r, false),
            _ if op == o.less => self.order(l, r, true),
            _ if op == o.at_least => self.order(r, l, false),
            _ if op == o.greater => self.order(r, l, true),
            _ => {
                let (a, b) = (self.order(l, r, false), self.order(r, l, false));
                self.apply(o.and, a, b)
            }
        }
    }
}

/// Runs `f` for each number type, `rounds` times with other points.
fn with_points(seed: u64, rounds: usize, f: impl Fn(&mut Linear, &mut Point) + Send + Sync) {
    with_big_stack(|| {
        let (mut p, _) = library();
        let mut s = Steps::new(&mut p);
        let laws = Laws::new(&mut s).unwrap();
        let (rings, sums) = sums::tools(&mut s, &laws).unwrap();
        let mut theory = Linear::new(&mut s, &laws, rings, sums).unwrap();
        assert_eq!(theory.names, ["num", "int", "real"]);
        for (i, name) in theory.names.clone().into_iter().enumerate() {
            let o = Operators::new(&mut s, &laws, name);
            let (ring, digits) = (theory.rings[i].clone(), theory.sums.numerals.digits);
            let mut point = Point { s: &mut s, ring, digits, o, random: Random::new(seed + i as u64), atoms: vec![] };
            for _ in 0..rounds {
                point.move_on();
                f(&mut theory, &mut point);
            }
        }
    });
}

/// Proves the statement, and checks the theorem.
fn prove_from(theory: &mut Linear, p: &mut Point, hyps: &[Tm], conclusion: Tm) -> Thm {
    let show = |p: &Point| format!("{:?} |- {}", hyps.iter().map(|&h| p.s.show(h, 200)).collect::<Vec<_>>(), p.s.show(conclusion, 400));
    let goal = theory.read(p.s, hyps, conclusion).unwrap_or_else(|| panic!("no refutation: {}", show(p)));
    let th = theory.prove(p.s, &goal).unwrap_or_else(|e| panic!("{e}: {}", show(p)));
    assert_eq!(p.s.concl(th), conclusion, "{}", show(p));
    let hyps: Vec<Tm> = hyps.iter().map(|&h| p.s.alpha(h)).collect();
    assert!(p.s.hyps(p.s.hyps_id(th)).iter().all(|h| hyps.contains(h)), "{} from {}", p.s.show_thm(th, 400), show(p));
    th
}

/// The sum of some relations with factors, among others that do not matter.
#[test]
fn sums_of_inequalities_are_proved() {
    with_points(1, 150, |theory, p| {
        let mut hyps = vec![];
        let (mut l, mut r, mut gap, mut strict) = (p.number(), p.literal(0), 0, false);
        r = p.plus(l, r);
        for _ in 0..1 + p.below(4) {
            let (a, b, less) = p.relation();
            hyps.push(p.order(a.t, b.t, less));
            let c = 1 + p.below(3);
            let (ca, cb) = (p.times(c, a), p.times(c, b));
            (l, r) = (p.plus(l, ca), p.plus(r, cb));
            gap += c * less as i64;
            strict |= less;
        }
        // between whole numbers, each `<` makes a difference of 1
        let slack = p.below(3);
        let less = if p.whole() { gap + slack > 0 && p.random.coin() } else { strict && p.random.coin() };
        let more = p.literal(slack);
        r = p.plus(r, more);
        for _ in 0..p.below(6) {
            let depth = p.below(3) as u32;
            hyps.push(p.formula(depth));
        }
        p.random.shuffle(&mut hyps);
        let conclusion = p.order(l.t, r.t, less);
        prove_from(theory, p, &hyps, conclusion);
    });
}

#[test]
fn formulas_equal_themselves_in_other_words() {
    with_points(2, 60, |theory, p| {
        let depth = p.below(3) as u32;
        let a = p.formula(depth);
        let b = p.rephrase(a);
        let iff = p.apply(p.o.iff, a, b);
        prove_from(theory, p, &[], iff);
        prove_from(theory, p, &[a], b);
        let no = p.not(a);
        prove_from(theory, p, &[b, no], theory.language.falsity);
    });
}

/// Both parts of a disjunction give the conclusion, each with another
/// inequality.
#[test]
fn a_disjunction_that_matters_is_split() {
    with_points(3, 60, |theory, p| {
        let (x, y, z) = (p.number(), p.number(), p.number());
        let [xy, yz, xz] = [(x, y), (y, z), (x, z)].map(|(a, b)| p.order(a.t, b.t, false));
        let c = p.formula(1);
        let (first, second) = (p.apply(p.o.or, xy, c), p.not(c));
        prove_from(theory, p, &[second, first, yz], xz);
        // max(x, y) <= z
        let (a, b) = (p.apply(p.o.and, xy, yz), p.apply(p.o.and, xz, yz));
        let (l, m) = (p.not(xy), p.apply(p.o.or, a, b));
        prove_from(theory, p, &[m], xz);
        let either = p.apply(p.o.or, l, xz);
        prove_from(theory, p, &[yz], either);
    });
}

#[test]
fn what_is_false_at_the_point_has_no_proof() {
    with_points(4, 150, |theory, p| {
        let hyps: Vec<Tm> = (0..p.below(6))
            .map(|_| {
                let depth = p.below(3) as u32;
                p.formula(depth)
            })
            .collect();
        let depth = p.below(3) as u32;
        let wrong = p.formula(depth);
        let wrong = p.not(wrong);
        assert!(theory.read(p.s, &hyps, wrong).is_none());
        assert!(theory.read(p.s, &hyps, theory.language.falsity).is_none());
    });
}

/// The pass on theorems that are proved from themselves many times.
#[test]
fn a_long_winded_proof_gets_shorter() {
    with_big_stack(|| {
        let (mut p, _) = library();
        let mut s = Steps::new(&mut p);
        let laws = Laws::new(&mut s).unwrap();
        let (rings, sums) = sums::tools(&mut s, &laws).unwrap();
        let mut theory = Linear::new(&mut s, &laws, rings, sums).unwrap();
        let mut o = Outline::default();
        for i in 0..3 {
            let operators = Operators::new(&mut s, &laws, theory.names[i]);
            let (ring, digits) = (theory.rings[i].clone(), theory.sums.numerals.digits);
            let mut p = Point { s: &mut s, ring, digits, o: operators, random: Random::new(5), atoms: vec![] };
            p.move_on();
            let ((a, b, _), (c, d, _)) = (p.relation(), p.relation());
            let hyps = [p.order(a.t, b.t, false), p.order(c.t, d.t, false)];
            let (l, r) = (p.plus(a, c), p.plus(d, b));
            let conclusion = p.order(l.t, r.t, false);
            let th = prove_from(&mut theory, &mut p, &hyps, conclusion);
            let same = p.s.refl(conclusion).unwrap();
            let th = (0..3000).fold(th, |th, _| p.s.infer(Rule::EqMp, &[same, th]).unwrap());
            o.named.push((th, theory.names[i].to_string()));
        }
        drop(s);
        let mut cx = Context::new(&PASS);
        let (before, after) = run(&PASS, &mut cx, &p, &o);
        assert!(before.proof.len() - after.proof.len() >= 9000);
    });
}
