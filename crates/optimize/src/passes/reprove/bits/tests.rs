//! Tests on random words of small sizes and on equations from ciphers and
//! codecs. The recorded laws are also the proof in which the tests work,
//! because it defines the operators.

use super::normal::{step, Step};
use super::*;
use crate::outline::Outline;
use crate::pass::Context;
use crate::passes::reprove::laws::library;
use crate::passes::reprove::steps::Equation;
use crate::passes::reprove::{BITS, REPROVE};
use crate::random::Random;
use crate::testing::run;
use inspect::util::with_big_stack;
use inspect::{Rule, Ty, NO_HYPS};

/// Makes terms, and has what is needed to prove equations between them.
struct Words<'a, 'p> {
    s: &'a mut Steps<'p>,
    bits: Bits,
    random: Random,
}

/// Runs `f` on the proof of the laws.
fn with_words(f: impl FnOnce(&mut Words) + Send) {
    with_big_stack(|| {
        let (mut p, _) = library();
        let mut s = Steps::new(&mut p);
        f(&mut Words::new(&mut s));
    })
}

impl<'a, 'p> Words<'a, 'p> {
    fn new(s: &'a mut Steps<'p>) -> Self {
        s.set_sharing(true);
        let laws = Laws::new(s).unwrap();
        let numerals = Numerals::new(&laws, s).unwrap();
        let readings = Bits::readings(s, &numerals).unwrap();
        Words { bits: Bits::new(s, &laws, numerals, readings), s, random: Random::new(1) }
    }
}

impl Words<'_, '_> {
    // ---- terms ----

    fn ty(&mut self, width: u32) -> Ty {
        self.bits.rules.word_type(self.s, width).unwrap()
    }

    fn width(&self, t: Tm) -> u32 {
        self.bits.readings[0].l.width(self.s, t).unwrap()
    }

    fn var(&mut self, name: &str, width: u32) -> Tm {
        let (name, ty) = (self.s.name(name), self.ty(width));
        self.s.var(name, ty)
    }

    fn number(&mut self, n: u64) -> Tm {
        self.bits.rules.numerals.digits.numeral(self.s, n)
    }

    /// `name x y ..` as a word with this many bits.
    fn apply(&mut self, name: &str, args: &[Tm], width: u32) -> Tm {
        let mut ty = self.ty(width);
        for &x in args.iter().rev() {
            let from = self.s.type_of(x);
            ty = self.s.fun_ty(from, ty);
        }
        let name = self.s.name(name);
        let f = self.s.constant(name, ty).unwrap();
        args.iter().fold(f, |f, &x| self.s.app(f, x))
    }

    fn literal(&mut self, n: u64, width: u32) -> Tm {
        let n = self.number(n);
        self.apply("word", &[n], width)
    }

    /// `name x y` with two words of the same size
    fn both(&mut self, name: &str, x: Tm, y: Tm) -> Tm {
        let width = self.width(x);
        self.apply(name, &[x, y], width)
    }

    /// `name x n` with a number n
    fn by(&mut self, name: &str, x: Tm, n: u32) -> Tm {
        let (n, width) = (self.number(n as u64), self.width(x));
        self.apply(name, &[x, n], width)
    }

    /// `word_subword x (start,length)` as a word with `width` bits
    fn part(&mut self, x: Tm, start: u32, length: u32, width: u32) -> Tm {
        let pair = self.bits.rules.pair(self.s, start, length).unwrap();
        self.apply("word_subword", &[x, pair], width)
    }

    fn join(&mut self, high: Tm, low: Tm) -> Tm {
        let width = self.width(high) + self.width(low);
        self.apply("word_join", &[high, low], width)
    }

    /// A random word with this many bits.
    fn word(&mut self, width: u32, depth: u32) -> Tm {
        let any = |w: &mut Self, below: u32| w.random.below(below);
        if depth == 0 || any(self, 12) == 0 {
            let name = ["x", "y", "z", "w"][any(self, 4) as usize];
            return match any(self, 8) {
                0 => self.literal(0, width),
                1 => {
                    let n = self.random.bits() >> self.random.below(64);
                    self.literal(n, width)
                }
                // a mask
                2 => {
                    let (low, high) = (any(self, 10), any(self, 20));
                    self.literal((1u64 << high).wrapping_sub(1 << low) & 0xfffff, width)
                }
                _ => self.var(name, width),
            };
        }
        let next = depth - 1;
        match any(self, 13) {
            i @ 0..=2 => {
                let (x, y) = (self.word(width, next), self.word(width, next));
                self.both(["word_xor", "word_and", "word_or"][i as usize], x, y)
            }
            3 => {
                let x = self.word(width, next);
                self.apply("word_not", &[x], width)
            }
            i @ 4..=7 => {
                let (x, n) = (self.word(width, next), any(self, 2 * width + 2));
                self.by(["word_rol", "word_ror", "word_shl", "word_ushr"][i as usize - 4], x, n)
            }
            8 => {
                let of = 1 + any(self, 2 * width);
                let (start, length) = (any(self, of + 1), any(self, width + 3));
                let x = self.word(of, next);
                self.part(x, start, length, width)
            }
            9 => {
                // sometimes with more or fewer bits than both parts have
                let low = 1 + any(self, width);
                let high = (width + any(self, 3)).saturating_sub(low).max(1);
                let (x, y) = (self.word(high, next), self.word(low, next));
                self.apply("word_join", &[x, y], width)
            }
            10 => {
                let of = 1 + any(self, 2 * width);
                let x = self.word(of, next);
                self.apply("word_zx", &[x], width)
            }
            11 => {
                let of = 1 + any(self, width);
                let x = self.word(of, next);
                self.apply("word_duplicate", &[x], width)
            }
            _ => {
                let (x, n, way) = (self.word(width, next), any(self, width + 1), any(self, 4));
                self.shifts(x, n, way)
            }
        }
    }

    /// `x` rotated by `n`, from two shifts, in one of four ways.
    fn shifts(&mut self, x: Tm, n: u32, way: u32) -> Tm {
        let left = if n == 1 { self.both("word_add", x, x) } else { self.by("word_shl", x, n) };
        let right = self.by("word_ushr", x, self.width(x) - n);
        let (a, b) = if way & 1 == 0 { (left, right) } else { (right, left) };
        self.both(if way & 2 == 0 { "word_or" } else { "word_xor" }, a, b)
    }

    /// A word with the same bits as `x`, made in other ways.
    fn same(&mut self, x: Tm) -> Tm {
        let width = self.width(x);
        let shape = self.bits.readings[0].l.shape(self.s, x);
        let x = match shape {
            Shape::Xor(a, b) | Shape::And(a, b) | Shape::Or(a, b) => {
                let name = match shape {
                    Shape::Xor(..) => "word_xor",
                    Shape::And(..) => "word_and",
                    _ => "word_or",
                };
                let (a, b) = (self.same(a), self.same(b));
                match self.random.below(3) {
                    0 => self.both(name, a, b),
                    1 => self.both(name, b, a),
                    // sums and products of three
                    _ if name == "word_xor" => {
                        let c = self.var("v", width);
                        let (left, right) = (self.both(name, a, c), self.both(name, c, b));
                        self.both(name, left, right)
                    }
                    _ => {
                        let left = self.both(name, b, a);
                        self.both(name, a, left)
                    }
                }
            }
            Shape::Not(a) => {
                let a = self.same(a);
                inverted(self.s, a)
            }
            Shape::Rol(a, by) => {
                let a = self.same(a);
                self.by("word_ror", a, width - by % width)
            }
            Shape::Join(a, b) => {
                let (a, b) = (self.same(a), self.same(b));
                self.apply("word_join", &[a, b], width)
            }
            _ => x,
        };
        match self.random.below(8) {
            0 => {
                let x = inverted(self.s, x);
                inverted(self.s, x)
            }
            1 => {
                let n = self.random.below(width + 1);
                let x = self.by("word_rol", x, n);
                self.by("word_ror", x, n)
            }
            2 if width > 1 => {
                let n = 1 + self.random.below(width - 1);
                let (low, high) = (self.part(x, 0, n, n), self.part(x, n, width - n, width - n));
                self.join(high, low)
            }
            _ => x,
        }
    }

    // ---- proofs ----

    /// The theorem says `from = to`, without hypotheses.
    fn check(&mut self, e: Equation, from: Tm, to: Tm) {
        assert_eq!((e.from, e.to), (from, to), "{}\n{}", self.s.show(e.to, 600), self.s.show(to, 600));
        match e.thm {
            None => assert_eq!(from, to),
            Some(th) => assert_eq!((self.s.hyps_id(th), self.s.concl(th)), (NO_HYPS, self.s.eq(from, to))),
        }
    }

    /// The number of the reading and of the fields in which the words are
    /// equal, after a proof of it.
    fn prove(&mut self, left: Tm, right: Tm) -> Option<(usize, usize)> {
        let goal = compare(self.s, &mut self.bits.readings, left, right)?;
        let th = self.bits.prove(self.s, &goal).unwrap();
        assert_eq!((self.s.hyps_id(th), self.s.concl(th)), (NO_HYPS, self.s.eq(left, right)));
        Some((goal.reading, goal.fields.len()))
    }
}

/// `word_not x`
fn inverted(s: &mut Steps, x: Tm) -> Tm {
    let ty = s.type_of(x);
    let (ty, not) = (s.fun_ty(ty, ty), s.name("word_not"));
    let not = s.constant(not, ty).unwrap();
    s.app(not, x)
}

// ---- random words ----

/// Every field that has a normal form equals it.
#[test]
fn fields_equal_their_normal_forms() {
    with_words(|w| {
        let mut seen = [0; 2];
        for round in 0..3000 {
            let width = 1 + round % 17;
            let t = w.word(width, 1 + round % 4);
            for (reading, seen) in seen.iter_mut().enumerate() {
                let Some(fields) = w.bits.readings[reading].fields(w.s, t, t, width) else { continue };
                assert_eq!(fields.iter().map(|f| f.1).sum::<u32>(), width);
                let mut next = 0;
                for (start, width) in fields {
                    assert_eq!(start, next);
                    next += width;
                    let v = View { start, width, turn: 0 };
                    let from = w.bits.rules.field(w.s, &w.bits.readings[0].l, t, v).unwrap();
                    let Reading { l, normal, whole, prover } = &mut w.bits.readings[reading];
                    let mut all = std::mem::take(whole);
                    let mut at = Place { s: w.s, rules: &mut w.bits.rules, l, n: normal, whole };
                    let e = prover.field(&mut at, &mut all, (t, v)).unwrap();
                    let (form, ty) = (at.n.field(at.s, at.l, &mut all.scope, (t, v)).unwrap(), at.s.type_of(from));
                    let to = prover.term(&mut at, form, ty).unwrap();
                    *whole = all;
                    w.check(e, from, to);
                    *seen += 1;
                }
            }
        }
        // literals with digits make more fields
        assert!(seen[0] > 5000 && seen[1] > seen[0] + 1000, "{seen:?}");
    });
}

#[test]
fn words_with_the_same_bits_are_equal() {
    with_words(|w| {
        let (mut proved, mut fields) = (0, 0);
        for round in 0..2000 {
            let x = w.word(1 + round % 23, 2 + round % 4);
            let (x, y) = (w.same(x), w.same(x));
            if let Some((_, n)) = w.prove(x, y) {
                proved += 1;
                fields += n;
            }
        }
        assert!(proved > 1500 && fields > 2 * proved, "{proved} words with {fields} fields");
    });
}

/// Every step for every rotated field of a word, not only for those that occur
/// in a proof.
#[test]
fn steps_are_right_for_all_fields() {
    with_words(|w| {
        let mut kinds = [0; 5];
        for round in 0..400 {
            let width = 1 + round % 9;
            let t = w.word(width, 1);
            for (start, end) in (0..width).flat_map(|a| (a + 1..=width).map(move |b| (a, b))) {
                for turn in 0..end - start {
                    let v = View { start, width: end - start, turn };
                    let Bits { rules, readings } = &mut w.bits;
                    let l = &readings[round as usize % 2].l;
                    let result = step(w.s, l, t, v);
                    kinds[match result {
                        Err(Stop::Cut(at)) => {
                            assert!(0 < at && at < v.width, "{v:?} cut at {at}");
                            0
                        }
                        Err(Stop::TooLarge) => unreachable!(),
                        Ok(Step::None) => 1,
                        Ok(Step::Zero | Step::Ones) => 2,
                        Ok(Step::Field(..)) => 3,
                        Ok(_) => 4,
                    }] += 1;
                    if result.is_err() {
                        continue;
                    }
                    let from = rules.field(w.s, l, t, v).unwrap();
                    let e = rules.step(w.s, l, t, v).unwrap();
                    let to = match result.unwrap() {
                        Step::None => from,
                        Step::Field(x, view) => rules.field(w.s, l, x, view).unwrap(),
                        Step::Not(x) => {
                            let x = rules.field(w.s, l, x, v).unwrap();
                            inverted(w.s, x)
                        }
                        Step::Zero | Step::Ones => {
                            let ty = w.s.type_of(from);
                            let zero = rules.zero(w.s, ty).unwrap();
                            if result == Ok(Step::Zero) {
                                zero
                            } else {
                                inverted(w.s, zero)
                            }
                        }
                        step @ (Step::Xor(x, y) | Step::And(x, y) | Step::Or(x, y)) => {
                            let name = match step {
                                Step::Xor(..) => "word_xor",
                                Step::And(..) => "word_and",
                                _ => "word_or",
                            };
                            let (x, y) = (rules.field(w.s, l, x, v).unwrap(), rules.field(w.s, l, y, v).unwrap());
                            rules.binary(w.s, name, x, y).unwrap()
                        }
                    };
                    w.check(e, from, to);
                }
            }
        }
        assert!(kinds.iter().all(|&n| n > 300), "{kinds:?}");
    });
}

// ---- equations from programs ----

#[test]
fn rotations_are_equal_however_they_are_written() {
    with_words(|w| {
        for width in [8, 25, 32, 64] {
            let (x, y) = (w.var("x", width), w.var("y", width));
            for n in [1, 3, width / 2, width - 1] {
                let rol = w.by("word_rol", x, n);
                let ror = w.by("word_ror", x, width - n);
                assert_eq!(w.prove(rol, ror), Some((0, 1)));
                for way in 0..4 {
                    let shifts = w.shifts(x, n, way);
                    assert_eq!(w.prove(shifts, rol), Some((0, 1)), "{width} {n} {way}");
                }
                let twice = w.join(x, x);
                let part = w.part(twice, width - n, width, width);
                assert_eq!(w.prove(part, rol), Some((0, 1)));
                // two halves in another order
                let (high, low) = (w.part(x, 0, width - n, width - n), w.part(x, width - n, n, n));
                let parts = w.join(high, low);
                assert_eq!(w.prove(parts, rol), Some((0, 2)));
                // of a sum, and in two steps
                let sum = w.both("word_xor", x, y);
                let (sum, y) = (w.by("word_rol", sum, n), w.by("word_rol", y, n));
                let sums = w.both("word_xor", y, rol);
                assert_eq!(w.prove(sum, sums), Some((0, 1)));
                let again = w.by("word_rol", rol, width - n);
                assert_eq!(w.prove(again, x), Some((0, 1)));
                // by all bits and more
                let (more, all) = (w.by("word_rol", x, 3 * width + n), w.by("word_ror", x, 2 * width));
                assert_eq!((w.prove(more, rol), w.prove(all, x)), (Some((0, 1)), Some((0, 1))));
                let more = w.by("word_ror", x, width + n);
                let less = w.by("word_ror", x, n);
                assert_eq!(w.prove(more, less), Some((0, 1)));
            }
        }
    });
}

/// A step of a permutation on five words, with the words in another order and
/// with an operator that has the complement in it.
#[test]
fn sums_products_and_complements_have_one_form() {
    with_words(|w| {
        let v: Vec<Tm> = ["a", "b", "c", "d", "e"].iter().map(|x| w.var(x, 64)).collect();
        let sum = |w: &mut Words, order: &[usize]| order[1..].iter().fold(v[order[0]], |t, &i| w.both("word_xor", t, v[i]));
        let (x, y) = (sum(w, &[0, 1, 2, 3, 4]), sum(w, &[3, 0, 4, 2, 1]));
        assert_eq!(w.prove(x, y), Some((0, 1)));
        // x ^ (~b & c) = x ^ (c & ~b)
        let not = inverted(w.s, v[1]);
        let (p, q) = (w.both("word_and", not, v[2]), w.both("word_and", v[2], not));
        let (p, q) = (w.both("word_xor", x, p), w.both("word_xor", q, y));
        assert_eq!(w.prove(p, q), Some((0, 1)));
        // ~(a | b) = ~a & ~b
        let or = w.both("word_or", v[0], v[1]);
        let left = inverted(w.s, or);
        let a = inverted(w.s, v[0]);
        let right = w.both("word_and", not, a);
        assert_eq!(w.prove(left, right), Some((0, 1)));
        // not multiplied out
        let bc = w.both("word_xor", v[1], v[2]);
        let left = w.both("word_and", v[0], bc);
        let (ab, ac) = (w.both("word_and", v[0], v[1]), w.both("word_and", v[0], v[2]));
        let right = w.both("word_xor", ab, ac);
        assert_eq!(w.prove(left, right), None);
    });
}

/// Rounds of a permutation on five words, computed in two ways: with the
/// rotations at once, and with those of the last round left for the next one.
/// The second way works on pairs of words. The normal forms grow by a factor in
/// each round, the proofs by a number of steps.
#[test]
fn proofs_of_deep_words_are_short() {
    const TURNS: [u32; 5] = [5, 0, 13, 27, 40];
    with_words(|w| {
        let mut words: Vec<Tm> = (0..5).map(|i| w.var(&format!("s{i}"), 64)).collect();
        // each with the rotation that is still missing
        let mut late: Vec<(Tm, u32)> = words.iter().map(|&x| (x, 0)).collect();
        let mut length = vec![];
        for _ in 0..5 {
            words = (0..5)
                .map(|i| {
                    let sum = w.both("word_xor", words[(i + 1) % 5], words[(i + 2) % 5]);
                    let sum = w.both("word_xor", sum, words[i]);
                    let not = inverted(w.s, words[(i + 3) % 5]);
                    let product = w.both("word_and", not, words[(i + 4) % 5]);
                    let x = w.both("word_xor", sum, product);
                    w.by("word_rol", x, TURNS[i])
                })
                .collect();
            late = (0..5)
                .map(|i| {
                    let mut now = |i: usize| match late[i % 5] {
                        (x, 0) => x,
                        (x, by) => w.by("word_ror", x, 64 - by),
                    };
                    let [a, b, c, d, e] = [0, 1, 2, 3, 4].map(|k| now(i + k));
                    let (not, twice) = (inverted(w.s, d), w.join(e, a));
                    let product = w.both("word_and", e, not);
                    let sums = w.join(product, b);
                    let sums = w.both("word_xor", twice, sums);
                    let (high, low) = (w.part(sums, 64, 64, 64), w.part(sums, 0, 64, 64));
                    // the high part is e ^ (e & ~d), so take e away again
                    let high = w.both("word_xor", high, e);
                    let x = w.both("word_xor", low, high);
                    (w.both("word_xor", c, x), TURNS[i])
                })
                .collect();
            let (x, by) = late[0];
            let y = w.by("word_rol", x, by);
            let before = w.s.len();
            assert_eq!(w.prove(words[0], y), Some((0, 1)));
            length.push(w.s.len() - before);
        }
        assert!(length[4] < 2 * length[3] && length[4] < 3000, "{length:?}");
    });
}

/// Bytes of a word in reverse order, by masks and by fields.
#[test]
fn masks_make_fields() {
    with_words(|w| {
        let x = w.var("x", 32);
        let mask = w.literal(0x00ff00ff, 32);
        let low = w.both("word_and", x, mask);
        let left = w.by("word_shl", low, 8);
        let right = w.by("word_ushr", x, 8);
        let right = w.both("word_and", mask, right);
        let swapped = w.both("word_or", left, right);
        let halves = w.by("word_rol", swapped, 16);
        let bytes: Vec<Tm> = (0..4).map(|i| w.part(x, 8 * i, 8, 8)).collect();
        let (a, b) = (w.join(bytes[0], bytes[1]), w.join(bytes[2], bytes[3]));
        let reversed = w.join(a, b);
        assert_eq!(w.prove(halves, reversed), Some((1, 4)));
        // the mask need not be cut
        let y = w.var("y", 32);
        let (p, q) = (w.both("word_xor", y, low), w.both("word_and", mask, x));
        let q = w.both("word_xor", q, y);
        assert_eq!(w.prove(p, q), Some((0, 1)));
        // a word from its bits, and one that has all of them
        let zx = w.part(x, 4, 12, 12);
        let zx = w.apply("word_zx", &[zx], 32);
        let (shifted, mask) = (w.by("word_ushr", x, 4), w.literal(0xfff, 32));
        let masked = w.both("word_and", shifted, mask);
        assert_eq!(w.prove(masked, zx), Some((1, 2)));
        let ones = w.literal(0xffff_ffff, 32);
        let same = w.both("word_and", ones, x);
        assert_eq!(w.prove(same, x), Some((1, 1)));
    });
}

#[test]
fn different_words_are_turned_down() {
    with_words(|w| {
        let (x, y) = (w.var("x", 64), w.var("y", 64));
        let pairs = [
            (w.by("word_rol", x, 1), w.by("word_shl", x, 1)),
            (w.by("word_rol", x, 1), w.by("word_ror", x, 1)),
            (w.both("word_xor", x, y), w.both("word_or", x, y)),
            (w.both("word_add", x, y), w.both("word_add", y, x)),
            (w.literal(3, 64), w.literal(5, 64)),
            (x, y),
        ];
        for (a, b) in pairs {
            assert_eq!(w.prove(a, b), None);
        }
    });
}

// ---- the pass ----

/// The pass finds a proof that goes in circles, and makes a shorter one from
/// laws that this proof has.
#[test]
fn the_pass_replaces_a_long_proof() {
    with_big_stack(|| {
        let (mut p, laws) = library();
        let mut named = laws.named;
        {
            let mut s = Steps::new(&mut p);
            let mut w = Words::new(&mut s);
            let x = w.var("x", 64);
            let (left, right) = (w.shifts(x, 7, 0), w.by("word_ror", x, 57));
            let goal = compare(w.s, &mut w.bits.readings, left, right).unwrap();
            let mut th = w.bits.prove(w.s, &goal).unwrap();
            let same = s.refl(s.concl(th)).unwrap();
            for _ in 0..1000 {
                th = s.infer(Rule::EqMp, &[same, th]).unwrap();
            }
            named.push((th, "rotated".into()));
        }
        let o = Outline { named, ..Outline::default() };
        for pass in [&BITS, &REPROVE] {
            let mut cx = Context::new(pass);
            let (_, new) = run(pass, &mut cx, &p, &o);
            assert!(cx.counts.0.get(Bits::PROVED).is_some_and(|&n| n > 0));
            assert!(new.proof.len() + 990 < p.len());
        }
    });
}
