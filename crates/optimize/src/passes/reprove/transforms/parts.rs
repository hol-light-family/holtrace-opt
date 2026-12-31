//! The parts of a nested form as sums of powers.
//!
//! For a series `isum (0..2^k - 1) (\i. h i * (c * z pow i))`, the summands
//! whose index has the lowest binary digits b0, b1, .. are the ones of the
//! function `(h o BIT b0) o BIT b1 ..`. A single summand is this function at
//! `_0`, with all k digits. A sum or difference of two parts is a part if their
//! digits differ in the last place only. Then the coefficients c of its even
//! and d of its odd summands give the ratio z = d / c, and z * z must be the
//! ratio of both parts.
//!
//! Each kind of node, with its signs and factors, has one derived rule over
//! variables. For the numbers in it there is a special case of the rule, which
//! all nodes with these numbers share: the same step for other summands. So a
//! node needs one INST and one cut for each of its two parts.

use super::constants::{Constants, Rules};
use super::numbers::{beta, combine};
use super::series::{Reading, Series};
use crate::passes::reprove::congruence::facts::Facts;
use crate::passes::reprove::congruence::language::{app, binary};
use crate::passes::reprove::congruence::sides::{Side, Step};
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Result, Term, Thm, Tm, Ty};
use std::rc::Rc;

/// The summands of a series whose index has some given lowest digits.
#[derive(Clone, Copy)]
struct Part {
    /// the digits, and how many they are
    index: u32,
    given: u32,
    /// The part has 2^free summands.
    free: u32,
    first: u64,
    ratio: u64,
    /// `t == isum (0..2^free - 1) (\i. g i * (first * ratio pow i))`, or for a
    /// single summand `g _0 = t`, where g is h with the digits given
    thm: Thm,
}

/// What is known about the summands of the series with the same function.
struct Points {
    h: Tm,
    digits: u32,
    /// the index of each summand
    index: FastMap<Tm, u32>,
    /// `BIT .. (BIT .. _0) = j |- ((h o BIT ..) o BIT ..) _0 = h j`, with
    /// variables for the digits
    rule: Thm,
    place: Vec<Tm>,
    j: Tm,
    parts: FastMap<Tm, Part>,
}

/// A sum or difference of two parts, or one part with factors.
#[derive(Clone, PartialEq, Eq, Hash)]
struct NodeKey {
    /// for each part its signs and factors
    steps: Vec<Vec<Step>>,
    /// Are the parts single summands?
    single: bool,
    /// Is the part with the odd indices the first one?
    odd_first: bool,
    minus: bool,
}

/// A rule over variables for a kind of node.
struct NodeRule {
    thm: Thm,
    sides: Vec<SideVars>,
}

/// The variables of a rule for one part: the part, the factors, the first
/// coefficient of the part before and after the multiplication.
#[derive(Clone)]
struct SideVars {
    core: Tm,
    factors: Vec<Tm>,
    before: Tm,
    after: Tm,
}

/// A rule with numbers for the coefficients.
#[derive(Clone, Copy)]
struct Special {
    thm: Thm,
    first: u64,
    ratio: u64,
}

/// Kind of node, factors, first coefficient of each part, their ratio, and the
/// digits that are free in the parts.
type SpecialKey = (NodeKey, Vec<Tm>, Vec<u64>, u64, u32);

pub struct Parts {
    pub facts: Facts,
    pub(super) rules: Rules,
    pub(super) c: Constants,
    pub(super) series: FastMap<Tm, Rc<Series>>,
    points: Vec<Points>,
    places: FastMap<(Tm, u32), usize>,
    node_rules: FastMap<NodeKey, Rc<NodeRule>>,
    special: FastMap<SpecialKey, Special>,
    raw: FastMap<(u32, u32), Equation>,
    /// how many parts have a proof
    pub count: usize,
}

impl Parts {
    pub fn new(facts: Facts, rules: Rules, c: Constants) -> Parts {
        Parts {
            facts,
            rules,
            c,
            series: FastMap::default(),
            points: vec![],
            places: FastMap::default(),
            node_rules: FastMap::default(),
            special: FastMap::default(),
            raw: FastMap::default(),
            count: 0,
        }
    }

    // ---- variables and rules ----

    fn var(&self, s: &mut Steps, name: &str, ty: Ty) -> Tm {
        let name = s.name(name);
        s.var(name, ty)
    }
    pub(super) fn int_var(&self, s: &mut Steps, name: &str) -> Tm {
        self.var(s, name, self.facts.l.int)
    }
    pub(super) fn num_var(&self, s: &mut Steps, name: &str) -> Tm {
        self.var(s, name, self.c.num)
    }
    pub(super) fn fun_var(&self, s: &mut Steps, name: &str) -> Tm {
        self.var(s, name, self.c.int_fun)
    }
    pub(super) fn bool_var(&self, s: &mut Steps, name: &str) -> Tm {
        self.var(s, name, s.bool_ty)
    }

    /// A law about integers modulo the modulus.
    pub(super) fn rule(&self, s: &mut Steps, name: &str, pairs: &[(&str, Tm)], premises: &[Thm]) -> Result<Thm> {
        let mut v: Vec<(Tm, Tm)> = pairs.iter().map(|&(x, t)| (self.int_var(s, x), t)).collect();
        v.push((self.int_var(s, "n"), self.facts.modulus));
        s.use_rule(self.rules.get(name), &v, premises)
    }

    /// From p ==> q and p: q.
    pub(super) fn modus_ponens(&self, s: &mut Steps, rule: Thm, premise: Thm) -> Result<Thm> {
        const FORM: &str = "not an implication";
        let (t, right) = app(s, s.concl(rule)).ok_or(FORM)?;
        let (_, left) = app(s, t).ok_or(FORM)?;
        let (p, q) = (self.bool_var(s, "p"), self.bool_var(s, "q"));
        s.use_rule(self.rules.get("B_IMP_2"), &[(p, left), (q, right)], &[rule, premise])
    }

    /// `isum (0..NUMERAL k) (\i. g i * (c * z pow i))`
    fn sum(&self, s: &mut Steps, k: Tm, g: Tm, c: Tm, z: Tm) -> Tm {
        let (l, i) = (self.facts.l, self.c.index);
        let zero = l.digits.numeral(s, 0);
        let last = s.app(l.digits.numeral, k);
        let range = l.binary(s, self.c.range, zero, last);
        let power = l.binary(s, l.pow, z, i);
        let weight = l.binary(s, l.mul, c, power);
        let summand = s.app(g, i);
        let body = l.binary(s, l.mul, summand, weight);
        let function = s.abs(i, body);
        l.binary(s, self.c.sum, range, function)
    }

    // ---- single summands ----

    /// `(h o BIT b0) o BIT b1 ..` for the lowest digits of `index`.
    fn function(&self, s: &mut Steps, h: Tm, index: u32, given: u32) -> Tm {
        let digits = self.facts.l.digits;
        (0..given).fold(h, |f, i| self.c.compose(s, f, if index >> i & 1 == 1 { digits.bit1 } else { digits.bit0 }))
    }

    /// `BIT b0 (BIT b1 .. _0) = NUMERAL ..` for so many digits, where the first
    /// term may have zeros that the numeral does not have.
    fn number(&mut self, s: &mut Steps, index: u32, digits: u32) -> Result<Equation> {
        let e = self.raw(s, index, digits)?;
        let n = self.num_var(s, "n");
        let th = s.use_rule(self.rules.get("D_NUMERAL"), &[(n, e.to)], &[])?;
        let f = s.equation(th)?;
        s.trans(e, f)
    }

    fn raw(&mut self, s: &mut Steps, index: u32, digits: u32) -> Result<Equation> {
        let d = self.facts.l.digits;
        if digits == 0 {
            return Ok(Equation::same(d.zero));
        }
        if let Some(&e) = self.raw.get(&(index, digits)) {
            return Ok(e);
        }
        let rest = self.raw(s, index >> 1, digits - 1)?;
        let mut e = combine(s, Equation::same(if index & 1 == 1 { d.bit1 } else { d.bit0 }), rest)?;
        if index == 0 {
            let zero = s.equation(self.rules.get("D_ZERO"))?;
            e = s.trans(e, zero)?;
        }
        self.raw.insert((index, digits), e);
        Ok(e)
    }

    /// The summands of the series with the function h.
    fn points(&mut self, s: &mut Steps, x: &mut Reading, h: Tm, digits: u32) -> Result<usize> {
        if let Some(&i) = self.places.get(&(h, digits)) {
            return Ok(i);
        }
        let shared = s.set_sharing(true);
        let points = self.new_points(s, x, h, digits);
        s.set_sharing(shared);
        self.points.push(points?);
        self.places.insert((h, digits), self.points.len() - 1);
        Ok(self.points.len() - 1)
    }

    fn new_points(&mut self, s: &mut Steps, x: &mut Reading, h: Tm, digits: u32) -> Result<Points> {
        let Term::Abs { var: j, body } = s.term(h) else { return Err("not a function".into()) };
        let mut index = FastMap::default();
        for i in 0..1u32 << digits {
            let v = self.facts.l.digits.numeral(s, i as u64);
            let t = s.subst(&[(j, v)], body);
            let e = x.numbers.normal(s, &mut self.facts.numerals, t)?;
            if index.insert(e.to, i).is_some() {
                return Err("equal summands".into());
            }
        }
        let place: Vec<Tm> = (0..digits).map(|i| self.var(s, &format!("f{i}"), self.c.num_fun)).collect();
        let rule = self.derive_point_rule(s, x, h, j, &place)?;
        Ok(Points { h, digits, index, rule, place, j, parts: FastMap::default() })
    }

    fn derive_point_rule(&mut self, s: &mut Steps, x: &mut Reading, h: Tm, j: Tm, place: &[Tm]) -> Result<Thm> {
        let zero = self.facts.l.digits.zero;
        let f = place.iter().fold(h, |f, &g| self.c.compose(s, f, g));
        let t = s.app(f, zero);
        let mut e = Equation::same(t);
        for _ in place {
            let next = x.numbers.apply(s, e.to)?.ok_or("no composition")?;
            e = s.trans(e, next)?;
        }
        let (_, number) = app(s, e.to).ok_or("no summand")?;
        let given = s.assume_eq(number, j)?;
        let given = combine(s, Equation::same(h), given)?;
        let value = beta(s, h)?;
        let e = s.chain(&[e, given, value])?;
        e.thm.ok_or("no theorem".into())
    }

    fn point(&mut self, s: &mut Steps, x: &mut Reading, at: usize, index: u32) -> Result<Part> {
        let digits = self.points[at].digits;
        let e = self.number(s, index, digits)?;
        let (p, d) = (&self.points[at], self.facts.l.digits);
        let mut pairs: Vec<(Tm, Tm)> =
            p.place.iter().enumerate().map(|(i, &f)| (f, if index >> i & 1 == 1 { d.bit1 } else { d.bit0 })).collect();
        pairs.push((p.j, e.to));
        let th = s.use_rule(p.rule, &pairs, &[e.thm.ok_or("no theorem")?])?;
        let e = s.equation(th)?;
        let f = x.numbers.normal(s, &mut self.facts.numerals, e.to)?;
        let thm = s.trans(e, f)?.thm.ok_or("no theorem")?;
        Ok(Part { index, given: digits, free: 0, first: 1, ratio: 1, thm })
    }

    // ---- parts ----

    /// `t == series`, for the sum in the series.
    pub fn whole(&mut self, s: &mut Steps, x: &mut Reading, series: &Series, t: Tm) -> Result<Thm> {
        if s.tree_size(t) >> series.digits == 0 {
            return Err("too few summands".into());
        }
        let at = self.points(s, x, series.h, series.digits)?;
        let p = self.part(s, x, at, t)?;
        if p.given > 0 || p.free == 0 || (p.first, p.ratio) != (series.first, series.ratio) {
            return Err("another sum".into());
        }
        Ok(p.thm)
    }

    fn part(&mut self, s: &mut Steps, x: &mut Reading, at: usize, t: Tm) -> Result<Part> {
        if let Some(&p) = self.points[at].parts.get(&t) {
            return Ok(p);
        }
        let p = self.new_part(s, x, at, t)?;
        self.points[at].parts.insert(t, p);
        self.count += 1;
        Ok(p)
    }

    fn new_part(&mut self, s: &mut Steps, x: &mut Reading, at: usize, t: Tm) -> Result<Part> {
        if let Some(&index) = self.points[at].index.get(&t) {
            let shared = s.set_sharing(true);
            let p = self.point(s, x, at, index);
            s.set_sharing(shared);
            return p;
        }
        let l = self.facts.l;
        if let Some(u) = x.r.remainder(s, t) {
            let p = self.part(s, x, at, u)?;
            if p.free == 0 {
                return Err("the remainder of a summand".into());
            }
            let (_, to) = self.facts.ends(s, p.thm)?;
            let thm = self.facts.law(s, "C_REMC", &[("x", u), ("c", to)], &[p.thm])?;
            return Ok(Part { thm, ..p });
        }
        let atoms = &self.points[at].index;
        let mut side = |t: Tm| self.facts.side(s, x.r, x.named, t, |_, t| atoms.contains_key(&t));
        let (sides, minus) = if let Some((u, v)) = binary(s, l.add, t) {
            (vec![side(u), side(v)], false)
        } else if let Some((u, v)) = binary(s, l.sub, t) {
            let (a, mut b) = (side(u), side(v));
            b.steps.insert(0, Step::Neg);
            (vec![a, b], true)
        } else {
            let a = side(t);
            if a.core == t {
                return Err("another term".into());
            }
            (vec![a], false)
        };
        self.node(s, x, at, &sides, minus)
    }

    /// The part `sides[0] + sides[1]`, or a difference, or `sides[0]`.
    fn node(&mut self, s: &mut Steps, x: &mut Reading, at: usize, sides: &[Side], minus: bool) -> Result<Part> {
        let parts = sides.iter().map(|side| self.part(s, x, at, side.core)).collect::<Result<Vec<Part>>>()?;
        let p = parts[0];
        // the last digit that is given
        let mut last = 0;
        if let Some(q) = parts.get(1) {
            last = 1 << p.given.checked_sub(1).ok_or("too many summands")?;
            if (p.given, p.ratio) != (q.given, q.ratio) || p.index ^ q.index != last {
                return Err("parts that do not fit".into());
            }
        } else if p.free == 0 {
            return Err("a single summand".into());
        }
        let key = NodeKey {
            steps: sides.iter().map(|side| side.steps.clone()).collect(),
            single: p.free == 0,
            odd_first: p.index & last != 0,
            minus,
        };
        let special = self.special(s, x, key, sides, &parts)?;
        let index = p.index & !last;
        let (given, free) = if last == 0 { (p.given, p.free) } else { (p.given - 1, p.free + 1) };
        let g = self.function(s, self.points[at].h, index, given);
        let mut pairs = vec![(self.fun_var(s, "g"), g)];
        for (i, side) in sides.iter().enumerate() {
            pairs.push((self.int_var(s, &format!("a{i}")), side.core));
        }
        let premises: Vec<Thm> = parts.iter().map(|p| p.thm).collect();
        let thm = s.use_rule(special.thm, &pairs, &premises)?;
        Ok(Part { index, given, free, first: special.first, ratio: special.ratio, thm })
    }

    /// The rule for a node with the numbers in it.
    fn special(&mut self, s: &mut Steps, x: &mut Reading, key: NodeKey, sides: &[Side], parts: &[Part]) -> Result<Special> {
        let factors = sides.iter().flat_map(|side| side.factors.iter().copied()).collect();
        let first: Vec<u64> = parts.iter().map(|p| p.first).collect();
        let key: SpecialKey = (key, factors, first, parts[0].ratio, parts[0].free);
        if let Some(&r) = self.special.get(&key) {
            return Ok(r);
        }
        let shared = s.set_sharing(true);
        let r = self.new_special(s, x, &key, sides, parts);
        s.set_sharing(shared);
        self.special.insert(key, r.clone()?);
        r
    }

    fn new_special(&mut self, s: &mut Steps, x: &mut Reading, key: &SpecialKey, sides: &[Side], parts: &[Part]) -> Result<Special> {
        let l = self.facts.l;
        let rule = self.node_rule(s, &key.0)?;
        let (mut pairs, mut premises, mut after) = (vec![], vec![], vec![]);
        for ((side, p), v) in sides.iter().zip(parts).zip(&rule.sides) {
            pairs.extend(v.factors.iter().copied().zip(side.factors.iter().copied()));
            let mut c = p.first;
            if !key.0.single {
                pairs.push((v.before, l.make_literal(s, c)));
            }
            if !side.steps.is_empty() {
                let factor = self.facts.factor(s, side);
                let th = if key.0.single {
                    c = x.r.scalar(s, x.named, factor).ok_or("not a literal")?;
                    self.facts.scalar(s, x.r, x.named, factor)?
                } else {
                    let (d, th) = self.scaled(s, x, factor, c)?;
                    c = d;
                    th
                };
                premises.push(th);
                pairs.push((v.after, l.make_literal(s, c)));
            }
            after.push(c);
        }
        let mut special = Special { thm: rule.thm, first: after[0], ratio: parts[0].ratio };
        if let [a, b] = after[..] {
            let (even, odd) = if key.0.odd_first { (b, a) } else { (a, b) };
            let z = x.r.times(odd, inverse(even, x.r.n).ok_or("no inverse")?);
            premises.push(self.facts.product(s, even, z)?.1);
            pairs.push((self.int_var(s, "z"), l.make_literal(s, z)));
            if !key.0.single {
                let (y, th) = self.facts.product(s, z, z)?;
                if y != parts[0].ratio {
                    return Err("other ratios".into());
                }
                premises.push(th);
            }
            special = Special { first: even, ratio: z, ..special };
        }
        if !key.0.single {
            pairs.push((self.int_var(s, "y"), l.make_literal(s, parts[0].ratio)));
            pairs.push((self.num_var(s, "k"), l.number(s, (1 << parts[0].free) - 1)));
        }
        special.thm = s.use_rule(rule.thm, &pairs, &premises)?;
        Ok(special)
    }

    /// `factor * &p == &d`, and d.
    fn scaled(&mut self, s: &mut Steps, x: &mut Reading, factor: Tm, p: u64) -> Result<(u64, Thm)> {
        let l = self.facts.l;
        let f = x.r.scalar(s, x.named, factor).ok_or("not a literal")?;
        let (d, th) = self.facts.product(s, f, p)?;
        let (ft, pt, dt) = (l.make_literal(s, f), l.make_literal(s, p), l.make_literal(s, d));
        if ft == factor {
            return Ok((d, th));
        }
        let e = self.facts.scalar(s, x.r, x.named, factor)?;
        let same = self.facts.law(s, "C_REFL", &[("x", pt)], &[])?;
        let th = self.facts.law(s, "C_PROD", &[("a", factor), ("x", ft), ("b", pt), ("y", pt), ("z", dt)], &[e, same, th])?;
        Ok((d, th))
    }

    // ---- rules for nodes ----

    fn node_rule(&mut self, s: &mut Steps, key: &NodeKey) -> Result<Rc<NodeRule>> {
        if let Some(r) = self.node_rules.get(key) {
            return Ok(r.clone());
        }
        let shared = s.set_sharing(true);
        let r = self.derive_node_rule(s, key);
        s.set_sharing(shared);
        let r = Rc::new(r?);
        self.node_rules.insert(key.clone(), r.clone());
        Ok(r)
    }

    fn derive_node_rule(&mut self, s: &mut Steps, key: &NodeKey) -> Result<NodeRule> {
        let (l, d) = (self.facts.l, self.facts.l.digits);
        let g = self.fun_var(s, "g");
        let (mut sides, mut thms) = (vec![], vec![]);
        for (i, steps) in key.steps.iter().enumerate() {
            // g o BIT0 for the part with the even indices
            let function = match key.steps.len() {
                1 => g,
                _ => self.c.compose(s, g, if (i == 1) != key.odd_first { d.bit1 } else { d.bit0 }),
            };
            let (th, v) = self.derive_side(s, i, steps, key.single, function)?;
            sides.push(v);
            thms.push(th);
        }
        if key.steps.len() == 1 {
            return Ok(NodeRule { thm: thms[0], sides });
        }
        let (even, odd) = if key.odd_first { (1, 0) } else { (0, 1) };
        let ((a, from_a), (b, from_b)) = (self.facts.ends(s, thms[even])?, self.facts.ends(s, thms[odd])?);
        let (c, dd, z) = (sides[even].after, sides[odd].after, self.int_var(s, "z"));
        let mut th = if key.single {
            // a == x * c and b == y * d
            let (x, y) = (sides[even].core, sides[odd].core);
            let sum = self.facts.law(s, "C_ADD", &[("a", a), ("c", from_a), ("b", b), ("d", from_b)], &[thms[even], thms[odd]])?;
            let mut pairs = [("a", x), ("b", y), ("c", c), ("d", dd), ("z", z)].map(|(v, t)| (self.int_var(s, v), t)).to_vec();
            pairs.extend([(self.int_var(s, "n"), self.facts.modulus), (self.fun_var(s, "g"), g)]);
            let pair = s.use_rule(self.rules.get("S_PAIR"), &pairs, &[])?;
            let (mid, to) = self.facts.ends(s, pair)?;
            let (from, _) = self.facts.ends(s, sum)?;
            self.facts.law(s, "C_TRANS", &[("x", from), ("y", mid), ("z", to)], &[sum, pair])?
        } else {
            let y = self.int_var(s, "y");
            let mut pairs = [("a", a), ("b", b), ("c", c), ("d", dd), ("z", z), ("y", y)].map(|(v, t)| (self.int_var(s, v), t)).to_vec();
            pairs.extend([(self.int_var(s, "n"), self.facts.modulus), (self.fun_var(s, "g"), g)]);
            let node = s.use_rule(self.rules.get("S_NODE"), &pairs, &[])?;
            let node = self.modus_ponens(s, node, thms[even])?;
            self.modus_ponens(s, node, thms[odd])?
        };
        let (_, to) = self.facts.ends(s, th)?;
        if key.odd_first {
            // b + a = a + b
            let e = self.facts.law(s, "A_COMM", &[("x", b), ("y", a)], &[])?;
            let sum = l.binary(s, l.add, a, b);
            th = self.facts.rewrite_left(s, e, sum, to, th)?;
        }
        if key.minus {
            // x - y = x + --y
            let (from, _) = self.facts.ends(s, th)?;
            let (x, y) = binary(s, l.add, from).ok_or("no sum")?;
            let (_, y) = app(s, y).ok_or("no difference")?;
            let e = self.facts.law(s, "E_SUB", &[("x", x), ("y", y)], &[])?;
            th = self.facts.rewrite_left(s, e, from, to, th)?;
        }
        Ok(NodeRule { thm: th, sides })
    }

    /// What a part with its signs and factors is congruent to, for a part that
    /// is a variable: a series with the function g, or `core * after`.
    fn derive_side(&mut self, s: &mut Steps, i: usize, steps: &[Step], single: bool, g: Tm) -> Result<(Thm, SideVars)> {
        let l = self.facts.l;
        let core = self.int_var(s, &format!("a{i}"));
        let factors: Vec<Tm> =
            steps.iter().enumerate().filter(|(_, step)| **step != Step::Neg).map(|(j, _)| self.int_var(s, &format!("s{i}_{j}"))).collect();
        let before = self.int_var(s, &format!("b{i}"));
        let mut after = self.int_var(s, &format!("c{i}"));
        let (k, y) = (self.num_var(s, "k"), self.int_var(s, "y"));
        let base = if single {
            None
        } else {
            let sum = self.sum(s, k, g, before, y);
            Some(self.facts.assume_congruence(s, core, sum)?)
        };
        if steps.is_empty() {
            let th = match base {
                Some(th) => {
                    after = before;
                    th
                }
                None => {
                    after = l.make_literal(s, 1);
                    self.facts.law(s, "C_VAR1", &[("x", core)], &[])?
                }
            };
            return Ok((th, SideVars { core, factors, before, after }));
        }
        // steps(core) = factor * core
        let side = Side { steps: steps.to_vec(), factors: factors.clone(), core };
        let (eq, factor) = self.facts.derive_factor(s, &side)?;
        let mut th = match base {
            None => {
                let given = self.facts.assume_congruence(s, factor, after)?;
                self.facts.law(s, "C_VAR", &[("s", factor), ("z", after), ("x", core)], &[given])?
            }
            Some(base) => {
                let product = l.binary(s, l.mul, factor, before);
                let given = self.facts.assume_congruence(s, product, after)?;
                let mut pairs =
                    [("s", factor), ("b", core), ("c", before), ("d", after), ("z", y)].map(|(v, t)| (self.int_var(s, v), t)).to_vec();
                pairs.extend([(self.int_var(s, "n"), self.facts.modulus), (self.fun_var(s, "g"), g)]);
                let scale = s.use_rule(self.rules.get("S_SCALE"), &pairs, &[given])?;
                self.modus_ponens(s, scale, base)?
            }
        };
        if let Some(eq) = eq.thm {
            let (from, to) = self.facts.ends(s, th)?;
            th = self.facts.rewrite_left(s, eq, from, to, th)?;
        }
        Ok((th, SideVars { core, factors, before, after }))
    }
}

/// a^-1 modulo n.
fn inverse(a: u64, n: u64) -> Option<u64> {
    let (mut r, mut x) = ((n as i128, a as i128 % n as i128), (0i128, 1i128));
    while r.1 != 0 {
        let q = r.0 / r.1;
        r = (r.1, r.0 - q * r.1);
        x = (x.1, x.0 - q * x.1);
    }
    (r.0 == 1).then(|| x.0.rem_euclid(n as i128) as u64)
}
