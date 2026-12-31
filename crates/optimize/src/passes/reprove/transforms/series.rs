//! Sums of powers from a definition.
//!
//! `isum (0..k) (\j. a j * w j)` becomes `isum (0..k) (\i. h i * (c * z pow i))`
//! if modulo n the weight `w j` is a number times powers of the known base with
//! exponents that are linear in j. In h, closed numbers are evaluated, so that
//! equal functions become the same term.

use super::constants::Constants;
use super::numbers::{beta, Numbers};
use super::parts::Parts;
use crate::passes::reprove::congruence::forms::Named;
use crate::passes::reprove::congruence::language::{app, binary, Language, Reader};
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::{Result, Rule, Term, Terms, Thm, Tm};
use std::rc::Rc;

/// The parts of a term `isum (0..last) (\j. body)`, or of its remainder.
pub struct Sum {
    /// There are 2^digits summands.
    pub digits: u32,
    /// the digits of the last index, without `NUMERAL`
    pub last: Tm,
    pub function: Tm,
    pub body: Tm,
    /// n of `isum .. rem n`
    pub modulus: Option<Tm>,
}

/// None if `t` is no sum, or if the number of its summands is no power of 2.
pub fn read_sum(k: &Terms, l: &Language, c: &Constants, t: Tm) -> Option<Sum> {
    let (t, modulus) = match binary(k, l.rem, t) {
        Some((t, n)) => (t, Some(n)),
        None => (t, None),
    };
    let (range, function) = binary(k, c.sum, t)?;
    let (first, last) = binary(k, c.range, range)?;
    let n = l.digits.small_value(k, last)? + 1;
    let Term::Abs { body, .. } = k.term(function) else { return None };
    if l.digits.small_value(k, first)? != 0 || !n.is_power_of_two() || n < 4 {
        return None;
    }
    Some(Sum { digits: n.trailing_zeros(), last: l.digits.of_numeral(k, last)?, function, body, modulus })
}

impl Sum {
    /// The literals of which the body has powers.
    pub fn bases(&self, k: &Terms, l: &Language) -> Vec<u64> {
        let (mut todo, mut out) = (vec![self.body], vec![]);
        while let Some(t) = todo.pop() {
            if let Some((b, _)) = binary(k, l.pow, t) {
                out.extend(l.literal(k, b));
            }
            if let Some((f, x)) = app(k, t) {
                todo.extend([f, x]);
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// A sum in the form of the laws.
pub struct Series {
    /// `\j. a`
    pub h: Tm,
    pub digits: u32,
    pub first: u64,
    pub ratio: u64,
    /// `t == isum (0..last) (\i. h i * (&first * &ratio pow i))` for the term t
    /// that was read
    pub thm: Thm,
}

/// `t == &first * &ratio pow j`
struct Weight {
    first: u64,
    ratio: u64,
    thm: Thm,
}

/// `t = first + ratio * j`, with numerals
struct Line {
    first: Tm,
    ratio: Tm,
    thm: Thm,
}

/// What all steps of a proof need.
pub struct Reading<'a> {
    pub r: &'a mut Reader,
    pub named: &'a Named,
    pub numbers: &'a mut Numbers,
}

impl Parts {
    /// The series for a sum, or for a remainder of one.
    pub fn series(&mut self, s: &mut Steps, x: &mut Reading, t: Tm) -> Result<Rc<Series>> {
        if let Some(x) = self.series.get(&t) {
            return Ok(x.clone());
        }
        let new = Rc::new(self.new_series(s, x, t)?);
        self.series.insert(t, new.clone());
        Ok(new)
    }

    fn new_series(&mut self, s: &mut Steps, x: &mut Reading, t: Tm) -> Result<Series> {
        let l = self.facts.l;
        let sum = read_sum(s, &l, &self.c, t).ok_or("not a sum")?;
        let Term::Abs { var: j, .. } = s.term(sum.function) else { return Err("not a function".into()) };
        let (a, b) = binary(s, l.mul, sum.body).ok_or("no weight")?;
        // which factor is the weight?
        let (atom, w, weight) = match self.weight(s, x, b, j) {
            Ok(weight) => (a, b, weight),
            Err(e) => (b, a, self.weight(s, x, a, j).map_err(|_| e)?),
        };
        // (\j. a * w) j = a' * w, with a' in normal form
        let a = x.numbers.normal(s, &mut self.facts.numerals, atom)?;
        let h = s.abs(j, a.to);
        let (law, e) =
            if w == b { ("W_TERM", s.binary(l.mul, a, Equation::same(w))?) } else { ("W_RTERM", s.binary(l.mul, Equation::same(w), a)?) };
        let f = beta(s, sum.function)?;
        let f = s.trans(f, e)?;
        let g = beta(s, h)?;
        let (_, power) = self.facts.ends(s, weight.thm)?;
        let pairs = [("f", f.from), ("x", a.to), ("v", w), ("g", g.from), ("w", power)];
        let premises = [f.thm, g.thm, Some(weight.thm)].into_iter().flatten().collect::<Vec<_>>();
        let th = self.rule(s, law, &pairs, &premises)?;
        // for all j, as an equation between functions
        let (p, holds) = (self.bool_var(s, "p"), s.concl(th));
        let th = s.use_rule(self.rules.get("B_EQ_TRUE"), &[(p, holds)], &[th])?;
        let th = s.infer(Rule::Abs, &[j, th])?;
        let (c, z) = (l.make_literal(s, weight.first), l.make_literal(s, weight.ratio));
        let (n, k) = (self.facts.modulus, self.num_var(s, "k"));
        let (fv, gv) = (self.fun_var(s, "f"), self.fun_var(s, "g"));
        let [cv, zv, nv] = ["c", "z", "n"].map(|v| self.int_var(s, v));
        let pairs = [(fv, sum.function), (gv, h), (cv, c), (zv, z), (nv, n), (k, sum.last)];
        let rule = s.use_rule(self.rules.get("S_TERMS"), &pairs, &[])?;
        let mut th = self.modus_ponens(s, rule, th)?;
        if sum.modulus.is_some() {
            let (from, to) = self.facts.ends(s, th)?;
            th = self.facts.law(s, "C_REMC", &[("x", from), ("c", to)], &[th])?;
        }
        Ok(Series { h, digits: sum.digits, first: weight.first, ratio: weight.ratio, thm: th })
    }

    fn weight(&mut self, s: &mut Steps, x: &mut Reading, t: Tm, j: Tm) -> Result<Weight> {
        let l = self.facts.l;
        if let Some(t1) = x.r.remainder(s, t) {
            let w = self.weight(s, x, t1, j)?;
            let (_, to) = self.facts.ends(s, w.thm)?;
            let thm = self.facts.law(s, "C_REMC", &[("x", t1), ("c", to)], &[w.thm])?;
            return Ok(Weight { thm, ..w });
        }
        if let Some((a, b)) = binary(s, l.mul, t) {
            let (scalar, other, law) = if x.r.scalar(s, x.named, a).is_some() { (a, b, "W_MUL") } else { (b, a, "W_RMUL") };
            let v = x.r.scalar(s, x.named, scalar).ok_or("no literal factor")?;
            let w = self.weight(s, x, other, j)?;
            let e = self.facts.scalar(s, x.r, x.named, scalar)?;
            let (first, p) = self.facts.product(s, v, w.first)?;
            let (_, to) = self.facts.ends(s, w.thm)?;
            let (c, power) = binary(s, l.mul, to).ok_or("no weight")?;
            let (vt, d) = (l.make_literal(s, v), l.make_literal(s, first));
            let pairs = [("u", scalar), ("s", vt), ("v", other), ("c", c), ("w", power), ("d", d)];
            let thm = self.rule(s, law, &pairs, &[e, w.thm, p])?;
            return Ok(Weight { first, ratio: w.ratio, thm });
        }
        let (b, e) = binary(s, l.pow, t).ok_or("no power")?;
        if l.literal(s, b).is_none_or(|b| Some(b) != x.r.base) {
            return Err("another base".into());
        }
        let line = self.line(s, x, e, j)?;
        let mut power = |s: &mut Steps, e: Tm| {
            let e = l.digits.small_value(s, e).ok_or("a large exponent")?;
            Ok::<_, inspect::Error>((x.r.pow(x.r.base.unwrap_or(0), e), self.facts.power_of_base(s, e)?))
        };
        let ((first, p), (ratio, q)) = (power(s, line.first)?, power(s, line.ratio)?);
        let (c, z) = (l.make_literal(s, first), l.make_literal(s, ratio));
        let [xv, cv, zv, nv] = ["x", "c", "z", "n"].map(|v| self.int_var(s, v));
        let [ev, av, bv, jv] = ["e", "a", "b", "j"].map(|v| self.num_var(s, v));
        let pairs = [(xv, b), (cv, c), (zv, z), (nv, self.facts.modulus), (ev, e), (av, line.first), (bv, line.ratio), (jv, j)];
        let thm = s.use_rule(self.rules.get("W_POW"), &pairs, &[line.thm, p, q])?;
        Ok(Weight { first, ratio, thm })
    }

    /// A number as a linear function of j.
    fn line(&mut self, s: &mut Steps, x: &mut Reading, t: Tm, j: Tm) -> Result<Line> {
        let [xv, yv, av, bv, cv, dv, ev, fv, kv, jv] = ["x", "y", "a", "b", "c", "d", "e", "f", "k", "j"].map(|v| self.num_var(s, v));
        let digits = self.facts.l.digits;
        if t == j {
            let thm = s.use_rule(self.rules.get("N_VAR"), &[(jv, j)], &[])?;
            return Ok(Line { first: digits.numeral(s, 0), ratio: digits.numeral(s, 1), thm });
        }
        if x.numbers.value(s, t).is_some() {
            let e = x.numbers.normal(s, &mut self.facts.numerals, t)?;
            let th = match e.thm {
                Some(th) => th,
                None => s.refl(t)?,
            };
            let thm = s.use_rule(self.rules.get("N_CONST"), &[(xv, t), (av, e.to), (jv, j)], &[th])?;
            return Ok(Line { first: e.to, ratio: digits.numeral(s, 0), thm });
        }
        if let Some((u, v)) = binary(s, self.c.plus, t) {
            let (p, q) = (self.line(s, x, u, j)?, self.line(s, x, v, j)?);
            let first = self.facts.numerals.sum(s, p.first, q.first)?;
            let ratio = self.facts.numerals.sum(s, p.ratio, q.ratio)?;
            let pairs =
                [(xv, u), (yv, v), (av, p.first), (bv, p.ratio), (cv, q.first), (dv, q.ratio), (ev, first.to), (fv, ratio.to), (jv, j)];
            let premises = [Some(p.thm), Some(q.thm), first.thm, ratio.thm].into_iter().flatten().collect::<Vec<_>>();
            let thm = s.use_rule(self.rules.get("N_ADD"), &pairs, &premises)?;
            return Ok(Line { first: first.to, ratio: ratio.to, thm });
        }
        let (u, v) = binary(s, self.c.times, t).ok_or("not linear")?;
        // the closed factor is y = k
        let (y, u, law) = if x.numbers.value(s, u).is_some() { (u, v, "N_LMUL") } else { (v, u, "N_MUL") };
        if x.numbers.value(s, y).is_none() {
            return Err("not linear".into());
        }
        let k = x.numbers.normal(s, &mut self.facts.numerals, y)?;
        let p = self.line(s, x, u, j)?;
        let numerals = &mut self.facts.numerals;
        let mut times = |s: &mut Steps, a: Tm| if law == "N_MUL" { numerals.product(s, a, k.to) } else { numerals.product(s, k.to, a) };
        let (first, ratio) = (times(s, p.first)?, times(s, p.ratio)?);
        let closed = match k.thm {
            Some(th) => th,
            None => s.refl(y)?,
        };
        let pairs = [(xv, u), (av, p.first), (bv, p.ratio), (yv, y), (kv, k.to), (ev, first.to), (fv, ratio.to), (jv, j)];
        let premises = [Some(p.thm), Some(closed), first.thm, ratio.thm].into_iter().flatten().collect::<Vec<_>>();
        let thm = s.use_rule(self.rules.get(law), &pairs, &premises)?;
        Ok(Line { first: first.to, ratio: ratio.to, thm })
    }
}
