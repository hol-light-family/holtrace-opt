//! Fields of literals.
//!
//! The mask in `word_and x (word 4095)` decides where the fields of x begin and
//! end. Its digits are read in runs of equal ones: `m = 2 EXP k * u` says that m
//! has k zeros and then the digits of u, and `m + 1 = 2 EXP k * (u + 1)` says
//! the same for ones. `n DIV 2 EXP p = m` says that m has the digits of n from
//! p on. So the cost of a field depends on the number of runs before it, not on
//! the number of digits.

use super::language::Language;
use super::normal::View;
use super::rules::Rules;
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Result, Thm, Tm, Ty};

/// What is known about literals.
#[derive(Default)]
pub struct Known {
    /// by the digit and how often it comes: the equation above for a variable
    /// `v` in place of u, and its m
    runs: FastMap<(bool, u32), (Thm, Tm)>,
    /// by n and p: `n DIV 2 EXP p = m`, and m
    rests: FastMap<(Tm, u32), (Thm, Tm)>,
}

impl Rules {
    /// The field `v`, which is not rotated, of the literal `word n` of the type
    /// `ty` with `width` bits. All its digits are the same. `k` is the type for
    /// the width of the field.
    #[allow(clippy::too_many_arguments)]
    pub fn literal(&mut self, s: &mut Steps, l: &Language, n: Tm, ty: Ty, width: u32, v: View, k: Ty) -> Result<Equation> {
        let digits = l.literal(s, n).ok_or("not a numeral")?;
        let one = digit(&digits, v.start);
        if v.width == width {
            let all = self.numerals.digits.of_numeral(s, n).ok_or("not a numeral")?;
            let (run, u) = self.run_of(s, all, one, width)?;
            let premises = [self.size(s, ty)?, run];
            return self.law(s, "L_ALL", &[("N", ty)], &[("n", all), ("u", u)], &[("k", width)], &premises);
        }
        let (rest, m) = self.rest(s, n, &digits, v.start)?;
        let (run, u) = self.run_of(s, m, one, v.width)?;
        let (types, words) = ([("N", ty), ("K", k)], [("n", n), ("m", m), ("u", u)]);
        let mut numbers = vec![("p", v.start), ("k", v.width)];
        if !one {
            return self.law(s, "L_FIELD0", &types, &words, &numbers, &[rest, run]);
        }
        let (end, above) = (v.end(), width - v.end());
        numbers.extend([("w", width), ("e", end), ("d", above)]);
        let premises = [self.size(s, ty)?, self.size(s, k)?, self.sum(s, v.start, v.width)?, self.sum(s, end, above)?, rest, run];
        self.law(s, "L_FIELD1", &types, &words, &numbers, &premises)
    }

    /// `n DIV 2 EXP p = m` for the numeral n with these digits, and m.
    fn rest(&mut self, s: &mut Steps, n: Tm, digits: &[bool], p: u32) -> Result<(Thm, Tm)> {
        // the beginnings of the runs before p, down to one that is known
        let mut todo = vec![];
        let mut at = p;
        while at > 0 && !self.known.rests.contains_key(&(n, at)) {
            todo.push(at);
            let last = digit(digits, at - 1);
            at = (0..at).rev().find(|&i| digit(digits, i) != last).map_or(0, |i| i + 1);
        }
        let (mut th, mut m) = match self.known.rests.get(&(n, at)) {
            Some(&r) => r,
            None => {
                let m = self.numerals.digits.of_numeral(s, n).ok_or("not a numeral")?;
                let r = (thm(self.law(s, "L_FIRST", &[], &[("n", m)], &[], &[])?)?, m);
                self.known.rests.insert((n, 0), r);
                r
            }
        };
        for next in todo.into_iter().rev() {
            let one = digit(digits, at);
            let (run, u) = self.run_of(s, m, one, next - at)?;
            let premises = [th, run, self.sum(s, at, next - at)?];
            let law = if one { "L_SKIP1" } else { "L_SKIP0" };
            let numbers = [("p", at), ("k", next - at), ("q", next)];
            th = thm(self.law(s, law, &[], &[("n", n), ("m", m), ("u", u)], &numbers, &premises)?)?;
            (at, m) = (next, u);
            self.known.rests.insert((n, at), (th, m));
        }
        Ok((th, m))
    }

    /// That `m` begins with `k` such digits, and the digits u after them.
    fn run_of(&mut self, s: &mut Steps, m: Tm, one: bool, k: u32) -> Result<(Thm, Tm)> {
        if m == self.numerals.digits.zero && !one {
            return Ok((thm(self.law(s, "L_END", &[], &[], &[("k", k)], &[])?)?, m));
        }
        let mut u = m;
        for _ in 0..k {
            u = match self.numerals.digits.split(s, u) {
                Some((d, rest)) if d == one => rest,
                _ => return Err("other digits than expected".into()),
            };
        }
        let (rule, _) = self.run(s, one, k)?;
        let v = self.rest_variable(s);
        Ok((s.use_rule(rule, &[(v, u)], &[])?, u))
    }

    /// The rule for `k` such digits, and what it says about.
    fn run(&mut self, s: &mut Steps, one: bool, k: u32) -> Result<(Thm, Tm)> {
        if let Some(&r) = self.known.runs.get(&(one, k)) {
            return Ok(r);
        }
        let v = self.rest_variable(s);
        let r = if k == 1 {
            let e = self.law(s, if one { "L_ONE" } else { "L_ZERO" }, &[], &[("m", v)], &[], &[])?;
            (thm(e)?, self.numerals.digits.prepend(s, &[one], v))
        } else {
            let (i, j) = (k / 2, k - k / 2);
            let ((first, _), (second, u)) = (self.run(s, one, i)?, self.run(s, one, j)?);
            let first = s.use_rule(first, &[(v, u)], &[])?;
            let m = self.numerals.digits.prepend(s, &vec![one; i as usize], u);
            let premises = [first, second, self.sum(s, i, j)?];
            let law = if one { "L_ONES" } else { "L_ZEROS" };
            let e = self.law(s, law, &[], &[("m", m), ("u", u), ("v", v)], &[("i", i), ("j", j), ("k", k)], &premises)?;
            (thm(e)?, m)
        };
        self.known.runs.insert((one, k), r);
        Ok(r)
    }

    /// The variable for the digits after a run.
    fn rest_variable(&self, s: &mut Steps) -> Tm {
        let v = s.name("v");
        s.var(v, self.numerals.ty)
    }
}

/// The digit i of a numeral. There are zeros after the last one.
pub fn digit(digits: &[bool], i: u32) -> bool {
    digits.get(i as usize) == Some(&true)
}

fn thm(e: Equation) -> Result<Thm> {
    e.thm.ok_or_else(|| "no theorem".into())
}
