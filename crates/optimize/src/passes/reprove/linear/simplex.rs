//! Linear inequalities over the rationals: a solution, or a proof that there
//! is none.
//!
//! This is the simplex method for satisfiability modulo theories (Dutertre
//! and de Moura). Each linear form of an inequality is a variable with bounds.
//! A step exchanges two variables until all of them keep their bounds, or
//! until one equation says that they cannot. That equation gives factors with
//! which the inequalities add up to a contradiction.

use super::rational::Q;
use inspect::util::FastMap;
use std::cmp::Ordering;
use std::ops::Add;

/// A linear form without constant, sorted by variable, no coefficient 0.
pub type Row = Vec<(u32, Q)>;

/// More steps than this are not tried.
const MAX_STEPS: usize = 2000;

/// `n + k * e` for a positive e that is as small as it needs to be. An
/// inequality with `<` has such a bound.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Value {
    pub n: Q,
    pub k: Q,
}

impl Value {
    const ZERO: Value = Value { n: Q::ZERO, k: Q::ZERO };

    fn times(self, q: Q) -> Value {
        Value { n: self.n * q, k: self.k * q }
    }
    fn is_lost(self) -> bool {
        self.n.is_lost() || self.k.is_lost()
    }
    fn compare(self, b: Value) -> Ordering {
        let order = |x: Q, y: Q| x.partial_cmp(&y).unwrap_or(Ordering::Equal);
        order(self.n, b.n).then(order(self.k, b.k))
    }
}

impl Add for Value {
    type Output = Value;
    fn add(self, b: Value) -> Value {
        Value { n: self.n + b.n, k: self.k + b.k }
    }
}

#[derive(Clone, Copy, Debug)]
struct Bound {
    value: Value,
    /// the inequality that says so, and the factor that makes it `1 * x`
    reason: u32,
    scale: Q,
}

/// The inequality `row + constant <= 0`, or `< 0` if it is strict.
#[derive(Clone, Debug)]
pub struct Inequality {
    pub row: Row,
    pub constant: Q,
    pub strict: bool,
}

/// Inequalities with positive factors that add up to a contradiction.
pub type Conflict = Vec<(u32, Q)>;

#[derive(Debug)]
pub enum Answer {
    /// There is a solution.
    Possible,
    Impossible(Conflict),
    /// The numbers got too large, or it took too long.
    Unknown,
}

const LOWER: usize = 0;
const UPPER: usize = 1;

#[derive(Clone, Default)]
pub struct Simplex {
    /// `basic[i]` is the sum `rows[i]` of variables that are not basic
    rows: Vec<Row>,
    basic: Vec<u32>,
    /// the row of a basic variable
    row_of: Vec<Option<u32>>,
    bounds: Vec<[Option<Bound>; 2]>,
    values: Vec<Value>,
    /// variables for linear forms with more than one variable
    forms: FastMap<Row, u32>,
    /// replaced bounds, for `undo`
    trail: Vec<(u32, usize, Option<Bound>)>,
    /// the number of operations with fractions so far, roughly
    pub work: u64,
}

/// `a + q * b` for sorted rows.
fn add_row(a: &[(u32, Q)], q: Q, b: &[(u32, Q)]) -> Row {
    let mut sum = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let (x, y) = (a.get(i).map_or(u32::MAX, |x| x.0), b.get(j).map_or(u32::MAX, |x| x.0));
        let c = match x.cmp(&y) {
            Ordering::Less => a[i].1,
            Ordering::Greater => q * b[j].1,
            Ordering::Equal => a[i].1 + q * b[j].1,
        };
        if !c.is_zero() {
            sum.push((x.min(y), c));
        }
        i += (x <= y) as usize;
        j += (y <= x) as usize;
    }
    sum
}

impl Simplex {
    /// Makes room for the variables below `n`. Variables must be added before
    /// inequalities.
    pub fn with_variables(n: u32) -> Self {
        let mut s = Simplex::default();
        for _ in 0..n {
            s.variable();
        }
        s
    }

    pub fn variable(&mut self) -> u32 {
        self.row_of.push(None);
        self.bounds.push([None; 2]);
        self.values.push(Value::ZERO);
        self.values.len() as u32 - 1
    }

    /// The number of variables, those for linear forms included.
    pub fn count(&self) -> u32 {
        self.values.len() as u32
    }

    pub fn mark(&self) -> usize {
        self.trail.len()
    }

    /// Takes back all inequalities since the mark.
    pub fn undo(&mut self, mark: usize) {
        for (v, side, old) in self.trail.drain(mark..).rev() {
            self.bounds[v as usize][side] = old;
        }
    }

    /// The value of a variable in the present solution.
    pub fn value(&self, v: u32) -> Value {
        self.values[v as usize]
    }

    /// Does the present solution satisfy the inequality?
    pub fn satisfies(&self, i: &Inequality) -> bool {
        let sum = i.row.iter().fold(Value { n: i.constant, k: Q::ZERO }, |s, &(v, c)| s + self.value(v).times(c));
        match sum.compare(Value::ZERO) {
            Ordering::Less => true,
            Ordering::Equal => !i.strict,
            Ordering::Greater => false,
        }
    }

    /// The variable for a linear form with leading coefficient 1.
    fn form(&mut self, row: &Row) -> u32 {
        if let [(v, _)] = row[..] {
            return v;
        }
        if let Some(&v) = self.forms.get(row) {
            return v;
        }
        let mut inner = vec![];
        for &(v, c) in row {
            inner = match self.row_of[v as usize] {
                Some(r) => add_row(&inner, c, &self.rows[r as usize]),
                None => add_row(&inner, c, &[(v, Q::ONE)]),
            };
        }
        let v = self.variable();
        self.values[v as usize] = inner.iter().fold(Value::ZERO, |s, &(x, c)| s + self.value(x).times(c));
        self.row_of[v as usize] = Some(self.rows.len() as u32);
        self.rows.push(inner);
        self.basic.push(v);
        self.forms.insert(row.clone(), v);
        v
    }

    /// Adds an inequality with a number for the reports. The answer is a
    /// conflict only if this inequality contradicts one other or itself.
    pub fn add(&mut self, i: &Inequality, reason: u32) -> Option<Conflict> {
        let Some(&(_, first)) = i.row.first() else {
            let holds = if i.strict { i.constant.is_negative() } else { !i.constant.is_positive() };
            return (!holds).then(|| vec![(reason, Q::ONE)]);
        };
        // first * (form + constant / first) <= 0
        let row: Row = i.row.iter().map(|&(v, c)| (v, c / first)).collect();
        let scale = Q::ONE / first.abs();
        let side = if first.is_positive() { UPPER } else { LOWER };
        let k = match (i.strict, side) {
            (false, _) => Q::ZERO,
            (true, UPPER) => -Q::ONE,
            (true, _) => Q::ONE,
        };
        let bound = Bound { value: Value { n: -i.constant / first, k }, reason, scale };
        let v = self.form(&row);
        let better = |old: &Bound| bound.value.compare(old.value) == if side == UPPER { Ordering::Less } else { Ordering::Greater };
        let old = self.bounds[v as usize][side];
        if !old.as_ref().is_none_or(better) {
            return None;
        }
        self.trail.push((v, side, old));
        self.bounds[v as usize][side] = Some(bound);
        let other = self.bounds[v as usize][1 - side];
        if let Some(o) = other {
            let order = bound.value.compare(o.value);
            if order == if side == UPPER { Ordering::Less } else { Ordering::Greater } {
                return Some(vec![(reason, scale), (o.reason, o.scale)]);
            }
        }
        if self.row_of[v as usize].is_none() && self.outside(v).is_some() {
            self.move_to(v, bound.value);
        }
        None
    }

    /// The bound that a variable violates.
    fn outside(&self, v: u32) -> Option<usize> {
        let (x, [low, up]) = (self.value(v), &self.bounds[v as usize]);
        if low.is_some_and(|b| x.compare(b.value) == Ordering::Less) {
            Some(LOWER)
        } else if up.is_some_and(|b| x.compare(b.value) == Ordering::Greater) {
            Some(UPPER)
        } else {
            None
        }
    }

    /// Gives a variable that is not basic a new value.
    fn move_to(&mut self, v: u32, x: Value) {
        let step = x + self.value(v).times(-Q::ONE);
        self.work += self.rows.len() as u64;
        for (r, row) in self.rows.iter().enumerate() {
            if let Ok(at) = row.binary_search_by_key(&v, |x| x.0) {
                let b = self.basic[r] as usize;
                self.values[b] = self.values[b] + step.times(row[at].1);
            }
        }
        self.values[v as usize] = x;
    }

    /// Can the variable go up, or down?
    fn can_move(&self, v: u32, up: bool) -> bool {
        let side = if up { UPPER } else { LOWER };
        let x = self.value(v);
        self.bounds[v as usize][side].is_none_or(|b| x.compare(b.value) == if up { Ordering::Less } else { Ordering::Greater })
    }

    /// Looks for a solution. It takes the first variable in each choice, so
    /// that it cannot go in a circle.
    pub fn solve(&mut self) -> Answer {
        for _ in 0..MAX_STEPS {
            self.work += self.basic.len() as u64;
            let wrong = self.basic.iter().copied().filter(|&b| self.outside(b).is_some()).min();
            let Some(b) = wrong else {
                let lost = self.values.iter().any(|v| v.is_lost());
                return if lost { Answer::Unknown } else { Answer::Possible };
            };
            let (Some(side), Some(r)) = (self.outside(b), self.row_of[b as usize]) else { return Answer::Unknown };
            let up = side == LOWER;
            let row = &self.rows[r as usize];
            if row.iter().any(|x| x.1.is_lost()) || self.value(b).is_lost() {
                return Answer::Unknown;
            }
            let next = row.iter().find(|&&(v, c)| self.can_move(v, c.is_positive() == up));
            let Some(&(v, _)) = next else {
                return self.conflict(b, side, r).map_or(Answer::Unknown, Answer::Impossible);
            };
            let Some(bound) = self.bounds[b as usize][side] else { return Answer::Unknown };
            self.exchange(r, v);
            // `b` is not basic any more and goes to its bound
            self.move_to(b, bound.value);
        }
        Answer::Unknown
    }

    /// Makes `v` basic instead of the basic variable of row `r`. The values
    /// stay.
    fn exchange(&mut self, r: u32, v: u32) {
        let b = self.basic[r as usize];
        let row = std::mem::take(&mut self.rows[r as usize]);
        let Ok(at) = row.binary_search_by_key(&v, |x| x.0) else { return };
        let c = row[at].1;
        // b = c * v + rest, so v = b / c - rest / c
        let rest: Row = row.iter().filter(|x| x.0 != v).copied().collect();
        let solved = add_row(&[(b, Q::ONE / c)], -Q::ONE / c, &rest);
        for other in &mut self.rows {
            if let Ok(at) = other.binary_search_by_key(&v, |x| x.0) {
                let (_, q) = other.remove(at);
                *other = add_row(other, q, &solved);
                self.work += other.len() as u64;
            }
        }
        self.rows[r as usize] = solved;
        self.basic[r as usize] = v;
        self.row_of[v as usize] = Some(r);
        self.row_of[b as usize] = None;
    }

    /// The bounds of the variables in a row that together contradict the bound
    /// of its basic variable.
    fn conflict(&self, b: u32, side: usize, r: u32) -> Option<Conflict> {
        let first = self.bounds[b as usize][side]?;
        let mut conflict = vec![(first.reason, first.scale)];
        for &(v, c) in &self.rows[r as usize] {
            let side = if c.is_positive() == (side == LOWER) { UPPER } else { LOWER };
            let bound = self.bounds[v as usize][side]?;
            conflict.push((bound.reason, bound.scale * c.abs()));
        }
        // one inequality can stand for two bounds only if it is an equation
        conflict.sort_unstable_by_key(|x| x.0);
        conflict.iter().all(|x| x.1.is_positive()).then_some(conflict)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    fn random_row(r: &mut Random, n: u32) -> Row {
        let mut row = vec![];
        for v in 0..n {
            if r.below(3) == 0 {
                row.push((v, Q::integer(r.below(9) as i128 - 4)));
            }
        }
        row.retain(|x| !x.1.is_zero());
        row
    }

    /// The factors make a sum without variables that is false.
    fn check(all: &[Inequality], conflict: &Conflict) {
        let (mut row, mut constant, mut strict) = (vec![], Q::ZERO, false);
        for &(i, q) in conflict {
            let i = &all[i as usize];
            assert!(q.is_positive());
            row = add_row(&row, q, &i.row);
            constant = constant + q * i.constant;
            strict |= i.strict;
        }
        assert!(row.is_empty(), "{row:?}");
        assert!(constant.is_positive() || strict && constant.is_zero());
    }

    #[test]
    fn answers_are_right() {
        let (mut yes, mut no) = (0, 0);
        for seed in 0..3000 {
            let mut r = Random::new(seed);
            let n = 1 + r.below(8);
            let mut s = Simplex::with_variables(n);
            let mut all = vec![];
            for i in 0..r.below(30) {
                let q = Inequality { row: random_row(&mut r, n), constant: Q::integer(r.below(21) as i128 - 14), strict: r.coin() };
                let direct = s.add(&q, i);
                all.push(q);
                let answer = direct.map_or_else(|| s.solve(), Answer::Impossible);
                match answer {
                    Answer::Impossible(c) => {
                        check(&all, &c);
                        no += 1;
                        // without the last one there is a solution again
                        break;
                    }
                    Answer::Possible => {
                        assert!(all.iter().all(|q| s.satisfies(q)), "seed {seed}");
                        yes += 1;
                    }
                    Answer::Unknown => panic!("small numbers got lost"),
                }
            }
        }
        assert!(yes > 1000 && no > 1000, "{yes} {no}");
    }

    #[test]
    fn inequalities_can_be_taken_back() {
        for seed in 0..500 {
            let mut r = Random::new(seed);
            let mut s = Simplex::with_variables(6);
            let mut all: Vec<Inequality> = vec![];
            let mut marks = vec![];
            for _ in 0..60 {
                if r.below(3) == 0 && !marks.is_empty() {
                    let (mark, len) = marks.pop().unwrap();
                    s.undo(mark);
                    all.truncate(len);
                } else {
                    let q = Inequality { row: random_row(&mut r, 6), constant: Q::integer(r.below(21) as i128 - 14), strict: r.coin() };
                    marks.push((s.mark(), all.len()));
                    let direct = s.add(&q, all.len() as u32);
                    all.push(q);
                    match direct.map_or_else(|| s.solve(), Answer::Impossible) {
                        Answer::Impossible(c) => {
                            check(&all, &c);
                            let (mark, len) = marks.pop().unwrap();
                            s.undo(mark);
                            all.truncate(len);
                        }
                        Answer::Possible => assert!(all.iter().all(|q| s.satisfies(q))),
                        Answer::Unknown => panic!("small numbers got lost"),
                    }
                }
            }
        }
    }
}
