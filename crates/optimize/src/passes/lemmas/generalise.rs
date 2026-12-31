//! Least general generalisation (anti-unification) of lists of terms.
//!
//! Given rows of values, one row for each instance of a lemma that is
//! needed, find the most special row of patterns of which every row is an
//! instance. Example: `(a + 1, a)` and `(b * c + 1, b * c)` give
//! `(?0 + 1, ?0)`. The position of a difference does not matter, only the
//! values there: where the same column of values occurs again, the same
//! metavariable is used.
//!
//! Cost: linear in the number of rows times the size of the pattern. For
//! many rows a sample is generalised first, and only rows that do not match
//! are added.

use super::tools::*;
use inspect::util::{chain, FastMap, NONE};
use inspect::{Proof, Term, Terms, Tm, Ty};
use std::ops::Range;

/// Patterns over metavariables with the given types.
#[derive(Default, Debug)]
pub struct Generic {
    pub patterns: Vec<Tm>,
    pub types: Vec<Ty>,
}

#[derive(Default)]
pub struct Generaliser {
    /// result for each column of values, by hash; None: the values contain
    /// loose bound variables and differ. A hash collision gives a pattern
    /// that does not match, which `Generic::values` reports.
    memo: FastMap<u64, Option<Tm>>,
    types: Vec<Ty>,
    /// the column that is generalised, after the columns it is a part of
    columns: Vec<Tm>,
    matched: StampMap,
}

/// The pattern became larger than allowed.
#[derive(Debug)]
pub struct TooLarge;

/// Rows above this number are not generalised all at once.
const SAMPLE: usize = 48;
const BATCH: usize = 32;

impl Generaliser {
    /// The generalisation of all rows; they have the same length. `limit`
    /// bounds the number of distinct subterms of the pattern.
    pub fn run(&mut self, t: &mut Proof, m: Metas, loose: &mut Loose, rows: &[&[Tm]], limit: usize) -> Result<Generic, TooLarge> {
        let step = (rows.len() / SAMPLE).max(1);
        let sample: Vec<&[Tm]> = rows.iter().copied().step_by(step).collect();
        let mut g = self.all(t, m, loose, &sample, limit)?;
        if step == 1 {
            return Ok(g);
        }
        let mut more: Vec<&[Tm]> = vec![];
        for (i, &row) in rows.iter().enumerate() {
            if self.values(t, m, loose, &g, row).is_none() {
                more.push(row);
            }
            if more.len() == BATCH || i + 1 == rows.len() && !more.is_empty() {
                // the patterns take part as one more row; their
                // metavariables are ordinary variables there
                let old = std::mem::take(&mut g.patterns);
                let mut batch = std::mem::take(&mut more);
                batch.push(&old);
                g = self.all(t, m, loose, &batch, limit)?;
            }
        }
        Ok(g)
    }

    fn all(&mut self, t: &mut Proof, m: Metas, loose: &mut Loose, rows: &[&[Tm]], limit: usize) -> Result<Generic, TooLarge> {
        if self.memo.capacity() > 4096 && self.memo.capacity() > 16 * self.memo.len() {
            self.memo = FastMap::default();
        }
        self.memo.clear();
        self.types.clear();
        let mut patterns = vec![];
        for j in 0..rows[0].len() {
            self.columns.clear();
            self.columns.extend(rows.iter().map(|r| r[j]));
            patterns.push(self.column(t, m, loose, 0, limit)?.expect("values are closed terms"));
        }
        Ok(Generic { patterns, types: std::mem::take(&mut self.types) })
    }

    /// The generalisation of the last column in `columns`, which starts at
    /// `at`.
    fn column(&mut self, t: &mut Proof, m: Metas, loose: &mut Loose, at: usize, limit: usize) -> Result<Option<Tm>, TooLarge> {
        let c = &self.columns[at..];
        let first = c[0];
        if c.iter().all(|&x| x == first) {
            return Ok(Some(first));
        }
        let h = c.iter().fold(c.len() as u64, |h, &x| chain(h, x as u64));
        if let Some(&r) = self.memo.get(&h) {
            return Ok(r);
        }
        if self.memo.len() > limit {
            return Err(TooLarge);
        }
        let mut r = self.same_shape(t, m, loose, at, limit)?;
        if r.is_none() && self.columns[at..].iter().all(|&x| loose.closed(t, x)) {
            let n = self.types.len() as u32;
            if n >= MAX_METAS {
                return Err(TooLarge);
            }
            let y = t.type_of(first);
            self.types.push(y);
            r = Some(m.var(t, n, y));
        }
        self.memo.insert(h, r);
        Ok(r)
    }

    /// If all terms are applications, or all abstractions, of the same
    /// types: the generalisation of the parts, put together.
    fn same_shape(&mut self, t: &mut Proof, m: Metas, loose: &mut Loose, at: usize, limit: usize) -> Result<Option<Tm>, TooLarge> {
        let end = self.columns.len();
        match t.term(self.columns[at]) {
            Term::App { fun, .. } => {
                let ty = t.type_of(fun);
                let fits = self.columns[at..].iter().all(|&x| matches!(t.term(x), Term::App { fun, .. } if t.type_of(fun) == ty));
                if !fits {
                    return Ok(None);
                }
                let Some(f) = self.part(t, m, loose, at..end, limit, |x| if let Term::App { fun, .. } = x { fun } else { NONE })? else {
                    return Ok(None);
                };
                let x = self.part(t, m, loose, at..end, limit, |x| if let Term::App { arg, .. } = x { arg } else { NONE })?;
                Ok(x.map(|x| t.app(f, x)))
            }
            Term::Lam { ty, .. } => {
                let fits = self.columns[at..].iter().all(|&x| matches!(t.term(x), Term::Lam { ty: y, .. } if y == ty));
                if !fits {
                    return Ok(None);
                }
                let b = self.part(t, m, loose, at..end, limit, |x| if let Term::Lam { body, .. } = x { body } else { NONE })?;
                Ok(b.map(|b| t.lam(ty, b)))
            }
            _ => Ok(None),
        }
    }

    /// The generalisation of one part of each term in a column.
    fn part(
        &mut self,
        t: &mut Proof,
        m: Metas,
        loose: &mut Loose,
        column: Range<usize>,
        limit: usize,
        part: impl Fn(Term) -> Tm,
    ) -> Result<Option<Tm>, TooLarge> {
        let end = column.end;
        for i in column {
            self.columns.push(part(t.term(self.columns[i])));
        }
        let r = self.column(t, m, loose, end, limit);
        self.columns.truncate(end);
        r
    }

    /// The values of the metavariables that turn the patterns into `row`,
    /// NONE for metavariables that do not occur.
    pub fn values(&mut self, t: &Terms, m: Metas, loose: &mut Loose, g: &Generic, row: &[Tm]) -> Option<Vec<Tm>> {
        self.matched.reset();
        let mut values = vec![NONE; g.types.len()];
        g.patterns.iter().zip(row).all(|(&p, &x)| self.matches(t, m, loose, p, x, &mut values)).then_some(values)
    }

    fn matches(&mut self, t: &Terms, m: Metas, loose: &mut Loose, p: Tm, x: Tm, values: &mut [Tm]) -> bool {
        if p == x {
            return true;
        }
        if !t.has_vars(p) {
            return false;
        }
        if let Some(known) = self.matched.get(p) {
            return known == x;
        }
        let ok = match (t.term(p), t.term(x)) {
            (Term::Var { name, ty }, _) => {
                let Some(i) = m.number(name) else { return false };
                if values[i] == NONE && t.type_of(x) == ty && loose.closed(t, x) {
                    values[i] = x;
                }
                return values[i] == x;
            }
            (Term::App { fun: f, arg: a }, Term::App { fun: g, arg: b }) => {
                t.type_of(f) == t.type_of(g) && self.matches(t, m, loose, f, g, values) && self.matches(t, m, loose, a, b, values)
            }
            (Term::Lam { ty: y, body: a }, Term::Lam { ty: z, body: b }) => y == z && self.matches(t, m, loose, a, b, values),
            _ => false,
        };
        if ok {
            self.matched.set(p, x);
        }
        ok
    }
}
