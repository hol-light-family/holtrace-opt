//! Fast transforms: a nested linear form is a sum of powers.
//!
//! A number theoretic transform computes `x 0 + x 1 * z + x 2 * z^2 + ..`
//! modulo n for many z. A fast one splits such a sum into the summands with an
//! even and an odd index, each of which is a sum with half as many summands
//! and the ratio z^2. So its results are nested forms like
//! `(x 0 + x 2 * y) + (x 1 + x 3 * y) * z`, and a theorem
//! `(nested == f x k) (mod n)` says what they are, where f is defined as a sum
//! `isum (0..N) (\j. x j * z pow j)`. HOL Light evaluates this sum: it writes
//! down all summands for each k, multiplies out the nested form, and compares
//! the coefficients.
//!
//! This theory does not write down the summands. It gives each nested part a
//! sum of the same kind, from the inside to the outside (`parts`):
//!
//! ```text
//! a == isum (0..k) (\i. g (2 * i) * (c * (z * z) pow i))
//! b == isum (0..k) (\i. g (2 * i + 1) * (c * z * (z * z) pow i))
//! ------------------------------------------------------------- (mod n)
//! a + b == isum (0..2 * k + 1) (\i. g i * (c * z pow i))
//! ```
//!
//! and it brings the sum from the definition into this form (`series`). Then
//! both have the same function g, the same c and the same z, or the theory does
//! not apply. A part costs a few inferences for any number of summands, and
//! different k have most parts in common.

mod constants;
mod numbers;
mod parts;
mod series;
#[cfg(test)]
mod tests;

use super::congruence::facts::{Facts, Table};
use super::congruence::forms::Named;
use super::congruence::language::{Language, Reader};
use super::congruence::{Known, Tools};
use super::laws::Laws;
use super::numerals::Numerals;
use super::steps::Steps;
use super::{AnyTheory, Theory};
use crate::pass::Counts;
use constants::{Constants, Rules};
use inspect::util::FastMap;
use inspect::{Result, Thm, Tm};
use numbers::Numbers;
use parts::Parts;
use series::{read_sum, Reading, Sum};

/// `(nested == t) (mod n)`, or the other way round.
struct Goal {
    modulus: Tm,
    nested: Tm,
    /// the other side
    other: Tm,
    /// is the nested form on the left?
    left: bool,
    /// the sum that the other side is, and the equation `other = sum`
    sum: Tm,
    via: Option<Thm>,
}

struct Transforms {
    l: Language,
    c: Constants,
    known: Known,
    numbers: Numbers,
    moduli: FastMap<Tm, Modulus>,
}

/// What proofs with the same modulus have in common.
struct Modulus {
    reader: Reader,
    parts: Parts,
}

pub fn open(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>> {
    let sharing = s.set_sharing(true);
    let theory = Transforms::new(s, laws, candidates);
    s.set_sharing(sharing);
    Ok(theory.map(|t| Box::new(t) as Box<dyn AnyTheory>))
}

impl Transforms {
    /// None if no candidate is about a sum.
    fn new(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Option<Transforms> {
        let numerals = Numerals::new(laws, s).ok()?;
        let l = Language::new(laws, s, numerals.digits).ok()?;
        let modulus = |s: &Steps, i: Thm| {
            let (_, _, m) = l.dest_congruence(s, s.concl(i))?;
            l.literal(s, m).filter(|&n| n >= 2).map(|n| (n, m))
        };
        if !candidates.iter().any(|&i| modulus(s, i).is_some()) {
            return None;
        }
        let c = Constants::new(laws, s, &l).ok()?;
        let known = Known::new(s, &l);
        // the numbers whose powers occur in the sums
        let mut bases: FastMap<Tm, (u64, FastMap<u64, usize>)> = FastMap::default();
        for &i in candidates {
            let Some((n, m)) = modulus(s, i) else { continue };
            let Some(goal) = read_goal(s, &l, &c, &known, i) else { continue };
            let Some(sum) = read_sum(s, &l, &c, goal.sum) else { continue };
            let bases = &mut bases.entry(m).or_insert((n, FastMap::default())).1;
            sum.bases(s, &l).into_iter().filter(|&b| b > 1 && b < n).for_each(|b| *bases.entry(b).or_default() += 1);
        }
        if bases.is_empty() {
            return None;
        }
        let mut moduli = FastMap::default();
        let tools = Tools::new(s, laws, numerals, l).ok()?;
        let rules = Rules::new(laws, s).ok()?;
        for (m, (n, bases)) in bases {
            let Some((base, _)) = bases.into_iter().max_by_key(|&(b, n)| (n, b)) else { continue };
            moduli.extend(Modulus::new(s, &tools, &rules, &c, (n, m), base).map(|x| (m, x)));
        }
        if moduli.is_empty() {
            return None;
        }
        let numbers = Numbers::new(s, &l, &c, &rules);
        Some(Transforms { l, c, known, numbers, moduli })
    }
}

impl Modulus {
    /// For sums of powers of `base`. None if it has too many powers.
    fn new(s: &mut Steps, tools: &Tools, rules: &Rules, c: &Constants, (n, term): (u64, Tm), base: u64) -> Option<Modulus> {
        let mut reader = Reader::new(tools.l, n, term);
        let table = Table::plan(&reader, s, &[], Some(base))?;
        reader.base = Some(base);
        let facts = Facts::new(tools.clone(), s, &reader, Some(table));
        Some(Modulus { reader, parts: Parts::new(facts, rules.clone(), c.clone()) })
    }
}

impl Theory for Transforms {
    type Goal = Goal;
    const TRIED: &'static str = "transforms tried";
    const PROVED: &'static str = "transforms proved again";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Goal> {
        let goal = read_goal(s, &self.l, &self.c, &self.known, i)?;
        self.moduli.contains_key(&goal.modulus).then_some(goal)
    }

    fn prove(&mut self, s: &mut Steps, g: &Goal) -> Result<Thm> {
        let m = self.moduli.get_mut(&g.modulus).ok_or("another modulus")?;
        prove(s, m, &self.known.named, &mut self.numbers, g)
    }

    fn report(&self, counts: &mut Counts) {
        for m in self.moduli.values() {
            counts.add_many("parts of transforms", m.parts.count as u64);
        }
    }
}

/// From nested == series and sum == series.
fn prove(s: &mut Steps, m: &mut Modulus, named: &Named, numbers: &mut Numbers, g: &Goal) -> Result<Thm> {
    let x = &mut Reading { r: &mut m.reader, named, numbers };
    let sum = m.parts.series(s, x, g.sum)?;
    let part = m.parts.whole(s, x, &sum, g.nested)?;
    let facts = &m.parts.facts;
    let mut th = sum.thm;
    let (_, series) = facts.ends(s, th)?;
    if let Some(eq) = g.via {
        th = facts.rewrite_left(s, eq, g.sum, series, th)?;
    }
    let ((a, x), (b, y)) = if g.left { ((g.nested, part), (g.other, th)) } else { ((g.other, th), (g.nested, part)) };
    let y = facts.law(s, "C_SYM", &[("x", b), ("y", series)], &[y])?;
    facts.law(s, "C_TRANS", &[("x", a), ("y", series), ("z", b)], &[x, y])
}

/// Is one side of the congruence a sum, or is it equal to one? Of several
/// equations the oldest is taken.
fn read_goal(s: &Steps, l: &Language, c: &Constants, known: &Known, i: Thm) -> Option<Goal> {
    let (x, y, modulus) = l.dest_congruence(s, s.concl(i))?;
    let is_sum = |t: Tm| read_sum(s, l, c, t).is_some_and(|sum: Sum| sum.modulus.is_none_or(|m| m == modulus));
    [(x, y, true), (y, x, false)].into_iter().find_map(|(nested, other, left)| {
        let goal = |sum, via| Some(Goal { modulus, nested, other, left, sum, via });
        if is_sum(other) {
            return goal(other, None);
        }
        let &(sum, eq) = known.about(other).find(|e| e.1 < i && is_sum(e.0))?;
        goal(sum, Some(eq))
    })
}
