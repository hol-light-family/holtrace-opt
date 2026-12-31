//! Equations between words with the same bits.
//!
//! Code for ciphers and codecs shifts, rotates and combines words. HOL Light
//! proves that two such words are equal by comparing them bit by bit, which
//! takes thousands of steps for each word. This theory follows the operators
//! down to the terms below them. For example, with 64 bits, the bits of
//! `word_xor (word_rol x 7) y` are those of x, rotated, plus those of y. A word
//! on both sides of an equation becomes such a sum of *fields* of other terms,
//! and both sides are equal if they have the same sum (`normal`).
//!
//! If the bits of a word come from different places, as in `word_join x y`, the
//! word is cut into fields that do not, and each field is proved separately.
//! The mask in `word_and x (word 4095)` cuts words as well. But a literal can
//! also be just a summand, such as a round constant. So literals are atoms
//! first, and only if the normal forms differ then, the digits of the literals
//! are looked at (`literals`).
//!
//! A proof does not follow the operators further down than it must. Words that
//! result from many rounds of a cipher would have very long sums. But both
//! sides of an equation mostly contain the same intermediate results, perhaps
//! rotated or packed differently. Such fields stay atoms for the comparison of
//! the whole words, and are then proved equal by themselves. This happens once
//! for each pair, without its rotation, and for the largest equal fields around
//! it, so that later fields and equations can use it.
//!
//! The steps are the same for all numbers of bits: a rotation by 7 costs as
//! much for 64 bits as for 8. A proof has a few inferences for each operator
//! and field (`rules`), and for each summand that two sums are merged over
//! (`prove`).
//!
//! Not covered: other operators, whose terms are atoms (`word_add x y`, for
//! instance), distributivity of products over sums, and words whose number of
//! bits is not a literal.

mod language;
mod literals;
mod normal;
mod prove;
mod rules;

use super::laws::Laws;
use super::numerals::Numerals;
use super::steps::Steps;
use super::{AnyTheory, Theory};
use inspect::{Result, Thm, Tm};
use language::{Language, Shape};
use normal::{Normal, Stop, View};
use prove::{Comparison, Place, Prover};
use rules::Rules;

/// An equation between words, and the fields in which to compare them.
pub struct Goal {
    left: Tm,
    right: Tm,
    /// first bit and number of bits, in order
    fields: Vec<(u32, u32)>,
    /// the number of the reading in which they are equal
    reading: usize,
}

struct Bits {
    rules: Rules,
    /// Literals are atoms in the first one. In the second one their digits
    /// count, which makes more fields.
    readings: [Reading; 2],
}

/// What is known about words if literals are read in one way.
struct Reading {
    l: Language,
    normal: Normal,
    whole: Comparison,
    prover: Prover,
}

pub fn open(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>> {
    let sharing = s.set_sharing(true);
    let theory = Bits::for_some(s, laws, candidates);
    s.set_sharing(sharing);
    Ok(theory.map(|t| Box::new(t) as Box<dyn AnyTheory>))
}

impl Bits {
    /// None if there is nothing to prove among the candidates.
    fn for_some(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Option<Bits> {
        let numerals = Numerals::new(laws, s).ok()?;
        let mut readings = Bits::readings(s, &numerals)?;
        candidates.iter().find_map(|&i| read_goal(s, &mut readings, i))?;
        Some(Bits::new(s, laws, numerals, readings))
    }

    /// None if the proof does not know words.
    fn readings(s: &Steps, numerals: &Numerals) -> Option<[Reading; 2]> {
        let l = Language::new(s, numerals.digits)?;
        Some([false, true].map(|literals| Reading::new(l.with_literals(literals))))
    }

    fn new(s: &mut Steps, laws: &Laws, numerals: Numerals, readings: [Reading; 2]) -> Bits {
        Bits { rules: Rules::new(s, laws.clone(), numerals), readings }
    }
}

impl Theory for Bits {
    type Goal = Goal;
    const TRIED: &'static str = "equations between words tried";
    const PROVED: &'static str = "equations between words proved again";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Goal> {
        read_goal(s, &mut self.readings, i)
    }

    fn prove(&mut self, s: &mut Steps, goal: &Goal) -> Result<Thm> {
        let Reading { l, normal, whole, prover } = &mut self.readings[goal.reading];
        prover.goal(&mut Place { s, rules: &mut self.rules, l, n: normal, whole }, goal)
    }
}

impl Reading {
    fn new(l: Language) -> Reading {
        Reading { l, normal: Normal::new(), whole: Comparison::default(), prover: Prover::default() }
    }

    /// Fields in which both words have the same normal forms, if they have.
    fn fields(&mut self, s: &Steps, left: Tm, right: Tm, width: u32) -> Option<Vec<(u32, u32)>> {
        let (mut todo, mut fields) = (vec![(0, width)], vec![]);
        while let Some((start, width)) = todo.pop() {
            let v = View { start, width, turn: 0 };
            let mut form = |t: Tm| self.normal.field(s, &self.l, &mut self.whole.scope, (t, v));
            match form(left).and_then(|a| Ok(a == form(right)?)) {
                Ok(true) => fields.push((start, width)),
                Ok(false) | Err(Stop::TooLarge) => return None,
                Err(Stop::Cut(at)) => todo.extend([(start + at, width - at), (start, at)]),
            }
        }
        Some(fields)
    }
}

fn read_goal(s: &Steps, readings: &mut [Reading], i: Thm) -> Option<Goal> {
    let (left, right) = s.dest_eq(s.concl(i))?;
    compare(s, readings, left, right)
}

/// None if the terms are no words, if both are atoms, or if their normal forms
/// differ.
fn compare(s: &Steps, readings: &mut [Reading], left: Tm, right: Tm) -> Option<Goal> {
    let l = &readings[0].l;
    let width = l.width(s, left)?;
    let atom = |t: Tm| l.shape(s, t) == Shape::Atom;
    if left == right || atom(left) && atom(right) {
        return None;
    }
    readings.iter_mut().enumerate().find_map(|(reading, r)| {
        let fields = r.fields(s, left, right, width)?;
        Some(Goal { left, right, fields, reading })
    })
}

#[cfg(test)]
mod tests;
