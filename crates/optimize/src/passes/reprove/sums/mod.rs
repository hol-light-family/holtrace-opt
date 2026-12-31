//! Equations between sums, each proved in one walk through the sum.
//!
//! HOL Light normalises a sum from the inside out. In a sum like
//! `2^0 * (a + 2^1 * (b + ..))` every level goes through all summands again,
//! and the proof of an equation with a few thousand summands takes a hundred
//! inferences for each of them. This theory proves `l = r` over the natural
//! numbers, the integers or the reals if both sides are equal as polynomials.
//! It sorts the summands of a side in one walk (`walk`), with three to five
//! inferences for each summand and about ten for each product of numbers.
//!
//! The sides are compared by their values at a random point
//! (`ring::Polynomials`). The steps of a walk have rules, derived from the
//! laws when they are first needed (`rules`).
//!
//! It helps proofs with long weighted sums, such as the packing of bits into
//! bytes. Sums of few summands are not proved shorter than HOL Light does.
//! There must be no product of two sums, and factors that are no numbers are
//! multiplied only if the old proof has an equation for it.
//!
//! Cost: a walk is linear in the summands, times the number of lists.

mod monomials;
mod ring;
mod rules;
#[cfg(test)]
mod tests;
mod walk;

use super::laws::Laws;
use super::numerals::Numerals;
use super::steps::{Equation, Steps};
use super::{AnyTheory, Theory};
use inspect::{Result, Rule, Thm, Tm};
use monomials::Facts;
pub(super) use ring::{Ring, Shape};
pub(super) use rules::{Prover, Tools};
use walk::{Order, Walk};

struct Sums {
    rings: Vec<Ring>,
    tools: Tools,
}

/// `left = right` for equal polynomials over a number type.
struct Goal {
    /// its place in `Sums::rings`
    ring: usize,
    left: Tm,
    right: Tm,
}

/// There are no sums without numerals.
pub fn open(s: &mut Steps, laws: &Laws, _: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>> {
    Ok(Sums::new(s, laws).map(|t| Box::new(t) as Box<dyn AnyTheory>))
}

/// The names of the number types in the laws.
pub(super) const NUMBERS: [&str; 3] = ["num", "int", "real"];

impl Sums {
    fn new(s: &mut Steps, laws: &Laws) -> Option<Sums> {
        let (rings, tools) = tools(s, laws)?;
        Some(Sums { rings: rings.into_iter().map(|r| r.1).collect(), tools })
    }
}

/// Copies the laws, and finds the number types of a proof, with their names,
/// and its facts.
pub(super) fn tools(s: &mut Steps, laws: &Laws) -> Option<(Vec<(&'static str, Ring)>, Tools)> {
    let sharing = s.set_sharing(true);
    let numerals = Numerals::new(laws, s);
    let mut rings = vec![];
    if let Ok(n) = &numerals {
        rings.extend(NUMBERS.into_iter().filter_map(|name| Some((name, Ring::new(laws, s, n.ty, name).ok()?))));
    }
    s.set_sharing(sharing);
    let numerals = numerals.ok()?;
    let facts = Facts::new(s, rings.iter().map(|r| &r.1), &numerals.digits);
    Some((rings, Tools::new(numerals, facts)))
}

impl Theory for Sums {
    type Goal = Goal;
    const TRIED: &'static str = "sums tried";
    const PROVED: &'static str = "sums proved again";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Goal> {
        if matches!(s.rule(i), Rule::Refl | Rule::Assume | Rule::Beta) {
            return None;
        }
        let (left, right) = s.dest_eq(s.concl(i))?;
        let ty = s.type_of(left);
        let ring = self.rings.iter().position(|g| g.ty == ty)?;
        let g = &self.rings[ring];
        let p = &mut Prover::new(s, &mut self.tools);
        let atoms = p.shape(g, left) == Shape::Atom && p.shape(g, right) == Shape::Atom;
        (!atoms && p.value(g, left) == p.value(g, right) && !p.alpha_eq(left, right)).then_some(Goal { ring, left, right })
    }

    fn prove(&mut self, s: &mut Steps, goal: &Goal) -> Result<Thm> {
        let e = prove(&mut Prover::new(s, &mut self.tools), &self.rings[goal.ring], goal.left, goal.right)?;
        e.thm.ok_or("the sides are the same".into())
    }
}

/// Proves l = r by sorting the summands, if possible into the order that one
/// of the sides has already.
pub(super) fn prove(p: &mut Prover, g: &Ring, l: Tm, r: Tm) -> Result<Equation> {
    if let Some(order) = Order::of(p, g, r) {
        let e = Walk::new(p, g, order).sort(l)?;
        return expect(p, e, r);
    }
    if let Some(order) = Order::of(p, g, l) {
        let e = Walk::new(p, g, order).sort(r)?;
        let e = expect(p, e, l)?;
        return p.sym(e);
    }
    let a = Walk::new(p, g, Order::default()).sort(l)?;
    let order = Order::of(p, g, a.to).ok_or("not in order")?;
    let b = Walk::new(p, g, order).sort(r)?;
    let b = expect(p, b, a.to)?;
    let b = p.sym(b)?;
    p.trans(a, b)
}

fn expect(p: &mut Prover, e: Equation, right: Tm) -> Result<Equation> {
    if p.alpha_eq(e.to, right) {
        Ok(e)
    } else {
        Err("the summands have other forms".into())
    }
}
