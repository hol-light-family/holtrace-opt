//! Formulas about numbers that follow from linear inequalities.
//!
//! `x + 8 <= y, y < z |- ~(z = x)` is a theorem of linear arithmetic. HOL Light
//! refutes the negation: it takes all hypotheses into account, splits every
//! disjunction among them, and refutes each case on its own. A disjunction
//! that has nothing to do with the statement doubles the length of the proof.
//! This theory looks for the inequalities that matter, with factors that make
//! their sum the statement or false (`search`), and proves that alone
//! (`prove`). It splits a disjunction only if there is a solution that
//! violates it.
//!
//! The formulas are about natural numbers, integers or reals. Products of
//! variables, and terms with other operators, count as variables.
//!
//! Cost: for each theorem with such a statement one run of the simplex method
//! for each hypothesis about numbers, and up to three for each disjunction.

mod forms;
mod language;
mod prove;
mod rational;
mod search;
mod simplex;
#[cfg(test)]
mod tests;

use super::laws::Laws;
use super::steps::Steps;
use super::sums::{self, Ring};
use super::{AnyTheory, Theory};
use crate::pass::Counts;
use forms::Forms;
use inspect::util::FastMap;
use inspect::{Result, Rule, Thm, Tm};
use language::{Language, Signed, View};
use prove::{Builder, Rules};
use search::{Fact, Reader, Refutation, Search};

/// Theorems with more hypotheses are left alone.
const MAX_HYPOTHESES: usize = 400;

/// Operations with fractions after which a failure is costly: some
/// milliseconds. A refutation of many cases can have thousands of theorems,
/// one inside the other, with hundreds of inequalities each.
const COSTLY: u64 = 100_000;

struct Linear {
    language: Language,
    rules: Rules,
    names: Vec<&'static str>,
    rings: Vec<Ring>,
    sums: sums::Tools,
    forms: Forms,
    /// statements about numbers for which there is a counterexample
    others: u64,
    /// the work for the last statement, if there is a counterexample
    work: u64,
}

/// A theorem, as facts that contradict each other. The first one is the
/// negation of its conclusion.
struct Goal {
    facts: Vec<Fact>,
    refutation: Refutation,
    conclusion: Tm,
}

/// There are no inequalities without numerals.
pub fn open(s: &mut Steps, laws: &Laws, _: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>> {
    let Some((rings, sums)) = sums::tools(s, laws) else { return Ok(None) };
    let sharing = s.set_sharing(true);
    let theory = Linear::new(s, laws, rings, sums);
    s.set_sharing(sharing);
    Ok(theory.ok().map(|t| Box::new(t) as Box<dyn AnyTheory>))
}

impl Linear {
    fn new(s: &mut Steps, laws: &Laws, rings: Vec<(&'static str, Ring)>, sums: sums::Tools) -> Result<Linear> {
        // a number type without its relations is of no use
        let mut good = vec![];
        for (name, ring) in rings {
            if let Ok(l) = Language::new(laws, s, &[name]) {
                good.push((name, ring, l.relations(0).whole));
            }
        }
        if good.first().is_none_or(|g| g.0 != "num") {
            return Err("no relations between natural numbers".into());
        }
        let names: Vec<&'static str> = good.iter().map(|g| g.0).collect();
        let language = Language::new(laws, s, &names)?;
        let rules = Rules::new(laws, s, &good.iter().map(|g| (g.0, g.2)).collect::<Vec<_>>())?;
        let rings = good.into_iter().map(|g| g.1).collect();
        Ok(Linear { language, rules, names, rings, sums, forms: Forms::default(), others: 0, work: 0 })
    }

    /// Looks for inequalities from which the statement follows.
    fn read(&mut self, s: &mut Steps, hyps: &[Tm], conclusion: Tm) -> Option<Goal> {
        let formula = self.language.signed(s, conclusion);
        let hyps: Vec<Signed> = hyps.iter().map(|&h| self.language.signed(s, h)).collect();
        // false follows from the hypotheses
        let says = if conclusion == self.language.falsity { &hyps[..] } else { std::slice::from_ref(&formula) };
        if !says.iter().any(|&f| self.is_about_numbers(s, f)) {
            return None;
        }
        let assumptions: Vec<Signed> = std::iter::once(self.language.opposite(s, formula)).chain(hyps).collect();
        let digits = self.sums.numerals.digits;
        let mut reader = Reader { s, digits, language: &self.language, rings: &self.rings, forms: &mut self.forms };
        let mut search = Search::new(&mut reader);
        let refutation = search.refute(&assumptions);
        let work = search.work();
        let facts = search.facts;
        self.work = if refutation.is_none() { work } else { 0 };
        self.others += refutation.is_none() as u64;
        Some(Goal { facts, refutation: refutation?, conclusion })
    }

    /// Does the formula say something about numbers?
    fn is_about_numbers(&self, s: &Steps, f: Signed) -> bool {
        match self.language.view(s, f) {
            View::Atom(..) => true,
            View::Same(_, f) => self.is_about_numbers(s, f),
            View::Both(parts) => parts.iter().any(|p| self.is_about_numbers(s, p.1)),
            View::Either(pairs) => pairs[0].iter().any(|p| self.is_about_numbers(s, p.1)),
            View::True | View::False | View::Other => false,
        }
    }
}

impl Theory for Linear {
    type Goal = Goal;
    const TRIED: &'static str = "statements about inequalities tried";
    const PROVED: &'static str = "statements about inequalities proved again";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Goal> {
        self.work = 0;
        if matches!(s.rule(i), Rule::Refl | Rule::Assume | Rule::Beta) {
            return None;
        }
        let hyps: Vec<Tm> = s.hyps(s.hyps_id(i)).to_vec();
        if hyps.len() > MAX_HYPOTHESES {
            return None;
        }
        let hyps: Vec<Tm> = hyps.into_iter().map(|h| s.named(h)).collect();
        self.read(s, &hyps, s.concl(i))
    }

    fn was_costly(&self) -> bool {
        self.work > COSTLY
    }

    fn prove(&mut self, s: &mut Steps, goal: &Goal) -> Result<Thm> {
        let digits = self.sums.numerals.digits;
        let mut reader = Reader { s, digits, language: &self.language, rings: &self.rings, forms: &mut self.forms };
        let mut b = Builder {
            r: &mut reader,
            rules: &self.rules,
            sums: &mut self.sums,
            names: &self.names,
            facts: &goal.facts,
            proved: FastMap::default(),
        };
        b.conclusion(goal.conclusion, &goal.refutation)
    }

    fn report(&self, counts: &mut Counts) {
        counts.add_many("statements about numbers that are not linear", self.others);
    }
}
