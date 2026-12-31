//! Proves theorems again from their statements alone.
//!
//! HOL Light's decision procedures normalise both sides of a statement step
//! by step, and record every step. Many of these statements have a much
//! shorter proof, which one can see once the whole statement is known. A
//! *theory* ([`Theory`]) is about statements of one kind: it decides whether
//! it can prove a statement, and proves it. It does not look at the old proof.
//!
//! | theory | statements |
//! |---|---|
//! | [`sums`] | `l = r` over num, int or real, where l and r are the same polynomial |
//! | [`transforms`] | `(l == r) (mod n)` for a literal n, where l is a nested linear form and r a sum of powers |
//! | [`congruence`] | `(l == r) (mod n)` for a literal n, where l and r are the same linear form modulo n |
//! | [`linear`] | formulas about num, int or real that follow from linear inequalities |
//! | [`bits`] | `l = r` between words, where shifts, rotations and bitwise operators give the same bits |
//!
//! All the rest is common to the theories. The driver in this file goes
//! through the theorems from the last one to the first. It counts the
//! inferences that only this theorem needs (`gain`), asks the theories for
//! a proof with fewer, and keeps it if it says the same. Theorems for which this
//! fails get a second chance as a group (`together`). A pass is a list of
//! theories.
//!
//! The cost of a new proof is counted, not estimated: a theory makes its
//! inferences with `Steps`, which stops it when it has made as many as the
//! old proof has. Inferences for a law or a rule do not count at that point,
//! because many proofs share them. At the end, new proofs that save too little
//! for the cost of these laws and rules are dropped (`settle`).
//!
//! **To add a theory:** implement [`Theory`] and put its [`Open`] function
//! into the list of a pass. The laws that it needs come from `laws.ml`
//! (`laws`). It should derive a rule for each step that it repeats, on
//! variables, and use it with one INST and one cut for each premise.
//!
//! Soundness: all steps are kernel rules, so a theory that is wrong gives no
//! theorem or another one. The driver compares each new theorem with the old
//! one. A new proof uses only older theorems than the one it replaces, so
//! there is no circle. The laws add no axioms and no definitions.
//!
//! Cost: one look at each theorem with enough inferences of its own, plus the
//! attempts to prove it. Often each part of a proof is a theorem that a theory
//! could try. After a failure for a theorem that needs n inferences, those
//! which only it needs are tried up to a size of 0.9 n; so each inference is
//! looked at in O(log n) attempts, and an attempt stops when it gets longer
//! than the old proof.

mod bare_numerals;
pub mod bits;
pub mod congruence;
mod gain;
mod laws;
pub mod linear;
mod numerals;
mod settle;
mod steps;
pub mod sums;
#[cfg(test)]
mod tests;
mod together;
pub mod transforms;

use crate::analysis::dominators;
use crate::outline::Outline;
use crate::pass::{Context, Counts, OptionSpec, Pass, Value};
use crate::rebuild::{Rebuild, Rewrite};
use gain::Uses;
use inspect::util::{FastSet, NONE};
use inspect::{Proof, Result, Thm};
use laws::{is_given, Laws};
use settle::{worthwhile, Group};
use steps::{Sequent, Steps};
use together::prove_together;

/// Statements of one kind, and a way to prove them.
pub trait Theory {
    /// A statement that the theory can prove, with what it knows about it.
    type Goal;

    /// Names for the report: the theorems tried, and those proved again.
    const TRIED: &'static str;
    const PROVED: &'static str;

    /// Reads the statement of theorem `i`. None if the theory cannot prove
    /// it. The driver asks this for theorems of all kinds.
    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Self::Goal>;

    /// Did it take long to see that the last answer of `goal` is None? Then the
    /// driver leaves out most parts of the theorem, as after a failed proof.
    fn was_costly(&self) -> bool {
        false
    }

    /// Proves the statement. This fails when `s` has counted more inferences
    /// than the old proof has.
    fn prove(&mut self, s: &mut Steps, goal: &Self::Goal) -> Result<Thm>;

    /// More numbers for the report.
    fn report(&self, _counts: &mut Counts) {}
}

/// Prepares a theory for a proof. It gets the theorems that are worth a try,
/// the last one first. The answer is None if the proof has no such
/// statements, or lacks the definitions that the laws of the theory need.
pub type Open = fn(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>>;

/// A pass that proves the statements of some theories again.
pub struct Reprove {
    name: &'static str,
    about: &'static str,
    theories: &'static [Open],
}

pub static SUMS: Reprove = Reprove {
    name: "sums",
    about: "proves equations between long sums again in one walk; helps proofs with weighted sums of many terms",
    theories: &[sums::open],
};

pub static CONGRUENCE: Reprove = Reprove {
    name: "congruence",
    about: "proves congruences between nested linear forms again, with coefficients reduced at every level; helps proofs about number theoretic transforms",
    theories: &[congruence::open],
};

pub static TRANSFORMS: Reprove = Reprove {
    name: "transforms",
    about: "proves again that a nested linear form is a sum of powers; helps proofs about number theoretic transforms",
    theories: &[transforms::open],
};

pub static LINEAR: Reprove = Reprove {
    name: "linear",
    about: "proves statements about numbers again from the inequalities that matter; helps proofs that call a decision procedure with many assumptions",
    theories: &[linear::open],
};

pub static REPROVE: Reprove = Reprove {
    name: "reprove",
    about: "`sums`, `transforms`, `congruence`, `linear` and `bits` in one pass, which takes less time than one after the other",
    theories: &[sums::open, transforms::open, congruence::open, linear::open, bits::open],
};

pub static BITS: Reprove = Reprove {
    name: "bits",
    about: "proves equations between words with the same bits again; helps proofs about code that shifts, rotates and combines words",
    theories: &[bits::open],
};

pub static BARE_NUMERALS: Reprove = Reprove {
    name: "numerals",
    about: "evaluates binary numerals in digit chunks and reuses earlier powers",
    theories: &[bare_numerals::open],
};

/// A new proof must save more than this. The rest is its share of the rules.
const MARGIN: u32 = 4;

/// New proofs must save more than this many times what their laws and rules
/// cost. The later passes shorten old proofs, too: they would find most of what
/// a few new proofs save, but the laws would stay.
const WORTH: u64 = 2;

impl Pass for Reprove {
    fn name(&self) -> &'static str {
        self.name
    }
    fn about(&self) -> &'static str {
        self.about
    }
    fn options(&self) -> &'static [OptionSpec] {
        &[OptionSpec {
            name: "min_size",
            default: Value::Int(64),
            about: "leave theorems alone whose proof has fewer inferences of its own",
        }]
    }

    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let instead = self.plan(p, o, cx)?;
        if instead.iter().all(|&i| i == NONE) {
            return Ok(o.clone());
        }
        let (new, counts) = Rebuild::new(p).finish(&mut Replace(instead), o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// Uses the new proofs.
struct Replace(Vec<Thm>);

impl Rewrite for Replace {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        match self.0.get(i as usize) {
            Some(&new) if new != NONE => r.image(self, new).map(Some),
            _ => Ok(None),
        }
    }
}

/// A theory at work, and the theorems that it has proved again.
struct Entry {
    theory: Box<dyn AnyTheory>,
    /// its place in the list of the pass
    number: usize,
    replaced: Vec<Replaced>,
    /// theorems whose new proof would be longer than their part of the old one
    failed: Vec<Thm>,
}

/// Theorems with new proofs that count together, and how many inferences these
/// save.
struct Replaced {
    theorems: Vec<Thm>,
    saved: u64,
}

impl Reprove {
    /// Appends new proofs, and returns which theorem has which.
    fn plan(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Vec<Thm>> {
        let min_size = cx.int("min_size").clamp(1, u32::MAX as i64) as u32;
        let mut uses = Uses::new(p, o);
        let tree = dominators(p, o);
        let mut s = Steps::new(p);
        let candidates: Vec<Thm> = (0..s.old).rev().filter(|&i| tree.owned(i) >= min_size && !is_given(s.rule(i))).collect();
        let laws = Laws::new(&mut s)?;
        let mut entries = vec![];
        for (number, open) in self.theories.iter().enumerate() {
            s.set_theory(number);
            let theory = open(&mut s, &laws, &candidates)?;
            entries.extend(theory.map(|theory| Entry { theory, number, replaced: vec![], failed: vec![] }));
        }

        // for each candidate and theory, the size up to which it is tried
        let n = entries.len();
        let mut limits = vec![u32::MAX; candidates.len() * n];
        for (at, &i) in candidates.iter().enumerate() {
            if cx.late() {
                break;
            }
            // the theorem that needs this one, if there is only one
            let above = tree.parent(i).and_then(|d| candidates.binary_search_by(|c| d.cmp(c)).ok());
            for (k, e) in entries.iter_mut().enumerate() {
                if !uses.is_old_used(i) {
                    break;
                }
                let limit = above.map_or(u32::MAX, |d| limits[d * n + k]);
                let owned = tree.owned(i);
                s.set_theory(e.number);
                limits[at * n + k] = if owned > limit {
                    limit
                } else {
                    match e.theory.attempt(&mut s, &mut uses, i, min_size, &mut cx.counts) {
                        Outcome::Other => limit,
                        Outcome::Saved(n) => {
                            e.replaced.push(Replaced { theorems: vec![i], saved: n as u64 });
                            limit
                        }
                        // A part that is no longer than half of the whole may
                        // still win if the whole did not. If the whole has no
                        // such proof, it is the parts that may.
                        Outcome::TooLong => {
                            e.failed.push(i);
                            limit.min(owned / 2)
                        }
                        Outcome::Unproved => limit.min((owned as f64 * 0.9) as u32),
                    }
                };
            }
        }
        for e in &mut entries {
            s.set_theory(e.number);
            let groups = prove_together(&mut s, &mut uses, &mut *e.theory, &e.failed);
            e.replaced.extend(groups.into_iter().map(|(theorems, saved)| Replaced { theorems, saved }));
        }
        settle(&mut s, &mut uses, &mut entries);
        for e in &entries {
            e.theory.report(&mut cx.counts);
            cx.counts.add_many(e.theory.names().1, e.replaced.iter().map(|r| r.theorems.len() as u64).sum());
            cx.counts.add_many("inferences saved", e.replaced.iter().map(|r| r.saved).sum());
        }
        Ok(uses.into_new_proofs())
    }
}

/// Takes back the new proofs that save less than [`WORTH`] times the laws and
/// rules that only they need. A law costs nothing if the old proof has it.
fn settle(s: &mut Steps, uses: &mut Uses, entries: &mut [Entry]) {
    let laws: Vec<Thm> = (s.old..s.len()).filter(|&i| s.is_shared(i)).collect();
    let laws: FastSet<Sequent> = laws.into_iter().map(|i| s.sequent(i)).collect();
    let used: Vec<Thm> = (0..s.old).filter(|&i| uses.is_old_used(i)).collect();
    let given: FastSet<Sequent> = used.into_iter().map(|i| s.sequent(i)).filter(|q| laws.contains(q)).collect();
    let new = |r: &Replaced| Group { new: r.theorems.iter().map(|&i| uses.instead(i)).collect(), saved: r.saved };
    let groups: Vec<Group> = entries.iter().flat_map(|e| &e.replaced).map(new).collect();
    let mut keep = worthwhile(s, &groups, WORTH, |q| given.contains(q)).into_iter();
    for e in entries {
        e.replaced.retain(|r| {
            let keep = keep.next().unwrap_or(true);
            if !keep {
                r.theorems.iter().for_each(|&i| uses.forget(i));
            }
            keep
        });
    }
}

/// A [`Theory`], for a list of theories with different goals.
pub trait AnyTheory {
    /// Tries to replace the proof of theorem `i`.
    fn attempt(&mut self, s: &mut Steps, uses: &mut Uses, i: Thm, min_size: u32, counts: &mut Counts) -> Outcome;
    /// Another proof of theorem `i` with at most `budget` inferences.
    fn prove_again(&mut self, s: &mut Steps, i: Thm, budget: u32) -> Option<Thm>;
    /// See [`Theory::TRIED`] and [`Theory::PROVED`].
    fn names(&self) -> (&'static str, &'static str);
    fn report(&self, counts: &mut Counts);
}

pub enum Outcome {
    /// a statement of another kind, or one with a short proof
    Other,
    /// It has a new proof, with so many inferences less.
    Saved(u32),
    /// The new proof is no shorter.
    TooLong,
    Unproved,
}

impl<T: Theory> AnyTheory for T {
    fn attempt(&mut self, s: &mut Steps, uses: &mut Uses, i: Thm, min_size: u32, counts: &mut Counts) -> Outcome {
        let Some(goal) = self.goal(s, i) else {
            return if self.was_costly() { Outcome::Unproved } else { Outcome::Other };
        };
        let owned = uses.owned(s, i);
        if owned < min_size {
            return Outcome::Other;
        }
        counts.add(T::TRIED);
        let new = prove(self, s, i, &goal, owned);
        if let Some(saved) = new.and_then(|new| uses.replace(s, i, new, MARGIN)) {
            Outcome::Saved(saved)
        } else if new.is_some() || s.exhausted() {
            Outcome::TooLong
        } else {
            Outcome::Unproved
        }
    }

    fn prove_again(&mut self, s: &mut Steps, i: Thm, budget: u32) -> Option<Thm> {
        let goal = self.goal(s, i)?;
        prove(self, s, i, &goal, budget)
    }

    fn names(&self) -> (&'static str, &'static str) {
        (T::TRIED, T::PROVED)
    }

    fn report(&self, counts: &mut Counts) {
        Theory::report(self, counts);
    }
}

fn prove<T: Theory>(theory: &mut T, s: &mut Steps, i: Thm, goal: &T::Goal, budget: u32) -> Option<Thm> {
    s.start(i, budget);
    theory.prove(s, goal).ok().filter(|&new| s.proves(new, i))
}
