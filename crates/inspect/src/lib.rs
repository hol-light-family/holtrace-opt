//! HOL Light's kernel, for proofs that are data.
//!
//! A [`Proof`] is an append-only list of inferences together with the table
//! of the [`Terms`] they mention. An inference can only be appended by the
//! kernel rule it names, which computes the conclusion and the hypotheses.
//! So whatever a caller does, theorem `i` of a proof is a theorem, and a
//! wrong rewrite can only fail or give a different theorem.
//!
//! The inference rules are those of HOL Light.

mod extract;
pub mod join;
pub mod piece;
mod proof;
pub mod sets;
mod terms;
pub mod util;

pub use proof::{Error, Proof, Result, Rule, Thm};
pub use terms::{Hyps, Name, Term, Terms, Tm, Ty, Type, NO_HYPS};
