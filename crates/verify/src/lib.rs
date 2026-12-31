//! A HOL Light kernel that replays traces, for an independent second check of a
//! shortened proof.
//!
//! `validate` replays one trace with a kernel independent of the rewrite passes.
//! It returns the axioms, definitions and theorems of that trace.
//! `io/print.rs` shows them as text. `compare` replays two traces, and
//! compares what they say. The files are read as they are, raw or pruned, with
//! claims or without.
//!
//! The file and comparison contracts are in `spec`. They refer to HOL and
//! the two file semantics in `holtrace-spec`. The streaming implementations
//! are in `io`, `compact` evaluates proof expressions, and `kernel` implements
//! primitive inference. The lemmas relating these implementations to the
//! contracts live in `proof`.
//!
//! An ordinary `cargo build` ignores specifications and proofs. To check
//! them again: `cargo verus verify --locked` in this directory, with a Verus
//! release that fits the version of `vstd` pinned by the workspace.
//!
//! An ordinary validation can report a capacity limit when a table index
//! or a memoization counter runs out of range.
//!
//! With default features disabled, [`compact_wire`] supplies the compact
//! record reader and number codec on their own.
// the code is written in the subset that Verus can verify
#![allow(clippy::all)]
// much is used by the proofs only
#![allow(non_snake_case, non_shorthand_field_patterns, unused)]

#[cfg(feature = "checker")]
mod claims;
#[cfg(feature = "checker")]
mod compact;
#[cfg(feature = "checker")]
mod io;
#[cfg(feature = "checker")]
mod kernel;
#[cfg(feature = "checker")]
mod proof;
#[cfg(feature = "checker")]
pub mod spec;

pub mod compact_wire;
#[cfg(feature = "wire-proof")]
#[doc(hidden)]
pub use holtrace_spec::compact::compression as compact_compression;

#[cfg(feature = "checker")]
pub use kernel::capacity::{Capacity,CapacityTable};
#[cfg(feature = "checker")]
pub use io::canonical::*;
#[cfg(feature = "checker")]
pub use io::axioms::*;
#[cfg(feature = "checker")]
pub use io::print::Valid;
#[cfg(feature = "checker")]
pub use claims::validate::{NameError, ReadError};
#[cfg(feature = "checker")]
pub use io::validate::*;
#[cfg(feature = "checker")]
pub use io::compact::*;
#[cfg(feature = "checker")]
pub use io::conversion::{check_conversion, compact_bytes, ConversionError};
#[cfg(feature = "checker")]
pub use spec::*;

#[cfg(feature = "checker")]
vstd::prelude::verus! {
/// Why a check does not say yes.
#[derive(Debug, PartialEq)]
pub enum Refusal {
    /// The output does not prove what it should.
    Differs(String),
    /// There is no answer: a file cannot be read or is no trace, the input is
    /// no proof, or it lacks a name that was asked for.
    Unclear(String),
}

}

#[cfg(feature = "checker")]
pub use io::dispatch::{validate, validate_reader, FileError};
#[cfg(feature = "checker")]
pub use io::read::list_names as names;

#[cfg(feature = "checker")]
pub use io::compare::*;
