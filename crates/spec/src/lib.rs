//! Specification of higher-order logic (HOL), of the HOLTrace file formats, and
//! of the conversions between them, in the specification language of Verus.
//!
//! Nothing here runs. The definitions say which sequents are theorems, which
//! files are valid and what a valid file proves. The proofs relate these
//! definitions to each other. `crates/verify` and `crates/compact` prove that
//! their programs meet them.
//!
//! # Layers
//!
//! - [`hol`] defines the theorems of HOL, without mention of files.
//! - [`trace`] defines the effect of trace lines after decoding, as steps on
//!   tables of types, terms and theorems, and relates it to [`hol`].
//! - [`v1`] reads the bytes of a HOLTrace 1 file as such lines.
//! - [`compact`] defines the bytes and the evaluation of HOLTrace-c files.
//! - [`conversion`] relates files in the two formats.
//! - [`spelling`] has the numbers and names that both formats share.
//! - [`presentation`] defines the text that `holtrace-opt validate` prints.
//!
//! `README.md` in this directory lists the main definitions and theorems.
#![allow(clippy::all)]
#![allow(non_snake_case, non_shorthand_field_patterns, unused)]

pub mod hol;
pub mod trace;
pub mod spelling;
pub mod v1;
pub mod compact;
pub mod conversion;
pub mod presentation;
