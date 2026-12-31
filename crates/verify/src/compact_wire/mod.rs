//! Compact wire symbols, number spelling, and the streaming byte reader.
#![allow(unexpected_cfgs)]
pub mod format;
pub mod number;
pub mod reader;

mod bytes;
#[cfg(feature = "wire-proof")]
pub mod contract;
#[cfg(feature = "wire-proof")]
#[doc(hidden)]
pub mod number_proof;
#[cfg(feature = "wire-proof")]
mod reader_proof;

// Retain the original public name for the mathematical wire grammar.
#[cfg(feature = "wire-proof")]
pub use holtrace_spec::compact::wire::*;
