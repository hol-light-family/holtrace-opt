//! Compact HOL proof files, their byte grammar, and conversions to HOLTrace 1.
//!
//! [`reader`] decodes records and [`format`](mod@format) describes their symbols.
#![cfg_attr(
    feature = "checker",
    doc = "
[`compact_bytes`] converts an ordinary file, optionally using a proposed
shorter encoding. [`expand_compact_bytes`] writes either ordinary dialect.
Both preserve the input declarations and named HOL sequents on success.
[`validate_compact_bytes`] checks a compact file and its requested names."
)]
#![cfg_attr(
    feature = "convert",
    doc = "
[`translate::candidate`] proposes compact bytes from an in-memory proof.
[`replay::inspect_proof`] collects the inferences into an inspection graph."
)]

#[cfg(feature = "verify")]
mod proof;
#[cfg(feature = "verify")]
pub mod spec;

#[cfg(feature = "convert")]
mod cursor;
#[cfg(feature = "convert")]
mod eval;
#[cfg(feature = "convert")]
pub mod goal;
#[cfg(feature = "convert")]
pub mod lemma;
#[cfg(feature = "convert")]
pub mod net;
#[cfg(feature = "convert")]
pub mod order;
#[cfg(feature = "convert")]
mod recent;
#[cfg(feature = "convert")]
mod refs;
#[cfg(feature = "convert")]
pub mod rename;
#[cfg(feature = "convert")]
pub mod replay;
#[cfg(feature = "convert")]
pub mod rules;
#[cfg(feature = "convert")]
pub mod translate;

pub use verify::compact_wire::{format, reader};

/// Checked file conversion and validation on the original input bytes.
#[cfg(feature = "checker")]
pub use verify::{
    canonical_compact_bytes, check_conversion, compact_bytes, expand_compact_bytes, validate_compact_bytes, CanonicalError, Capacity,
    CapacityTable, CompactValidationError, ConversionError, ExpandError, NameError, OrdinaryRows, OrdinaryWriteError, ReadError, Valid,
    ValidationError,
};
