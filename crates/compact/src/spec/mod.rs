//! Contracts relating the executable reader and writer to HOLTrace-c.
//! The abstract grammar and evaluation are defined in holtrace-spec.
#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
pub use verify::compact_wire::contract::{next_record, start_reader};

#[cfg(all(feature = "checker", verus_keep_ghost))]
pub use verify::spec::{canonical_result, checked_conversion, compact_validation_result, compaction_result, expansion_result};

#[cfg(feature = "convert")]
pub(crate) mod writer;
