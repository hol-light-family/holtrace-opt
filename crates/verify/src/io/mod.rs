//! Buffered I/O, verified ordinary-record decoding, statement printing and axiom comparison.
pub mod axioms;
pub mod decode;
pub mod print;
pub mod read;
pub mod validate;
pub mod compact;
pub(crate) mod dispatch;
pub mod conversion;
pub(crate) mod compare;
pub(crate) mod canonical;
