//! Shortens HOL proof traces.
//!
//! A trace is read into a [`inspect::Proof`]. A [pass](pass::Pass) appends
//! inferences that prove the same theorems in fewer steps and returns an
//! [`Outline`](outline::Outline) that points to them; [`outline::compact`]
//! then drops what is not needed any more. [`pipeline`] runs a configured
//! list of passes and keeps what is shorter.

pub mod analysis;
#[cfg(test)]
mod base_tests;
pub mod config;
pub mod convert;
pub mod families;
pub mod merge;
#[cfg(test)]
mod merge_tests;
pub mod outline;
pub mod pass;
pub mod passes;
pub mod pipeline;
#[cfg(test)]
mod pipeline_tests;
pub mod random;
pub mod rebuild;
pub mod slices;
pub mod split;
#[cfg(test)]
mod testing;
pub mod theory;
pub mod trace;

pub use inspect;
