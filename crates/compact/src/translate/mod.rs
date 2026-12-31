//! Chooses short HOLTrace-c expressions from an inspection graph.
//!
//! The checked file converter accepts a candidate after replaying both files
//! and comparing their declarations and named sequents.
//!
//! - `graph.rs` finds derived rules that take several inferences, such as MP.
//! - `ways.rs` lists the ways to write one theorem.
//! - `cost.rs` estimates what they cost and takes the cheapest.
//! - `emit.rs` goes through the proof and writes it. Drafts count what is used
//!   again, which makes the estimates of the next round better.
//! - `table.rs` chooses the rules that `,` finds.
//! - `numerals.rs` finds out how the proof writes numbers.
//! - `macros.rs` takes out what is repeated in the text.

mod assemble;
pub(crate) mod check_compression;
mod cost;
mod document;
mod emit;
mod graph;
mod macros;
mod numerals;
mod pair;
mod scope;
mod table;
#[cfg(test)]
mod tests;
mod ways;

use cost::Prices;
use emit::{Draft, Writer};
use inspect::{Proof, Result, Thm};
use numerals::Numerals;
use table::Habits;
#[cfg(feature = "verify")]
use vstd::prelude::*;
use ways::Source;

/// How many recent theorems `.` finds. The replayer keeps their numbers.
#[cfg_attr(feature = "verify", verus_verify)]
const RECENT: u32 = 1 << 20;

/// Drafts before the final version. The first one has rough prices, and the
/// last one uses the table of rules, as the final version does.
const DRAFTS: u32 = 3;

/// Translates a proof. Only what the named theorems, axioms and definitions
/// need is written.
///
/// Cost: a few passes over the proof, in which each theorem is looked at
/// with its hypotheses and, if it is the instance of another one, with the
/// values and premises of this instance.
pub fn candidate(p: Proof, named: &[(Thm, String)]) -> Result<Vec<u8>> {
    let ids: Vec<Thm> = named.iter().map(|x| x.0).collect();
    let mut s = Source::new(p, &ids);
    let numerals = Numerals::find(&s.p);
    let numerals = numerals.as_ref();
    let mut prices = Prices::new(&s);
    let mut last: Option<Draft> = None;
    for round in 1..=DRAFTS {
        prices.update(&mut s, numerals, last.as_ref());
        let habits = (round < DRAFTS).then(Habits::default);
        let (draft, habits) = Writer::draft(&mut s, &prices, numerals, named, habits)?;
        if let Some(mut h) = habits {
            let by_goal = h.choose(&mut s);
            prices.learn(h, by_goal);
        }
        last = Some(draft);
    }
    let Some(last) = last else { unreachable!("there is a draft") };
    Ok(Writer::finish(&mut s, &prices, numerals, named, &last)?.assemble())
}

/// Compatibility name for the optimizing writer.
pub use candidate as translate;
