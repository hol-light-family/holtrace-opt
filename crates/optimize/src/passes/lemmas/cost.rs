//! What an inference costs, as an estimate made before the proof is written.
//!
//! The unit is one byte of the trace. The numbers for lines are averages
//! over traces of several hundred thousand lines; changing any of them by
//! half changes the result by less than 1%, so they are not tuned finely.
//! Two terms matter:
//! - `inference`: what a line costs beyond its bytes. It turns the goal from
//!   bytes (0) towards the number of inferences (large).
//! - `tree`: HOL Light's INST walks the statement as a tree, although it is
//!   stored as a graph. Without a price for that, lemmas about large shared
//!   terms are cheap in bytes and take minutes to replay.

use inspect::util::mix64;
use inspect::Rule;

/// An application or abstraction that is not in the trace yet.
pub const TERM: f64 = 7.5;
/// A pair of an INST.
pub const PAIR: f64 = 5.9;
/// An INST line without its pairs.
pub const INST: f64 = 4.8;

#[derive(Clone, Copy, Debug)]
pub struct Weights {
    /// extra price of every inference
    pub inference: f64,
    /// see [`INST`]
    pub inst: f64,
    /// see [`PAIR`]
    pub pair: f64,
    /// see [`TERM`]
    pub term: f64,
    /// a tree node of an instantiated statement
    pub tree: f64,
    /// looking up one variable occurrence in the list of pairs, for each
    /// pair, relative to a tree node
    pub lookup: f64,
    /// share of the terms of a general form that are really new
    pub general_terms: f64,
}

impl Default for Weights {
    fn default() -> Self {
        Weights { inference: 0.0, inst: INST, pair: PAIR, term: TERM, tree: 0.001, lookup: 0.1, general_terms: 0.1 }
    }
}

impl Weights {
    /// The line of a rule other than INST, without new terms.
    pub fn line(&self, rule: Rule) -> f64 {
        self.inference
            + match rule {
                Rule::Comb | Rule::Abs => 6.8,
                Rule::EqMp => 5.1,
                Rule::Trans => 5.4,
                Rule::Deduct => 5.6,
                Rule::Refl => 3.4,
                Rule::Assume | Rule::Beta => 4.0,
                _ => 6.0,
            }
    }

    /// An INST of a statement with `tree` nodes and `pairs` pairs, whose
    /// variables occur `occurrences` times.
    pub fn inst(&self, pairs: f64, tree: f64, occurrences: f64) -> f64 {
        self.inference + self.inst + self.pair * pairs + self.tree * (tree + self.lookup * pairs * occurrences)
    }
}

/// Estimates the total weight of the *distinct* lines in each derivation.
///
/// The sum over a derivation read as a tree would count shared parts again
/// and again; in proofs with much sharing that is exponentially too large.
/// So each class has a HyperLogLog sketch of the set of classes below it. A
/// class of weight w counts as w / 4 elements.
pub struct Sketches {
    registers: Vec<[u8; REGISTERS]>,
}

const REGISTERS: usize = 64;
const UNIT: f64 = 4.0;

impl Sketches {
    pub fn new(classes: u32) -> Self {
        Sketches { registers: vec![[0; REGISTERS]; classes as usize] }
    }

    pub fn clear(&mut self, c: u32) {
        self.registers[c as usize] = [0; REGISTERS];
    }

    /// Adds the element `id` with a weight to the set of `c`.
    pub fn add(&mut self, c: u32, id: u32, weight: f64) {
        let elements = (weight / UNIT).clamp(1.0, 200.0) as u64;
        for j in 0..elements {
            let h = mix64((id as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (j + 77).wrapping_mul(0xc2b2_ae3d_27d4_eb4f));
            let rank = ((h >> 6) | 1 << 57).trailing_zeros() as u8 + 1;
            let r = &mut self.registers[c as usize][h as usize % REGISTERS];
            *r = rank.max(*r);
        }
    }

    /// Adds the set of `from` to the set of `c`.
    pub fn join(&mut self, c: u32, from: u32) {
        let from = self.registers[from as usize];
        for (r, x) in self.registers[c as usize].iter_mut().zip(from) {
            *r = x.max(*r);
        }
    }

    /// The weight of the set.
    pub fn weight(&self, c: u32) -> f64 {
        let m = REGISTERS as f64;
        let registers = &self.registers[c as usize];
        let sum: f64 = registers.iter().map(|&r| (-(r as f64)).exp2()).sum();
        let empty = registers.iter().filter(|&&r| r == 0).count();
        let mut n = 0.709 * m * m / sum;
        if n < 2.5 * m && empty > 0 {
            n = m * (m / empty as f64).ln();
        }
        UNIT * n
    }
}

/// A set of numbers below 64: metavariables of one class.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct SlotSet(u64);

impl SlotSet {
    pub const MAX: usize = 64;

    pub fn add(&mut self, i: usize) {
        assert!(i < Self::MAX);
        self.0 |= 1 << i;
    }
    pub fn is_empty(&self) -> bool {
        self.0 == 0
    }
    pub fn len(&self) -> usize {
        self.0.count_ones() as usize
    }
    pub fn iter(self) -> impl Iterator<Item = usize> {
        (0..Self::MAX).filter(move |i| self.0 >> i & 1 == 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sketches_count_shared_parts_once() {
        let mut s = Sketches::new(3);
        for i in 0..1000 {
            s.add(1, i, UNIT);
            s.add(2, i, UNIT);
        }
        s.join(1, 2);
        assert_eq!(s.weight(1), s.weight(2));
        assert!((s.weight(1) / UNIT - 1000.0).abs() < 300.0, "{}", s.weight(1));
        s.clear(1);
        assert_eq!(s.weight(1), 0.0);
    }

    #[test]
    fn slot_sets() {
        let mut s = SlotSet::default();
        assert!(s.is_empty());
        s.add(3);
        s.add(60);
        s.add(3);
        assert_eq!(s.len(), 2);
        assert_eq!(s.iter().collect::<Vec<_>>(), [3, 60]);
    }
}
