//! Which rules `,` should find.
//!
//! A rule in the replayer's table is found by its goal, so its uses do not
//! name it. This helps where a goal tells which rule comes, but the place in
//! the proof does not: macros take care of the rest. And the table finds the
//! most specific rule that fits, so one rule can hide another.
//!
//! A draft writes all rules by their numbers and records where each was
//! used. [`Habits::choose`] replays these uses with candidates for the table
//! and drops those that are not found or that hide others.

use super::ways::Source;
use crate::format::Symbol;
use crate::goal::{Goal, Side};
use crate::net::Use;
use inspect::util::{chain, FastMap, FastSet};
use inspect::Thm;

/// A way to use a rule, and the side of its goal that is known.
pub type Key = (Use, Option<Side>);

/// A place in a proof: an operand of a step.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Place(u64);

impl Place {
    /// the start of an expression
    pub const START: Place = Place(0);

    /// The operand with this number of a step, given by its symbol and, if
    /// it uses a theorem as a rule, that theorem.
    pub fn new(symbol: Symbol, lemma: Option<Thm>, operand: u32) -> Place {
        let step = (symbol.op.letter() as u64) << 32 | symbol.number as u64;
        Place(chain(chain(step, lemma.map_or(0, |i| i as u64 + 1)), operand as u64))
    }
}

/// What a draft tells about the uses of rules.
#[derive(Default)]
pub struct Habits {
    /// for each place, how often it used a rule, and which
    places: FastMap<Place, (u32, FastMap<Use, u32>)>,
    /// for each way of use, the bits to name the rule in all its uses, and
    /// how many there are
    bits: FastMap<Key, (f64, u32)>,
    /// all uses whose goal could find the rule, in order
    log: Vec<(Goal, Key, f32)>,
}

/// The most bits that one name can cost.
const MAX_BITS: f64 = 12.0;

/// What happens to the uses of one rule in a trial.
#[derive(Default, Clone, Copy)]
struct Trial {
    /// bits saved, less a penalty for each use that is not found
    saved: f32,
    found: u32,
    missed: u32,
    /// uses of other rules for which this one was found
    hidden: u32,
}

impl Habits {
    /// A use at this place, for this goal. Counts the bits that an adaptive
    /// code needs to name the rule there.
    pub fn record(&mut self, place: Place, key: Key, goal: Goal) {
        let (total, rules) = self.places.entry(place).or_default();
        let count = rules.entry(key.0).or_default();
        let bits = -((*count as f64 + 0.05) / (*total as f64 + 0.5)).log2();
        let bits = bits.min(MAX_BITS);
        *count += 1;
        *total += 1;
        let sum = self.bits.entry(key).or_default();
        *sum = (sum.0 + bits, sum.1 + 1);
        if key.1.is_some() {
            self.log.push((goal, key, bits as f32));
        }
    }

    /// The mean number of bits to name a rule that is used in this way.
    pub fn mean_bits(&self, key: Key) -> Option<f32> {
        self.bits.get(&key).map(|&(bits, n)| (bits / n as f64) as f32)
    }

    /// Chooses the rules for the table. It leaves the table empty.
    ///
    /// Cost: replays the log a few times, each time with one search in the
    /// table for each use of a candidate.
    pub fn choose(&mut self, s: &mut Source) -> FastSet<Key> {
        let mut candidates: FastSet<Key> = self.bits.iter().filter(|(k, b)| k.1.is_some() && b.1 > 1).map(|(&k, _)| k).collect();
        // First drop rules that hide others more often than they are found.
        for _ in 0..5 {
            let trials = self.try_table(s, &candidates);
            candidates.retain(|k| trials.get(k).is_none_or(|t| t.hidden <= t.found));
        }
        // Then drop rules that their goals do not find often enough.
        let mut trials = FastMap::default();
        for share in [0.3, 0.5, 0.8, 0.9] {
            trials = self.try_table(s, &candidates);
            candidates.retain(|k| trials.get(k).is_some_and(|t| t.found > 0 && t.found as f32 >= share * (t.found + t.missed) as f32));
        }
        s.table.clear();
        self.log = vec![];
        // Of these, keep those that the place does not tell.
        candidates.retain(|k| {
            let (bits, uses) = self.bits[k];
            bits / uses as f64 > 1.0 && bits > 40.0 && trials.get(k).is_some_and(|t| t.saved > 24.0)
        });
        candidates
    }

    /// Replays all uses with a table for these rules. The first use of each
    /// one enters it.
    fn try_table(&self, s: &mut Source, candidates: &FastSet<Key>) -> FastMap<Key, Trial> {
        s.table.clear();
        let mut entered: FastSet<Key> = FastSet::default();
        let mut trials: FastMap<Key, Trial> = FastMap::default();
        for &(goal, key, bits) in &self.log {
            if !candidates.contains(&key) {
                continue;
            }
            if entered.insert(key) {
                s.table.enter(&mut s.p, key.0, goal);
                continue;
            }
            let found = s.table.find(&mut s.p, goal);
            let trial = trials.entry(key).or_default();
            if found == Some(key.0) {
                trial.saved += bits;
                trial.found += 1;
            } else {
                trial.saved -= 3.0;
                trial.missed += 1;
                if let Some(other) = found {
                    trials.entry((other, key.1)).or_default().hidden += 1;
                }
            }
        }
        trials
    }
}
