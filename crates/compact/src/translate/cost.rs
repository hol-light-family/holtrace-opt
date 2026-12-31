//! Estimates of what expressions cost, and the choice of the cheapest one.
//!
//! The unit is about a byte of the final file, in which macros make common
//! symbols cheap. The estimates decide the size of the result only.

use super::scope::Scope;
use super::table::{Habits, Key};
use super::ways::{Piece, Source, Ways};
use super::Draft;
use crate::goal::{Goal, Mode};
use crate::translate::numerals::Numerals;
use inspect::util::{Bits, FastSet};
use inspect::{Term, Thm, Tm};

/// A symbol without a number, with a number, and a reference to a theorem
/// that `.` is likely to find, or not.
const SYMBOL: f32 = 1.0;
const SYMBOL_WITH_NUMBER: f32 = 2.0;
const RECALL: f32 = 1.5;
const REFERENCE: f32 = 3.5;

pub struct Prices {
    /// for each theorem the costs for the goals Any, Left, Right and Whole,
    /// first if not all of its hypotheses are in scope, then if they are
    proofs: Vec<[[f32; 4]; 2]>,
    /// for each theorem the user whose proof contains its proof. The others
    /// refer to it.
    writers: Vec<Thm>,
    terms: Vec<f32>,
    /// rules that `,` should find
    pub by_goal: FastSet<Key>,
    /// how well other uses of rules can be predicted; None at the start
    habits: Option<Habits>,
}

impl Prices {
    pub fn new(s: &Source) -> Prices {
        let n = s.p.len() as usize;
        Prices { proofs: vec![[[0.0; 4]; 2]; n], writers: vec![], terms: vec![], by_goal: FastSet::default(), habits: None }
    }

    /// Estimates the costs of all terms and theorems. The last draft tells
    /// which terms are written, and how often, and who writes a theorem.
    ///
    /// Cost: computes all ways to write each theorem, for four goals.
    pub fn update(&mut self, s: &mut Source, numerals: Option<&Numerals>, last: Option<&Draft>) {
        self.price_terms(s, numerals, last);
        self.writers.clone_from(last.map_or(&s.graph.user, |d| &d.writers));
        let mut ways = Ways::default();
        for i in 0..s.p.len() {
            if !s.graph.needed.get(i) {
                continue;
            }
            let is_equation = s.is_equation(i);
            for mode in [Mode::Any, Mode::Left, Mode::Right, Mode::Whole] {
                let has_goal = is_equation || matches!(mode, Mode::Any | Mode::Whole);
                if has_goal {
                    s.ways(i, mode, &mut ways);
                }
                for inside in [false, true] {
                    let place = Context { inside: inside || s.is_closed(i), walk: None };
                    // else it has no sides
                    let cost = if has_goal {
                        self.cheapest(s, &ways, place).0
                    } else {
                        self.proofs[i as usize][inside as usize][Mode::Any as usize]
                    };
                    self.proofs[i as usize][inside as usize][mode as usize] = cost;
                }
            }
        }
    }

    pub fn learn(&mut self, habits: Habits, by_goal: FastSet<Key>) {
        self.habits = Some(habits);
        self.by_goal = by_goal;
    }

    /// A term that occurs more than once costs a reference and its share of
    /// writing it.
    fn price_terms(&mut self, s: &Source, numerals: Option<&Numerals>, last: Option<&Draft>) {
        self.terms.clear();
        for t in 0..s.p.term_count() as Tm {
            let digits = numerals.map_or(0, |n| n.length(t));
            let parts = match s.p.term(t) {
                Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => Some(self.terms[a as usize] + self.terms[b as usize]),
                Term::Lam { body, .. } => Some(self.terms[body as usize]),
                _ => None,
            };
            let price = match (parts, last) {
                (None, _) => 3.0,
                _ if digits > 0 => 1.0 + digits as f32 / 5.0,
                (Some(p), None) => ((1.0 + p) * 0.4 + 2.0).min(12.0),
                (Some(p), Some(d)) => match d.terms.get(&t) {
                    Some(&uses) if uses > 1 => 4.0 + (1.0 + p).min(200.0) / uses as f32,
                    _ => (1.0 + p).min(1e6),
                },
            };
            self.terms.push(price);
        }
    }

    fn term(&self, t: Tm) -> f32 {
        // terms that were made since are rare
        self.terms.get(t as usize).copied().unwrap_or(12.0)
    }

    /// The cheapest way to write a theorem at some place, and its cost.
    pub fn cheapest<'a>(&self, s: &Source, ways: &'a Ways, place: Context) -> (f32, &'a [Piece]) {
        let mut best: (f32, &[Piece]) = (f32::INFINITY, &[]);
        for way in ways.iter() {
            let cost = way.iter().map(|piece| self.piece(s, piece, ways, place)).sum();
            if cost < best.0 {
                best = (cost, way);
            }
        }
        best
    }

    fn piece(&self, s: &Source, piece: &Piece, ways: &Ways, place: Context) -> f32 {
        let assumption = |t| if place.has_in_scope(t) { SYMBOL_WITH_NUMBER } else { self.term(t).max(SYMBOL_WITH_NUMBER) };
        match *piece {
            Piece::Symbol(x) if x.op.has_number() => SYMBOL_WITH_NUMBER,
            Piece::Symbol(_) => SYMBOL,
            Piece::Proof(x, goal) => self.proof(s, x, goal, ways, place),
            Piece::Inside(x, goal) => self.proof(s, x, goal, ways, Context { inside: true, ..place }),
            Piece::Outside(x, goal) => self.proof(s, x, goal, ways, Context { inside: false, ..place }),
            Piece::Lemma(u, side) => {
                let is_known = place.walk.is_some_and(|w| w.written.get(u.lemma));
                if !is_known && self.is_written_by(s, u.lemma, ways) {
                    self.proofs[u.lemma as usize][0][Mode::Any as usize]
                } else {
                    self.rule((u, side))
                }
            }
            Piece::Stays(None) => SYMBOL,
            Piece::Stays(Some(t)) => SYMBOL + assumption(t),
            Piece::Term(t) => self.term(t),
            Piece::Assumption(t) => assumption(t),
            Piece::Type(_) => 3.0,
            Piece::Open(_) | Piece::Close => 0.0,
        }
    }

    /// The proof of theorem `x` as a part of another one.
    fn proof(&self, s: &Source, x: Thm, goal: Goal, ways: &Ways, place: Context) -> f32 {
        let fits = s.fits(x, goal);
        if fits && s.leaf(x, goal.mode()).is_some() {
            return SYMBOL;
        }
        let reference = if fits && goal != Goal::Any { RECALL } else { REFERENCE };
        let is_ours = self.is_written_by(s, x, ways);
        let is_new = place.walk.map_or(is_ours, |w| !w.written.get(x));
        if !is_new {
            return reference;
        }
        let inside = place.inside || place.walk.is_some_and(|w| w.scope.has_all(&s.p, s.p.hyps_id(x)));
        let costs = &self.proofs[x as usize][inside as usize];
        let cost = match goal {
            _ if !fits => costs[Mode::Any as usize] + SYMBOL,
            Goal::Form(_) => costs[Mode::Any as usize],
            _ => costs[goal.mode() as usize],
        };
        if is_ours {
            return cost;
        }
        // Another theorem wrote it so far. If this one is a step of a premise
        // here, the price of the premise counts a reference. So count a
        // reference and what this goal costs more than the best one.
        let least = costs.iter().copied().fold(f32::INFINITY, f32::min);
        reference + cost - least
    }

    /// Is the proof of theorem `x` a part of the proof that has these ways,
    /// rather than of another one?
    fn is_written_by(&self, s: &Source, x: Thm, ways: &Ways) -> bool {
        !s.graph.root.get(x) && ways.inner.contains(&self.writers[x as usize])
    }

    /// Naming a rule, less the symbol before it: cheap if its goal finds it,
    /// or if its place mostly tells which one it is.
    fn rule(&self, key: Key) -> f32 {
        match &self.habits {
            None => 3.0,
            Some(_) if self.by_goal.contains(&key) => -SYMBOL,
            Some(h) => h.mean_bits(key).map_or(3.0, |bits| -SYMBOL + 4.0 * (bits / 12.0).min(1.0)),
        }
    }
}

/// The place where a theorem is to be written.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    /// are all of its hypotheses in scope?
    pub inside: bool,
    /// None if the walk through the proof has not begun
    pub walk: Option<Walk<'a>>,
}

/// What is known at one point of the walk.
#[derive(Clone, Copy)]
pub struct Walk<'a> {
    /// the theorems that exist already
    pub written: &'a Bits,
    pub scope: &'a Scope,
}

impl Context<'_> {
    fn has_in_scope(&self, t: Tm) -> bool {
        self.walk.map_or(self.inside, |w| w.scope.position(t).is_some())
    }
}
