//! The assumptions that the replayer has in scope.

use inspect::util::FastMap;
use inspect::{Hyps, Proof, Tm};

/// How far to look for one.
const DEPTH: usize = 200;

#[derive(Default)]
pub struct Scope {
    /// as they are written, outermost first
    terms: Vec<Tm>,
    /// without bound names, and how often each one is there
    nameless: FastMap<Tm, u32>,
}

impl Scope {
    pub fn open(&mut self, p: &mut Proof, t: Tm) {
        self.terms.push(t);
        *self.nameless.entry(p.alpha(t)).or_default() += 1;
    }

    /// Ends the innermost scope.
    pub fn close(&mut self, p: &mut Proof) {
        let Some(t) = self.terms.pop() else { return };
        let t = p.alpha(t);
        let count = self.nameless.remove(&t).unwrap_or(0);
        if count > 1 {
            self.nameless.insert(t, count - 1);
        }
    }

    /// The number of scopes between here and that of `t`, if it can be named.
    pub fn position(&self, t: Tm) -> Option<usize> {
        self.terms.iter().rev().take(DEPTH).position(|&x| x == t)
    }

    /// Are all of these hypotheses in scope?
    pub fn has_all(&self, p: &Proof, h: Hyps) -> bool {
        p.hyps(h).iter().all(|t| self.nameless.contains_key(t))
    }
}
