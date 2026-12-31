//! What a new proof of a theorem saves.

use super::steps::Steps;
use crate::outline::Outline;
use inspect::util::NONE;
use inspect::{Proof, Thm};

/// Stands for a theorem that has no proof for the moment.
pub const OPEN: Thm = NONE - 1;

/// How often each inference is used, while some theorems get new proofs.
///
/// Dominators say what only one theorem needs at the start. This count stays
/// exact when proofs change, and it can compare two proofs of a theorem that
/// have parts in common. The laws and rules are left out, because many
/// theorems share them.
pub struct Uses {
    /// how many inferences in use, and results, need each theorem
    count: Vec<u32>,
    /// the new proofs of old theorems, [`OPEN`], or NONE for the old proof
    instead: Vec<Thm>,
    /// all changes since the last call of `keep`
    added: Vec<Thm>,
    removed: Vec<Thm>,
    switched: Vec<(Thm, Thm)>,
    todo: Vec<Thm>,
}

/// A state of [`Uses`] to which one can return.
#[derive(Clone, Copy)]
pub struct Mark {
    added: usize,
    removed: usize,
    switched: usize,
}

/// What theorem `i` needs directly if `instead` stands for it, and how many
/// inferences it is itself.
fn needs<'a>(s: &'a Steps, i: Thm, instead: &'a Thm) -> (&'a [Thm], u32) {
    match *instead {
        NONE => (s.premises(i), 1),
        OPEN => (&[], 0),
        _ => (std::slice::from_ref(instead), 0),
    }
}

impl Uses {
    /// The counts of a compact proof: every inference is used.
    pub fn new(p: &Proof, o: &Outline) -> Self {
        let mut count = vec![0; p.len() as usize];
        for i in 0..p.len() {
            for &j in o.premises(p, i) {
                count[j as usize] += 1;
            }
            if p.rule(i).is_definition() {
                count[i as usize] += 1;
            }
        }
        for (i, _) in &o.named {
            count[*i as usize] += 1;
        }
        let instead = vec![NONE; p.len() as usize];
        Uses { count, instead, added: vec![], removed: vec![], switched: vec![], todo: vec![] }
    }

    /// The new proofs of old theorems, or NONE.
    pub fn into_new_proofs(self) -> Vec<Thm> {
        self.instead
    }

    /// Takes the new proof of theorem `i` back, without counting again.
    pub fn forget(&mut self, i: Thm) {
        self.instead[i as usize] = NONE;
    }

    /// Does something need theorem `i`?
    pub fn is_used(&self, i: Thm) -> bool {
        self.count[i as usize] > 0
    }

    /// What stands for the old theorem `i`: a new proof, [`OPEN`], or NONE for
    /// the old one.
    pub fn instead(&self, i: Thm) -> Thm {
        self.instead[i as usize]
    }

    /// Is the old proof of the old theorem `i` in use?
    pub fn is_old_used(&self, i: Thm) -> bool {
        self.is_used(i) && self.instead(i) == NONE
    }

    /// One more use of each theorem in `todo`. Returns how many inferences
    /// that brings in, or None if they are more than `limit`.
    fn add(&mut self, s: &Steps, limit: u32) -> Option<u32> {
        let mut n = 0;
        while let Some(i) = self.todo.pop() {
            if s.is_shared(i) {
                continue;
            }
            self.added.push(i);
            self.count[i as usize] += 1;
            if self.count[i as usize] == 1 {
                let (needs, own) = needs(s, i, self.instead.get(i as usize).unwrap_or(&NONE));
                self.todo.extend(needs);
                n += own;
                if n > limit {
                    self.todo.clear();
                    return None;
                }
            }
        }
        Some(n)
    }

    /// One use less of each theorem in `todo`. Returns how many inferences
    /// fall away.
    fn drop(&mut self, s: &Steps) -> u32 {
        let mut n = 0;
        while let Some(i) = self.todo.pop() {
            if s.is_shared(i) {
                continue;
            }
            self.removed.push(i);
            self.count[i as usize] -= 1;
            if self.count[i as usize] == 0 {
                let (needs, own) = needs(s, i, self.instead.get(i as usize).unwrap_or(&NONE));
                self.todo.extend(needs);
                n += own;
            }
        }
        n
    }

    /// Lets `to` stand for the old theorem `i`: a new proof, [`OPEN`], or NONE
    /// for the old one. Returns how many inferences that saves. None if more
    /// than `limit` come in; the change must then be undone.
    pub fn switch(&mut self, s: &Steps, i: Thm, to: Thm, limit: u32) -> Option<i64> {
        self.count.resize(s.len() as usize, 0);
        let from = std::mem::replace(&mut self.instead[i as usize], to);
        self.switched.push((i, from));
        if !self.is_used(i) {
            return Some(0);
        }
        // the new proof first: what both have in common then counts for none
        let (new, new_own) = needs(s, i, &to);
        self.todo.extend(new);
        let more = new_own + self.add(s, limit)?;
        let (old, old_own) = needs(s, i, &from);
        self.todo.extend(old);
        let less = old_own + self.drop(s);
        Some(less as i64 - more as i64)
    }

    pub fn mark(&self) -> Mark {
        Mark { added: self.added.len(), removed: self.removed.len(), switched: self.switched.len() }
    }

    /// Returns to an earlier state.
    pub fn undo(&mut self, to: Mark) {
        // in this order, since a use that was added may be among those removed
        for i in self.removed.drain(to.removed..) {
            self.count[i as usize] += 1;
        }
        for i in self.added.drain(to.added..) {
            self.count[i as usize] -= 1;
        }
        for (i, from) in self.switched.drain(to.switched..).rev() {
            self.instead[i as usize] = from;
        }
    }

    /// Makes all changes final.
    pub fn keep(&mut self) {
        self.added.clear();
        self.removed.clear();
        self.switched.clear();
    }

    /// The number of inferences that only the proof of `i` needs, which now
    /// stands for it.
    pub fn owned(&mut self, s: &Steps, i: Thm) -> u32 {
        let mark = self.mark();
        let n = self.switch(s, i, OPEN, 0).unwrap_or(0);
        self.undo(mark);
        n as u32
    }

    /// Lets `new` stand for the old theorem `i` if that saves more than
    /// `margin` inferences. Returns how many it saves.
    pub fn replace(&mut self, s: &Steps, i: Thm, new: Thm, margin: u32) -> Option<u32> {
        let mark = self.mark();
        let saved = self.switch(s, i, new, u32::MAX).filter(|&n| n > margin as i64);
        match saved {
            Some(_) => self.keep(),
            None => self.undo(mark),
        }
        saved.map(|n| n as u32)
    }
}

/// The number of inferences that the results need, laws and rules left out.
#[cfg(test)]
pub fn size(s: &Steps, o: &Outline, uses: &Uses) -> usize {
    let current = |i: Thm| match uses.instead.get(i as usize) {
        Some(&j) if j != NONE => j,
        _ => i,
    };
    let mut todo: Vec<Thm> = o.named.iter().map(|n| n.0).chain((0..s.old).filter(|&i| s.rule(i).is_definition())).collect();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(i) = todo.pop() {
        let i = current(i);
        if !s.is_shared(i) && seen.insert(i) {
            todo.extend(s.premises(i));
        }
    }
    seen.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn savings_are_counted_exactly() {
        let mut replaced = 0;
        for seed in 0..200 {
            let (p, o) = crate::testing::random_proof(seed, 300);
            let mut state = crate::pipeline::State::new(&p, &o).unwrap();
            let o = state.outline.clone();
            let mut uses = Uses::new(&state.proof, &o);
            let mut s = Steps::new(&mut state.proof);
            let mut now = size(&s, &o, &uses);
            assert_eq!(now, s.old as usize);
            for i in (0..s.old).rev() {
                if s.rule(i).is_definition() || !uses.is_used(i) {
                    continue;
                }
                // the same statement from an older theorem, turned round twice
                let Some(old) = (0..i).find(|&j| s.sequent(j) == s.sequent(i)) else { continue };
                s.start(i, 100);
                let new = match s.equation(old) {
                    Ok(e) if seed % 2 == 0 => s.sym(e).and_then(|e| s.sym(e)).unwrap().thm.unwrap(),
                    _ => old,
                };
                let owned = uses.owned(&s, i);
                let saved = uses.replace(&s, i, new, 0);
                let after = size(&s, &o, &uses);
                assert_eq!(uses.is_old_used(i), saved.is_none());
                assert_eq!(now - after, saved.unwrap_or(0) as usize, "seed {seed}, theorem {i}");
                assert!(saved.is_none_or(|n| n <= owned));
                now = after;
                replaced += saved.is_some() as usize;
            }
        }
        assert!(replaced > 100, "only {replaced} replaced");
    }
}
