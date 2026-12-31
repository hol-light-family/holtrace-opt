//! New proofs that only pay together.
//!
//! The old proofs of some theorems can have a long part in common. An example
//! are the words of a state after one round of a cipher: each one is computed
//! from the same intermediate words. Then only a short part of the old proof
//! belongs to one theorem alone, and the theorem keeps its old proof, because a
//! new one would be longer than that part. So do all the others, and the common
//! part stays.
//!
//! So here the theorems of such a group first lose their old proofs, all at
//! once. What falls away is what the new proofs may cost. Then they are proved
//! one after the other. A theorem for which this fails, or whose old proof is
//! cheaper after all, gets it back. The group keeps the new proofs if they save
//! something in total.
//!
//! Cost: linear in the size of the old proof. No inference belongs to two
//! groups, and a group makes no more inferences than it has set free.

use super::gain::{Uses, OPEN};
use super::steps::Steps;
use super::{AnyTheory, MARGIN};
use inspect::util::{FastMap, NONE};
use inspect::Thm;
use std::collections::hash_map::Entry;

/// Proves groups of theorems again for which this has failed one by one. They
/// are sorted, the last one first. Returns for each group the ones with new
/// proofs, and how many inferences these save.
pub fn prove_together(s: &mut Steps, uses: &mut Uses, theory: &mut dyn AnyTheory, failed: &[Thm]) -> Vec<(Vec<Thm>, u64)> {
    let failed: Vec<Thm> = failed.iter().copied().filter(|&i| uses.is_old_used(i)).collect();
    let mut replaced = vec![];
    for group in groups(s, uses, &failed) {
        let mark = uses.mark();
        let gain = prove_group(s, uses, theory, &group);
        let new = group.into_iter().filter(|&i| uses.instead(i) != NONE).collect::<Vec<_>>();
        if gain > new.len() as i64 * MARGIN as i64 {
            uses.keep();
            replaced.push((new, gain as u64));
        } else {
            uses.undo(mark);
        }
    }
    replaced
}

/// Returns how many inferences the new proofs save.
fn prove_group(s: &mut Steps, uses: &mut Uses, theory: &mut dyn AnyTheory, group: &[Thm]) -> i64 {
    let switch = |s: &Steps, uses: &mut Uses, i, to| uses.switch(s, i, to, u32::MAX).unwrap_or(0);
    let mut saved: i64 = group.iter().map(|&i| switch(s, uses, i, OPEN)).sum();
    for &i in group {
        // a part of a theorem that has a new proof may not be needed any more
        let new = if saved > 0 && uses.is_used(i) { theory.prove_again(s, i, saved as u32) } else { None };
        saved += switch(s, uses, i, new.unwrap_or(NONE));
    }
    for &i in group.iter().filter(|&&i| uses.instead(i) != NONE).collect::<Vec<_>>() {
        let (mark, cost) = (uses.mark(), uses.owned(s, i));
        match uses.switch(s, i, NONE, cost) {
            Some(n) if n >= 0 => saved += n,
            _ => uses.undo(mark),
        }
    }
    saved
}

/// Sorts theorems into groups whose old proofs have parts in common that nobody
/// else needs. Leaves out theorems without such a part.
fn groups(s: &Steps, uses: &mut Uses, theorems: &[Thm]) -> Vec<Vec<Thm>> {
    let mark = uses.mark();
    for &i in theorems {
        uses.switch(s, i, OPEN, u32::MAX);
    }
    // the first theorem that needs an inference, by its place in the list
    let mut first: FastMap<Thm, usize> = FastMap::default();
    let mut groups = Groups((0..theorems.len()).collect());
    let mut todo = vec![];
    for (at, &i) in theorems.iter().enumerate() {
        todo.push(i);
        while let Some(j) = todo.pop() {
            match first.entry(j) {
                Entry::Occupied(e) => groups.join(at, *e.get()),
                Entry::Vacant(e) => {
                    e.insert(at);
                    todo.extend(s.premises(j).iter().filter(|&&k| !uses.is_used(k) || uses.instead(k) == OPEN));
                }
            }
        }
    }
    uses.undo(mark);
    let mut members: Vec<Vec<Thm>> = vec![vec![]; theorems.len()];
    for (at, &i) in theorems.iter().enumerate() {
        members[groups.of(at)].push(i);
    }
    members.retain(|m| m.len() > 1);
    members
}

/// Disjoint groups of numbers. Each number points to a smaller one of its
/// group, or to itself.
struct Groups(Vec<usize>);

impl Groups {
    /// The smallest number of the group.
    fn of(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }
    fn join(&mut self, i: usize, j: usize) {
        let (i, j) = (self.of(i), self.of(j));
        self.0[i.max(j)] = i.min(j);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outline::Outline;
    use crate::pass::Counts;
    use crate::passes::reprove::gain::size;
    use crate::passes::reprove::Outcome;

    /// An older theorem with the same statement.
    fn older(s: &mut Steps, i: Thm) -> Option<Thm> {
        let sequent = s.sequent(i);
        (0..i).find(|&j| s.sequent(j) == sequent)
    }

    /// Proves a theorem from an older one with the same statement, in some
    /// steps more.
    struct Again;

    impl AnyTheory for Again {
        fn attempt(&mut self, _: &mut Steps, _: &mut Uses, _: Thm, _: u32, _: &mut Counts) -> Outcome {
            unreachable!()
        }
        fn prove_again(&mut self, s: &mut Steps, i: Thm, budget: u32) -> Option<Thm> {
            let old = older(s, i)?;
            s.start(i, budget);
            match s.equation(old) {
                Ok(e) if !i.is_multiple_of(3) => s.sym(e).and_then(|e| s.sym(e)).ok()?.thm,
                _ => Some(old),
            }
        }
        fn names(&self) -> (&'static str, &'static str) {
            ("", "")
        }
        fn report(&self, _: &mut Counts) {}
    }

    /// Runs `f` for the theorems of random proofs that follow from older ones,
    /// the last one first.
    fn on_random_proofs(f: impl Fn(u64, &mut Steps, &mut Uses, &Outline, &[Thm])) {
        for seed in 0..300 {
            let (p, o) = crate::testing::random_proof(seed, 300);
            let mut state = crate::pipeline::State::new(&p, &o).unwrap();
            let o = state.outline.clone();
            let mut uses = Uses::new(&state.proof, &o);
            let mut s = Steps::new(&mut state.proof);
            let theorems: Vec<Thm> = (0..s.old).rev().filter(|&i| !s.rule(i).is_definition() && older(&mut s, i).is_some()).collect();
            f(seed, &mut s, &mut uses, &o, &theorems);
        }
    }

    #[test]
    fn savings_of_groups_are_counted_exactly() {
        let count = std::cell::Cell::new(0);
        on_random_proofs(|seed, s, uses, o, theorems| {
            let before = size(s, o, uses);
            let groups = prove_together(s, uses, &mut Again, theorems);
            assert_eq!(before - size(s, o, uses), groups.iter().map(|g| g.1).sum::<u64>() as usize, "seed {seed}");
            let replaced: Vec<Thm> = groups.into_iter().flat_map(|g| g.0).collect();
            assert!(theorems.iter().all(|&i| uses.instead(i) != OPEN));
            assert!(replaced.iter().all(|&i| uses.instead(i) != NONE));
            count.set(count.get() + replaced.len());
        });
        assert!(count.get() > 100, "only {} replaced", count.get());
    }

    #[test]
    fn groups_have_nothing_in_common() {
        on_random_proofs(|seed, s, uses, o, theorems| {
            let groups = groups(s, uses, theorems);
            // what falls away without the proofs of some theorems
            let mut opened = |list: &[Thm]| {
                let mark = uses.mark();
                let n: i64 = list.iter().map(|&i| uses.switch(s, i, OPEN, 0).unwrap()).sum();
                uses.undo(mark);
                n
            };
            let grouped: Vec<Thm> = groups.iter().flatten().copied().collect();
            let single: i64 = theorems.iter().filter(|i| !grouped.contains(i)).map(|&i| opened(&[i])).sum();
            assert_eq!(opened(theorems), single + groups.iter().map(|g| opened(g)).sum::<i64>(), "seed {seed}");
            assert_eq!(size(s, o, uses), s.old as usize);
        });
    }
}
