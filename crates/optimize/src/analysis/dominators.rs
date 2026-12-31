//! Dominators of a proof: which part of it is there only for one theorem.
//!
//! A proof is a graph without cycles, with an edge from each theorem to its
//! premises. Theorem `d` dominates `i` if every way from a result of the
//! proof down to `i` passes `d`. If `d` were proved in another way, exactly
//! the inferences it dominates would fall away, so their number is what a new
//! derivation of `d` has to beat.

/// No dominator but the virtual root above all results.
const ROOT: u32 = u32::MAX;

/// The dominator tree of a proof with theorems `0..n`, premises first.
pub struct Dominators {
    /// immediate dominator, or ROOT
    parent: Vec<u32>,
    /// distance from the root; 0 for theorems that nothing needs
    depth: Vec<u32>,
    /// a proper ancestor chosen so that climbing takes logarithmic time
    jump: Vec<u32>,
    owned: Vec<u32>,
}

impl Dominators {
    /// `results` are the theorems the proof is for; `premises(i, f)` calls `f`
    /// for every premise of `i`, all of which must be smaller than `i`.
    /// Theorems that no result needs are not part of the tree.
    ///
    /// Time O(m log n) for m premises in total.
    pub fn new(n: usize, results: impl IntoIterator<Item = u32>, premises: impl Fn(u32, &mut dyn FnMut(u32))) -> Self {
        let mut tree = Dominators { parent: vec![ROOT; n], depth: vec![0; n], jump: vec![ROOT; n], owned: vec![0; n] };
        // the common dominator of the users seen so far
        let mut above: Vec<Option<u32>> = vec![None; n];
        for r in results {
            above[r as usize] = Some(ROOT);
        }
        for i in (0..n as u32).rev() {
            let Some(d) = above[i as usize] else { continue };
            tree.attach(i, d);
            premises(i, &mut |p| {
                debug_assert!(p < i);
                let seen = &mut above[p as usize];
                *seen = Some(match *seen {
                    None => i,
                    Some(e) => tree.common(e, i),
                });
            });
        }
        for i in 0..n {
            if tree.depth[i] > 0 {
                tree.owned[i] += 1;
                let d = tree.parent[i];
                if d != ROOT {
                    tree.owned[d as usize] += tree.owned[i];
                }
            }
        }
        tree
    }

    fn depth_of(&self, i: u32) -> u32 {
        if i == ROOT {
            0
        } else {
            self.depth[i as usize]
        }
    }

    fn jump_of(&self, i: u32) -> u32 {
        if i == ROOT {
            ROOT
        } else {
            self.jump[i as usize]
        }
    }

    /// Hangs `i` below `d`. If the two jumps above `d` have equal length, the
    /// jump of `i` spans both, else it goes to `d`. So the lengths grow as in
    /// a binary counter, and climbing takes a logarithmic number of steps.
    fn attach(&mut self, i: u32, d: u32) {
        let j = self.jump_of(d);
        let equal = self.depth_of(d) - self.depth_of(j) == self.depth_of(j) - self.depth_of(self.jump_of(j));
        self.parent[i as usize] = d;
        self.depth[i as usize] = self.depth_of(d) + 1;
        self.jump[i as usize] = if equal && d != ROOT { self.jump_of(j) } else { d };
    }

    /// The ancestor of `i` at the given depth, at most that of `i`.
    fn climb(&self, mut i: u32, depth: u32) -> u32 {
        while self.depth_of(i) > depth {
            let j = self.jump_of(i);
            i = if self.depth_of(j) >= depth { j } else { self.parent[i as usize] };
        }
        i
    }

    /// The lowest common ancestor.
    fn common(&self, a: u32, b: u32) -> u32 {
        let depth = self.depth_of(a).min(self.depth_of(b));
        let (mut a, mut b) = (self.climb(a, depth), self.climb(b, depth));
        while a != b {
            if self.jump_of(a) != self.jump_of(b) {
                (a, b) = (self.jump_of(a), self.jump_of(b));
            } else {
                (a, b) = (self.parent[a as usize], self.parent[b as usize]);
            }
        }
        a
    }

    /// The nearest theorem that dominates `i`, not `i` itself. None if there
    /// is none, or if nothing needs `i`.
    pub fn parent(&self, i: u32) -> Option<u32> {
        Some(self.parent[i as usize]).filter(|&d| d != ROOT)
    }

    /// Does any result need `i`?
    pub fn is_needed(&self, i: u32) -> bool {
        self.depth[i as usize] > 0
    }

    /// Number of inferences that are there only for `i`, itself included;
    /// 0 if nothing needs `i`.
    pub fn owned(&self, i: u32) -> u32 {
        self.owned[i as usize]
    }

    /// Does every use of `b` go through `a`? True for `a == b`.
    pub fn dominates(&self, a: u32, b: u32) -> bool {
        self.is_needed(a) && self.is_needed(b) && self.climb(b, self.depth[a as usize].min(self.depth[b as usize])) == a
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(premises: &[&[u32]], results: &[u32]) -> Dominators {
        Dominators::new(premises.len(), results.iter().copied(), |i, f| premises[i as usize].iter().for_each(|&p| f(p)))
    }

    #[test]
    fn a_chain_is_owned_by_its_end() {
        let d = tree(&[&[], &[0], &[1]], &[2]);
        assert_eq!([d.owned(0), d.owned(1), d.owned(2)], [1, 2, 3]);
        assert!(d.dominates(2, 0) && !d.dominates(0, 2) && d.dominates(1, 1));
    }

    #[test]
    fn a_shared_premise_belongs_to_the_common_user() {
        // 0 is used by 1 and 2, both used by 3
        let d = tree(&[&[], &[0], &[0], &[1, 2]], &[3]);
        assert_eq!(d.owned(3), 4);
        assert_eq!((d.owned(1), d.owned(2)), (1, 1));
        assert!(d.dominates(3, 0) && !d.dominates(1, 0));
    }

    #[test]
    fn results_are_owned_by_nobody_else() {
        let d = tree(&[&[], &[0], &[1]], &[2, 1]);
        assert_eq!(d.owned(2), 1);
        assert_eq!(d.owned(1), 2);
    }

    #[test]
    fn unneeded_theorems_do_not_count() {
        let d = tree(&[&[], &[0], &[0]], &[1]);
        assert!(!d.is_needed(2));
        assert_eq!((d.owned(0), d.owned(1), d.owned(2)), (1, 2, 0));
    }

    /// Compares with the definition on many random graphs.
    #[test]
    fn agrees_with_the_definition() {
        let mut seed = 1u64;
        let mut random = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        for _ in 0..300 {
            let n = 2 + random(14) as usize;
            let premises: Vec<Vec<u32>> =
                (0..n).map(|i| (0..random(3)).filter(|_| i > 0).map(|_| random(i as u64) as u32).collect()).collect();
            let results = [n as u32 - 1, random(n as u64) as u32];
            let d = Dominators::new(n, results, |i, f| premises[i as usize].iter().for_each(|&p| f(p)));
            // reachable from the results without passing `cut`
            let reach = |cut: Option<u32>| {
                let mut seen = vec![false; n];
                let mut stack: Vec<u32> = results.to_vec();
                while let Some(i) = stack.pop() {
                    if Some(i) != cut && !std::mem::replace(&mut seen[i as usize], true) {
                        stack.extend(&premises[i as usize]);
                    }
                }
                seen
            };
            let needed = reach(None);
            for a in 0..n as u32 {
                assert_eq!(d.is_needed(a), needed[a as usize]);
                let without = reach(Some(a));
                let owned = (0..n).filter(|&b| needed[b] && !without[b]).count();
                assert_eq!(d.owned(a) as usize, if needed[a as usize] { owned } else { 0 });
                for b in 0..n as u32 {
                    let dominated = needed[a as usize] && needed[b as usize] && !without[b as usize];
                    assert_eq!(d.dominates(a, b), dominated, "{a} {b} {premises:?} {results:?}");
                }
            }
        }
    }
}
