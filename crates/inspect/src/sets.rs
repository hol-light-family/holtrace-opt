//! Sets of variables. The statements of a proof mention few different ones,
//! so a set is a number, and equal sets have equal numbers.

use crate::util::{chain, FastMap, IdTable};
use crate::Tm;

/// A set of variables, by its number in [`Sets`].
pub type Set = u32;
pub const EMPTY: Set = 0;

/// Sets of variables. Each one is stored once, as a sorted list.
pub struct Sets {
    elements: Vec<Tm>,
    ends: Vec<usize>,
    ids: IdTable,
    unions: FastMap<(Set, Set), Set>,
}

impl Default for Sets {
    fn default() -> Self {
        let mut s = Sets { elements: vec![], ends: vec![0], ids: IdTable::default(), unions: FastMap::default() };
        s.intern(&[]);
        s
    }
}

impl Sets {
    pub fn get(&self, s: Set) -> &[Tm] {
        &self.elements[self.ends[s as usize]..self.ends[s as usize + 1]]
    }

    pub fn intern(&mut self, sorted: &[Tm]) -> Set {
        let hash = sorted.iter().fold(0, |h, &x| chain(h, x as u64));
        if let Some(s) = self.ids.find(hash, |s| self.get(s) == sorted) {
            return s;
        }
        let s = self.ends.len() as Set - 1;
        self.elements.extend_from_slice(sorted);
        self.ends.push(self.elements.len());
        self.ids.insert(hash, s);
        s
    }

    pub fn union(&mut self, a: Set, b: Set) -> Set {
        if a == b || b == EMPTY {
            return a;
        }
        if a == EMPTY {
            return b;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&s) = self.unions.get(&key) {
            return s;
        }
        let mut v = [self.get(a), self.get(b)].concat();
        v.sort_unstable();
        v.dedup();
        let s = self.intern(&v);
        self.unions.insert(key, s);
        s
    }

    /// The position of `x` in the set.
    pub fn position(&self, s: Set, x: Tm) -> Option<u32> {
        self.get(s).binary_search(&x).ok().map(|i| i as u32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_sets_have_one_number() {
        let mut s = Sets::default();
        assert_eq!(s.intern(&[]), EMPTY);
        let (a, b) = (s.intern(&[2, 5]), s.intern(&[5, 7]));
        let ab = s.union(a, b);
        assert_eq!(s.get(ab), [2, 5, 7]);
        assert_eq!((s.union(b, a), s.union(ab, a), s.intern(&[2, 5, 7])), (ab, ab, ab));
        assert_eq!((s.union(a, EMPTY), s.union(EMPTY, a), s.union(a, a)), (a, a, a));
        assert_eq!((s.position(ab, 5), s.position(ab, 6), s.position(EMPTY, 5)), (Some(1), None, None));
    }
}
