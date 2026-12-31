//! Tables and term walks shared by the lemma passes.
//!
//! All terms here are nameless, so "equal up to the names of bound
//! variables" is equality of ids. Every walk remembers the subterms it has
//! seen, so its cost is bounded by the number of distinct subterms.

use inspect::util::NONE;
use inspect::{Name, Proof, Term, Terms, Tm, Ty};
use std::ops::Range;

/// A map from ids to `u32` that is emptied in constant time and keeps its
/// memory: a hash table with linear probing, in which every slot remembers
/// when it was written.
///
/// Most uses have a few entries, so they stay in the cache; an array with a
/// slot for every id would need gigabytes on large proofs.
pub struct StampMap {
    slots: Vec<Slot>,
    /// entries since the last reset
    used: usize,
    now: u32,
}

#[derive(Clone, Copy, Default)]
struct Slot {
    key: u32,
    value: u32,
    stamp: u32,
}

impl Default for StampMap {
    fn default() -> Self {
        StampMap { slots: vec![Slot::default(); 64], used: 0, now: 1 }
    }
}

impl StampMap {
    pub fn reset(&mut self) {
        self.used = 0;
        self.now = self.now.wrapping_add(1);
        if self.now == 0 {
            self.slots.fill(Slot::default());
            self.now = 1;
        }
    }

    /// The slot of `i`, or the free one where it belongs.
    #[inline]
    fn find(&self, i: u32) -> usize {
        let mask = self.slots.len() - 1;
        let mut at = ((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & mask;
        while self.slots[at].stamp == self.now && self.slots[at].key != i {
            at = (at + 1) & mask;
        }
        at
    }

    #[inline]
    pub fn get(&self, i: u32) -> Option<u32> {
        let s = self.slots[self.find(i)];
        (s.stamp == self.now).then_some(s.value)
    }

    #[inline]
    pub fn set(&mut self, i: u32, value: u32) {
        let at = self.find(i);
        let new = self.slots[at].stamp != self.now;
        self.slots[at] = Slot { key: i, value, stamp: self.now };
        if new {
            self.used += 1;
            if self.used * 2 > self.slots.len() {
                self.grow();
            }
        }
    }

    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        self.slots = vec![Slot::default(); old.len() * 2];
        for s in old.into_iter().filter(|s| s.stamp == self.now) {
            let at = self.find(s.key);
            self.slots[at] = s;
        }
    }

    /// Adds `i` to the set of keys; true if it is new.
    #[inline]
    pub fn add(&mut self, i: u32) -> bool {
        let new = self.get(i).is_none();
        if new {
            self.set(i, 0);
        }
        new
    }
}

/// Lists of ids, one after the other in one array.
#[derive(Default)]
pub struct Arena(Vec<u32>);

/// A list in an [`Arena`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Slice {
    at: u32,
    len: u32,
}

impl Slice {
    pub fn len(self) -> usize {
        self.len as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
    /// The first `n` items.
    pub fn first(self, n: usize) -> Slice {
        debug_assert!(n <= self.len());
        Slice { at: self.at, len: n as u32 }
    }
    pub fn range(self) -> Range<usize> {
        self.at as usize..(self.at + self.len) as usize
    }
}

impl Arena {
    pub fn add(&mut self, items: &[u32]) -> Slice {
        let at = self.mark();
        self.0.extend_from_slice(items);
        self.since(at)
    }
    pub fn mark(&self) -> u32 {
        assert!(self.0.len() < NONE as usize, "arena is full");
        self.0.len() as u32
    }
    pub fn push(&mut self, item: u32) {
        self.0.push(item)
    }
    /// The items pushed since `mark` was taken.
    pub fn since(&self, mark: u32) -> Slice {
        Slice { at: mark, len: self.mark() - mark }
    }
    #[inline]
    pub fn get(&self, s: Slice) -> &[u32] {
        &self.0[s.range()]
    }
}

/// Metavariables: the variables of general statements. Number `i` is a
/// variable whose name starts with a newline, which no trace can contain.
#[derive(Clone, Copy)]
pub struct Metas {
    first: Name,
}

/// No statement gets more metavariables than this.
pub const MAX_METAS: u32 = 1 << 14;

impl Metas {
    pub fn new(t: &mut Proof) -> Self {
        // all names are made at once, so their numbers are consecutive
        let first = t.name("\n0");
        for i in 1..MAX_METAS {
            t.name(&format!("\n{i}"));
        }
        debug_assert_eq!(t.name(&format!("\n{}", MAX_METAS - 1)), first + MAX_METAS - 1);
        Metas { first }
    }

    pub fn var(self, t: &mut Proof, i: u32, ty: Ty) -> Tm {
        assert!(i < MAX_METAS, "too many metavariables");
        t.var(self.first + i, ty)
    }

    /// The number of a metavariable; None for other variables.
    #[inline]
    pub fn number(self, name: Name) -> Option<usize> {
        let i = name.wrapping_sub(self.first);
        (i < MAX_METAS).then_some(i as usize)
    }

    /// The number of `v` if it is a metavariable.
    #[inline]
    pub fn index(self, t: &Terms, v: Tm) -> Option<usize> {
        match t.term(v) {
            Term::Var { name, .. } => self.number(name),
            _ => None,
        }
    }
}

/// How many enclosing binders a subterm needs: 0 for a complete term, and
/// 1 for `#0 + x`, the body of `\y. y + x`.
#[derive(Default)]
pub struct Loose(Vec<u32>);

impl Loose {
    pub fn depth(&mut self, t: &Terms, x: Tm) -> u32 {
        match t.term(x) {
            Term::Bound { index, .. } => return index + 1,
            Term::Var { .. } | Term::Const { .. } => return 0,
            _ => {}
        }
        if let Some(&d) = self.0.get(x as usize) {
            if d != NONE {
                return d;
            }
        } else {
            self.0.resize(t.term_count() * 5 / 4 + 1, NONE);
        }
        let d = match t.term(x) {
            Term::App { fun, arg } => self.depth(t, fun).max(self.depth(t, arg)),
            Term::Lam { body, .. } => self.depth(t, body).saturating_sub(1),
            _ => unreachable!("not a nameless term"),
        };
        self.0[x as usize] = d;
        d
    }

    /// As `closed`, for a term that `depth` or `closed` has seen, alone or as
    /// a part of another.
    #[inline]
    pub fn is_closed(&self, t: &Terms, x: Tm) -> bool {
        match t.term(x) {
            Term::Bound { .. } => false,
            Term::Var { .. } | Term::Const { .. } => true,
            _ => {
                debug_assert!(self.0[x as usize] != NONE);
                self.0[x as usize] == 0
            }
        }
    }

    /// Is `x` a complete term, without loose bound variables?
    #[inline]
    pub fn closed(&mut self, t: &Terms, x: Tm) -> bool {
        self.depth(t, x) == 0
    }
}

/// A substitution for variables that is applied to several terms and keeps
/// what it has computed. The first pair for a variable counts.
#[derive(Default)]
pub struct Substitution {
    memo: StampMap,
    filter: u64,
}

impl Substitution {
    pub fn start(&mut self) {
        self.memo.reset();
        self.filter = 0;
    }

    pub fn add(&mut self, t: &Terms, var: Tm, value: Tm) {
        debug_assert!(t.is_var(var) && t.type_of(var) == t.type_of(value));
        if self.memo.get(var).is_none() {
            self.memo.set(var, value);
            if var != value {
                self.filter |= t.var_filter(var);
            }
        }
    }

    pub fn start_with(&mut self, t: &Terms, vars: &[Tm], values: &[Tm]) {
        debug_assert_eq!(vars.len(), values.len());
        self.start();
        for (&v, &x) in vars.iter().zip(values) {
            self.add(t, v, x);
        }
    }

    /// Also replaces the term `x`, wherever it occurs as a whole.
    pub fn replace(&mut self, t: &Terms, x: Tm, value: Tm) {
        self.memo.set(x, value);
        self.filter |= t.var_filter(x);
    }

    pub fn apply(&mut self, t: &mut Proof, x: Tm) -> Tm {
        if t.var_filter(x) & self.filter == 0 {
            return x;
        }
        if let Some(r) = self.memo.get(x) {
            return r;
        }
        let r = match t.term(x) {
            Term::App { fun, arg } => {
                let (f, a) = (self.apply(t, fun), self.apply(t, arg));
                t.app(f, a)
            }
            Term::Lam { ty, body } => {
                let b = self.apply(t, body);
                t.lam(ty, b)
            }
            _ => x,
        };
        self.memo.set(x, r);
        r
    }

    /// Applies the substitution to a set of terms; sorted, without repeats.
    pub fn apply_set(&mut self, t: &mut Proof, set: &[Tm]) -> Vec<Tm> {
        let mut v: Vec<Tm> = set.iter().map(|&x| self.apply(t, x)).collect();
        sort_set(&mut v);
        v
    }
}

/// Checks `pattern` with values for its metavariables against a term,
/// without building the instance.
#[derive(Default)]
pub struct InstanceCheck {
    memo: StampMap,
}

impl InstanceCheck {
    pub fn holds(&mut self, t: &Terms, m: Metas, pattern: Tm, values: &[Tm], x: Tm) -> bool {
        self.memo.reset();
        self.check(t, m, pattern, values, x)
    }

    fn check(&mut self, t: &Terms, m: Metas, p: Tm, values: &[Tm], x: Tm) -> bool {
        if !t.has_vars(p) {
            return p == x;
        }
        // for fixed values a pattern has one instance
        let known = self.memo.get(p);
        if known.is_some() {
            return known == Some(x);
        }
        let ok = match (t.term(p), t.term(x)) {
            (Term::Var { name, .. }, _) => return m.number(name).map_or(p, |i| values[i]) == x,
            (Term::App { fun: f, arg: a }, Term::App { fun: g, arg: b }) => {
                self.check(t, m, f, values, g) && self.check(t, m, a, values, b)
            }
            (Term::Lam { ty: y, body: a }, Term::Lam { ty: z, body: b }) => y == z && self.check(t, m, a, values, b),
            _ => false,
        };
        if ok {
            self.memo.set(p, x);
        }
        ok
    }
}

/// Finds free variables, or counts subterms, over several terms at once.
#[derive(Default)]
pub struct Walk {
    seen: StampMap,
}

impl Walk {
    pub fn start(&mut self) {
        self.seen.reset();
    }

    /// Adds the free variables of `x` that were not seen since `start`.
    pub fn free_vars(&mut self, t: &Terms, x: Tm, out: &mut Vec<Tm>) {
        self.free_vars_within(t, x, out, &mut usize::MAX.clone());
    }

    /// As `free_vars`, but gives up (false) after `budget` subterms.
    pub fn free_vars_within(&mut self, t: &Terms, x: Tm, out: &mut Vec<Tm>, budget: &mut usize) -> bool {
        if !t.has_vars(x) || !self.seen.add(x) {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match t.term(x) {
            Term::Var { .. } => out.push(x),
            Term::App { fun, arg } => return self.free_vars_within(t, fun, out, budget) && self.free_vars_within(t, arg, out, budget),
            Term::Lam { body, .. } => return self.free_vars_within(t, body, out, budget),
            _ => {}
        }
        true
    }

    /// The number of different subterms with variables in `terms`; stops
    /// above `limit`.
    pub fn count_open(&mut self, t: &Terms, terms: impl IntoIterator<Item = Tm>, limit: u64) -> u64 {
        self.start();
        let (mut free, mut left) = (vec![], limit as usize + 1);
        for x in terms {
            if !self.free_vars_within(t, x, &mut free, &mut left) {
                break;
            }
        }
        limit + 1 - left as u64
    }

    /// The number of applications and abstractions in `x` that were not
    /// seen since `start`.
    pub fn count(&mut self, t: &Terms, x: Tm) -> usize {
        self.count_new(t, x, None)
    }

    /// As `count`, without the subterms that `other` has seen.
    pub fn count_new(&mut self, t: &Terms, x: Tm, other: Option<&Walk>) -> usize {
        let (a, b) = match t.term(x) {
            Term::App { fun, arg } => (Some(fun), arg),
            Term::Lam { body, .. } => (None, body),
            _ => return 0,
        };
        if other.is_some_and(|o| o.seen.get(x).is_some()) || !self.seen.add(x) {
            return 0;
        }
        1 + a.map_or(0, |a| self.count_new(t, a, other)) + self.count_new(t, b, other)
    }
}

pub fn sort_set<T: Ord>(v: &mut Vec<T>) {
    v.sort_unstable();
    v.dedup();
}
