//! The numbered theorems and the recent window in chronological order.
pub(super) mod proof;
use super::goals::{self, Side};
use crate::kernel::{arena::Arena, rules::XThm};
use holtrace_spec::trace::syntax::*;
use std::collections::{HashMap, VecDeque};
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

#[derive(Clone, Copy)]
pub(crate) struct Keys {
    pub(crate) first: u64,
    pub(crate) second: Option<u64>,
}

impl Keys {
    pub(crate) open spec fn contains(self, k: u64) -> bool {
        self.first == k || self.second == Some(k)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) theorem: u32,
    pub(crate) keys: Keys,
}

/// Chronological theorem occurrences and the subsequence for each exact key.
pub(crate) struct History {
    rows: VecDeque<Entry>,
    by_key: HashMap<u64, VecDeque<u32>>,
}

pub(super) fn code(side: Side, term: u32) -> (out: u64)
    ensures out == proof::code(side.value(), term)
{
    let tag = match side { Side::Left => 0u64, Side::Right => 1, Side::Statement => 2 };
    tag * 4294967296 + term as u64
}

fn keys(a: &Arena, c: u32) -> (out: Keys)
    requires a.wf(), c < a.mv@.len()
    ensures proof::describes(out, a.mv@, a.mv@[c as int]), out.second != Some(out.first)
{
    let k = match a.dest_eq(c) {
        Some((l,r,_)) => {
            let keys = Keys { first: code(Side::Left,l), second: Some(code(Side::Right,r)) };
            assert(proof::describes(keys,a.mv@,a.mv@[c as int]));
            keys
        }
        None => {
            let keys = Keys { first: code(Side::Statement,c), second: None };
            assert(proof::describes(keys,a.mv@,a.mv@[c as int]));
            keys
        }
    };
    proof { proof::distinct_keys(k,a.mv@,a.mv@[c as int]); }
    k
}

fn add(by_key: &mut HashMap<u64, VecDeque<u32>>, key: u64, h: u32)
    requires vstd::std_specs::hash::hash_map_wf(old(by_key))
    ensures vstd::std_specs::hash::hash_map_wf(final(by_key)),
        forall|k: u64| #[trigger] bucket(final(by_key)@, k) ==
        if k == key { bucket(old(by_key)@, k).push(h) } else { bucket(old(by_key)@, k) }
{
    let mut ids = match by_key.remove(&key) {
        Some(ids) => ids,
        None => VecDeque::new(),
    };
    ids.push_back(h);
    by_key.insert(key, ids);
}

fn remove(by_key: &mut HashMap<u64, VecDeque<u32>>, key: u64)
    requires vstd::std_specs::hash::hash_map_wf(old(by_key)), bucket(old(by_key)@, key).len() > 0
    ensures vstd::std_specs::hash::hash_map_wf(final(by_key)),
        forall|k: u64| #[trigger] bucket(final(by_key)@, k) ==
        if k == key { bucket(old(by_key)@, k).skip(1) } else { bucket(old(by_key)@, k) }
{
    let mut ids = by_key.remove(&key).unwrap();
    ids.pop_front();
    if ids.len() != 0 {
        by_key.insert(key, ids);
    } else {
        assert(bucket(old(by_key)@, key).skip(1) =~= Seq::<u32>::empty());
    }
}

pub(crate) closed spec fn bucket(m: Map<u64, VecDeque<u32>>, k: u64) -> Seq<u32> {
    if m.contains_key(k) { m[k]@ } else { seq![] }
}

pub(crate) open spec fn matching(xs: Seq<Entry>, k: u64) -> Seq<u32> {
    xs.filter(|e: Entry| e.keys.contains(k)).map_values(|e: Entry| e.theorem)
}

impl History {
    pub(crate) closed spec fn entries(&self) -> Seq<Entry> { self.rows@ }
    pub(crate) open spec fn ids(&self) -> Seq<u32> { self.entries().map_values(|e: Entry| e.theorem) }
    pub(crate) closed spec fn valid(&self) -> bool {
        &&& vstd::std_specs::hash::hash_map_wf(&self.by_key)
        &&& forall|k: u64| #[trigger] bucket(self.by_key@, k) == matching(self.entries(), k)
    }

    pub(crate) open spec fn theorems(&self) -> Seq<nat> {
        proof::theorem_ids(self.entries())
    }

    pub(crate) open spec fn represents(&self, a: &Arena, ths: Seq<Thm>, expected: Seq<nat>) -> bool {
        self.valid() && self.theorems() == expected && proof::interpreted(self.entries(), a.mv@, ths)
    }

    pub(crate) fn get(&self, i: usize) -> (out: Option<u32>)
        ensures out == if i < self.entries().len() { Some(self.ids()[i as int]) } else { None },
            out matches Some(h) ==> self.theorems()[i as int] == h as nat
    {
        if i < self.len() {
            let h = self.at(i);
            assert(self.theorems()[i as int] == h as nat);
            Some(h)
        } else {
            None
        }
    }

    pub(crate) fn record(&mut self, a: &Arena, ths: &Vec<XThm>, h: u32, width: Option<u32>)
        requires a.wf(), goals::valid_thms(a,ths), h < ths.len(),
            old(self).represents(a,goals::statements(a,ths),old(self).theorems()),
            width matches Some(n) ==> old(self).entries().len() <= n
        ensures
            final(self).represents(a,goals::statements(a,ths),{
                let xs = old(self).theorems().push(h as nat);
                if width matches Some(n) && xs.len()>n { xs.skip(1) } else { xs }
            }),
            width matches Some(n) ==> final(self).entries().len() <= n
    {
        let ghost hs = goals::statements(a,ths);
        if let Some(width) = width {
            if width == 0 {
                assert(old(self).theorems().push(h as nat).skip(1) =~= old(self).theorems());
                return;
            }
            if self.len() == width as usize {
                let ghost oldest = self.entries()[0];
                proof {
                    assert(proof::describes(oldest.keys,a.mv@,hs[oldest.theorem as int].c));
                    proof::distinct_keys(oldest.keys,a.mv@,hs[oldest.theorem as int].c);
                }
                self.pop();
                proof {
                    let xs = self.entries();
                    assert forall|i:int| 0<=i<xs.len() implies {
                        let row = #[trigger] xs[i];
                        row.theorem < hs.len() && proof::describes(row.keys,a.mv@,hs[row.theorem as int].c)
                    } by { assert(xs[i] == old(self).entries()[i+1]); }
                    assert(self.theorems() =~= old(self).theorems().skip(1));
                }
            }
        }
        assert(ths@[h as int].ok(a));
        let c = ths[h as usize].c;
        let k = keys(a,c);
        let ghost previous = self.entries();
        let ghost ids = self.theorems();
        self.push(Entry { theorem: h, keys: k });
        proof {
            let xs = self.entries();
            assert forall|i:int| 0<=i<xs.len() implies {
                let row = #[trigger] xs[i];
                row.theorem < hs.len() && proof::describes(row.keys,a.mv@,hs[row.theorem as int].c)
            } by {
                if i<previous.len() { assert(xs[i] == previous[i]); }
                else { assert(hs[h as int].c == a.mv@[c as int]); }
            }
            assert(self.theorems() =~= ids.push(h as nat));
            if width matches Some(n) && old(self).entries().len() == n {
                assert(ids.push(h as nat) =~= old(self).theorems().push(h as nat).skip(1));
            }
        }
    }

    pub(crate) fn new() -> (out: Self)
        ensures out.entries() == seq![], out.valid()
    {
        let out = Self { rows: VecDeque::new(), by_key: HashMap::new() };
        assert forall|k: u64| #[trigger] bucket(out.by_key@, k) == matching(out.entries(), k) by {
            reveal(Seq::filter);
            assert(matching(out.entries(), k) =~= Seq::<u32>::empty());
        }
        out
    }

    pub(crate) fn len(&self) -> (out: usize)
        ensures out == self.entries().len()
    { self.rows.len() }

    pub(crate) fn at(&self, i: usize) -> (out: u32)
        requires i < self.entries().len()
        ensures out == self.ids()[i as int]
    { self.rows[i].theorem }

    pub(crate) fn latest(&self, key: u64) -> (out: Option<u32>)
        requires self.valid()
        ensures out == if matching(self.entries(), key).len() == 0 { None }
            else { Some(matching(self.entries(), key).last()) }
    {
        assert(bucket(self.by_key@, key) == matching(self.entries(), key));
        match self.by_key.get(&key) {
            Some(ids) if ids.len() > 0 => Some(ids[ids.len() - 1]),
            _ => None,
        }
    }

    pub(crate) fn push(&mut self, entry: Entry)
        requires old(self).valid(), entry.keys.second != Some(entry.keys.first)
        ensures final(self).valid(), final(self).entries() == old(self).entries().push(entry)
    {
        add(&mut self.by_key, entry.keys.first, entry.theorem);
        if let Some(k) = entry.keys.second {
            add(&mut self.by_key, k, entry.theorem);
        }
        self.rows.push_back(entry);
        proof {
            assert forall|k: u64| #[trigger] bucket(self.by_key@, k) == matching(self.entries(), k) by {
                let xs = old(self).entries();
                let keep = |e: Entry| e.keys.contains(k);
                xs.lemma_filter_push(entry, keep);
                assert(matching(self.entries(), k) =~= if keep(entry) {
                    matching(xs, k).push(entry.theorem)
                } else {
                    matching(xs, k)
                });
            }
        }
    }

    pub(crate) fn pop(&mut self)
        requires old(self).valid(), old(self).entries().len() > 0,
                 old(self).entries()[0].keys.second != Some(old(self).entries()[0].keys.first)
        ensures final(self).valid(), final(self).entries() == old(self).entries().skip(1)
    {
        let entry = self.rows.pop_front().unwrap();
        proof {
            assert forall|k: u64| entry.keys.contains(k) implies #[trigger] matching(old(self).entries(), k)
                == seq![entry.theorem] + matching(self.entries(), k) by {
                filtered_front(old(self).entries(), k);
            }
        }
        remove(&mut self.by_key, entry.keys.first);
        if let Some(k) = entry.keys.second {
            remove(&mut self.by_key, k);
        }
        proof {
            assert forall|k: u64| #[trigger] bucket(self.by_key@, k) == matching(self.entries(), k) by {
                filtered_front(old(self).entries(), k);
                if entry.keys.contains(k) {
                    assert(matching(old(self).entries(), k).skip(1) =~= matching(self.entries(), k));
                }
            }
        }
    }
}

proof fn filtered_front(xs: Seq<Entry>, k: u64)
    requires xs.len()>0
    ensures matching(xs, k) == if xs[0].keys.contains(k) {
        seq![xs[0].theorem] + matching(xs.skip(1), k)
    } else { matching(xs.skip(1), k) }
{
    let keep = |e: Entry| e.keys.contains(k);
    let ys = xs.skip(1);
    assert(xs =~= seq![xs[0]] + ys);
    ys.lemma_filter_prepend(xs[0], keep);
    assert(matching(xs, k) =~= if keep(xs[0]) {
        seq![xs[0].theorem] + matching(ys, k)
    } else { matching(ys, k) });
}

}
