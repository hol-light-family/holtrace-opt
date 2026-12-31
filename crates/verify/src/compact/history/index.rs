//! Map exact keys to the latest numbered theorem or to a slot in the
//! recent window. Reusing a slot leaves its old pointers in place, so
//! lookup checks the key against the contents of the slot.
#![allow(unexpected_cfgs)]
mod slots;
#[cfg(verus_keep_ghost)]
mod proof;
use slots::Slots;
use super::Entry;
#[cfg(verus_keep_ghost)]
use super::{matching,valid_key};
use std::collections::{HashMap, VecDeque};
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

type Position = (usize, u32);

pub(super) struct Index {
    recent: Slots,
    numbered: HashMap<u64, Position>,
    next: u32,
    width: Option<u32>,
    rows: Ghost<Seq<Entry>>,
}

pub(super) open spec fn in_window(xs: Seq<Entry>, width: Option<u32>) -> Seq<Entry> {
    match width { Some(n) if xs.len() > n => xs.skip(xs.len()-n), _ => xs }
}

spec fn get(m: Map<u64, Position>, k: u64) -> Option<Position> {
    if m.contains_key(k) { Some(m[k]) } else { None }
}

// Each position is the last occurrence of its key in this index's sequence.
spec fn last_at(xs: Seq<Entry>, k: u64, p: Option<Position>) -> bool {
    match p {
        Some((i, h)) => i < xs.len() && xs[i as int].keys.contains(k) && xs[i as int].theorem == h
            && forall|j: int| i < j < xs.len() ==> !(#[trigger] xs[j]).keys.contains(k),
        None => forall|j: int| 0 <= j < xs.len() ==> !(#[trigger] xs[j]).keys.contains(k),
    }
}

spec fn indexes(m: &HashMap<u64, Position>, xs: Seq<Entry>) -> bool {
    &&& vstd::std_specs::hash::hash_map_wf(m)
    &&& forall|k: u64| last_at(xs, k, #[trigger] get(m@, k))
}

proof fn empty(m: &HashMap<u64, Position>)
    requires vstd::std_specs::hash::hash_map_wf(m), m@ == Map::<u64, Position>::empty()
    ensures indexes(m, Seq::<Entry>::empty()),
{}

fn append(m: &mut HashMap<u64, Position>, at: usize, e: Entry, Ghost(xs): Ghost<Seq<Entry>>)
    requires indexes(old(m), xs), at == xs.len(),
    ensures indexes(final(m), xs.push(e)),
{
    let ghost prev = *m;
    m.insert(e.keys.first, (at, e.theorem));
    if let Some(k) = e.keys.second {
        m.insert(k, (at, e.theorem));
    }
    proof {
        assert forall|k: u64| last_at(xs.push(e), k, #[trigger] get(m@, k)) by {
            let p = get(prev@, k);
            assert(last_at(xs, k, p));
            if !e.keys.contains(k) {
                assert(get(m@, k) == p);
                assert forall|j: int| 0 <= j < xs.len()+1
                    && (p is None || p->Some_0.0 < j) implies
                        !(#[trigger] xs.push(e)[j]).keys.contains(k) by {
                    if j < xs.len() { assert(xs.push(e)[j] == xs[j]); }
                }
            }
        }
    }
}

// When the window has filled, the next write replaces its oldest row.
spec fn head(n: nat, width: u32, next: u32) -> int {
    if n == width { next as int } else { 0 }
}

spec fn address(i: int, start: int, width: u32) -> int {
    if i < width - start { start + i } else { i - (width - start) }
}

spec fn offset(at: u32, start: int, width: u32) -> int {
    if at >= start { at - start } else { width - start + at }
}

spec fn newer_index(xs: Seq<Entry>, key: u64, i: int) -> bool {
    0 <= i < xs.len() && xs[i].keys.contains(key)
        && forall|j:int| i < j < xs.len() ==> !(#[trigger] xs[j]).keys.contains(key)
}

impl Index {
    pub(super) closed spec fn width(&self) -> Option<u32> { self.width }

    #[inline]
    pub(super) fn limit(&self) -> (r: Option<u32>)
        ensures r == self.width()
    { self.width }

    pub(super) closed spec fn rows(&self) -> Seq<Entry> { self.rows@ }

    pub(super) closed spec fn valid(&self) -> bool {
        &&& self.recent.valid()
        &&& match self.width {
            Some(w) => {
                &&& self.rows().len() <= w
                &&& (self.next < w || w == 0 && self.next == 0)
                &&& self.rows().len() < w ==> self.next == self.rows().len()
                &&& forall|k:u64,i:int| valid_key(k) && #[trigger] newer_index(self.rows(),k,i) ==>
                    self.recent.at(k) == Some(address(i,head(self.rows().len(),w,self.next),w) as u32)
            }
            None => indexes(&self.numbered,self.rows()),
        }
    }

    pub(super) proof fn window_bound(&self)
        requires self.valid(), self.width() is Some,
        ensures self.rows().len() <= self.width()->Some_0,
    {}

    pub(super) fn new(width: Option<u32>) -> (r: Self)
        ensures r.valid(), r.rows() == seq![], r.width() == width,
    {
        let numbered = HashMap::new();
        proof { empty(&numbered); }
        Self { recent: Slots::new(), numbered, next: 0, width, rows: Ghost(Seq::empty()) }
    }

    pub(super) fn latest(&self, rows: &VecDeque<Entry>, key: u64) -> (r: Option<u32>)
        requires self.valid(), valid_key(key), rows@ == self.rows(),
        ensures r == if matching(self.rows(),key).len() > 0 {
            Some(matching(self.rows(),key).last())
        } else { None },
    {
        let p = match self.width {
            Some(w) => self.lookup(rows,key,w),
            None => {
                let out = self.numbered.get(&key).copied();
                assert(out == get(self.numbered@,key));
                out
            }
        };
        proof { proof::selects(self.rows(),key,p); }
        match p { Some((_,h)) => Some(h), None => None }
    }

    #[inline]
    fn lookup(&self, rows: &VecDeque<Entry>, key: u64, w: u32) -> (out: Option<Position>)
        requires self.valid(), valid_key(key), rows@ == self.rows(), self.width() == Some(w),
        ensures last_at(self.rows(),key,out),
    {
        let len = rows.len();
        let start = if len == w as usize { self.next } else { 0 };
        let p = self.recent.get(key);
        let r = if let Some(at) = p {
            if at >= w {
                None
            } else {
                let i = if at >= start { at - start } else { w - start + at } as usize;
                if i >= len {
                    None
                } else {
                    let row = rows[i];
                    if row.keys.has(key) { Some((i,row.theorem)) } else { None }
                }
            }
        } else {
            None
        };
        proof {
            let xs = self.rows();
            vstd::std_specs::vecdeque::axiom_spec_len(rows);
            assert forall|i:int| #[trigger] newer_index(xs,key,i) implies
                p == Some(address(i,head(xs.len(),w,self.next),w) as u32) by {};
            proof::lookup_at(xs,key,w,self.next,p,r);
        }
        r
    }

    pub(super) fn record(&mut self, entry: Entry, len: usize)
        requires old(self).valid(), old(self).width() != Some(0), len == old(self).rows().len(),
            len < usize::MAX, valid_key(entry.keys.first),
            entry.keys.second matches Some(k) ==> valid_key(k),
        ensures final(self).valid(), final(self).width() == old(self).width(),
            final(self).rows() == in_window(old(self).rows().push(entry), old(self).width()),
    {
        let ghost xs = self.rows();
        let ghost ys = in_window(xs.push(entry),self.width);
        if let Some(w) = self.width {
            let at = self.next;
            self.recent.put(entry.keys.first,at);
            if let Some(k) = entry.keys.second {
                self.recent.put(k,at);
            }
            self.next += 1;
            if self.next == w { self.next = 0; }
            proof {
                proof::advance(xs,entry,w,at,self.next);
                let shift = if xs.len() == w { 1int } else { 0 };
                assert forall|k:u64,i:int| valid_key(k) && #[trigger] newer_index(ys,k,i)
                    implies self.recent.at(k) ==
                        Some(address(i,head(ys.len(),w,self.next),w) as u32) by {
                    if i == ys.len()-1 {
                        assert(ys[i] == entry);
                    } else {
                        assert(!entry.keys.contains(k)) by { assert(ys.last() == entry); }
                        assert(ys[i] == xs[i+shift]);
                        assert(newer_index(xs,k,i+shift)) by {
                            assert forall|j:int| i+shift < j < xs.len() implies
                                !(#[trigger] xs[j]).keys.contains(k) by {
                                assert(ys[j-shift] == xs[j]);
                            }
                        }
                        assert(address(i,head(ys.len(),w,self.next),w) ==
                            address(i+shift,head(xs.len(),w,at),w));
                    }
                }
            }
        } else {
            append(&mut self.numbered,len,entry,self.rows);
        }
        self.rows = Ghost(ys);
    }
}

}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compact::history::Keys;

    #[test]
    fn rejects_a_pointer_to_a_reused_slot() {
        let mut index = Index::new(Some(2));
        let mut rows = VecDeque::new();
        let mut push = |index: &mut Index, theorem, first, second| {
            let len = rows.len();
            if len == 2 {
                rows.pop_front();
            }
            let row = Entry { theorem, keys: Keys { first, second }, shape: 0 };
            rows.push_back(row);
            index.record(row,len);
            [
                index.latest(&rows,0),
                index.latest(&rows,4_294_967_297),
                index.latest(&rows,8_589_934_594),
            ]
        };

        assert_eq!(push(&mut index,1,0,Some(4_294_967_297)),[Some(1),Some(1),None]);
        assert_eq!(push(&mut index,2,8_589_934_594,None),[Some(1),Some(1),Some(2)]);
        assert_eq!(push(&mut index,3,8_589_934_594,None),[None,None,Some(3)]);
        assert_eq!(push(&mut index,4,0,Some(4_294_967_297)),[Some(4),Some(4),Some(3)]);
    }
}
