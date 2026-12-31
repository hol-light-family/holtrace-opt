//! For a bounded history, write new entries to the current index and keep
//! one previous index. Position checks discard entries outside the window.
#![allow(unexpected_cfgs)]
use super::Entry;
#[cfg(verus_keep_ghost)]
use super::matching;
use std::collections::HashMap;
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

type Position = (usize, u32);

pub(super) struct Index {
    current: HashMap<u64, Position>,
    previous: HashMap<u64, Position>,
    used: usize,
    width: Option<u32>,
    older: Ghost<Seq<Entry>>,
    newer: Ghost<Seq<Entry>>,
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

proof fn selects(xs: Seq<Entry>, k: u64, p: Option<Position>)
    requires last_at(xs, k, p),
    ensures match p {
        Some((i, h)) => matching(xs, k).len() > 0 && matching(xs, k).last() == h,
        None => matching(xs, k).len() == 0,
    },
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prefix = xs.drop_last();
        let e = xs.last();
        let keep = |row: Entry| row.keys.contains(k);
        assert(xs =~= prefix.push(e));
        prefix.lemma_filter_push(e, keep);
        if keep(e) {
            assert(p is Some);
            if let Some((i, h)) = p { assert(i == xs.len()-1); }
            assert(matching(xs,k) =~= matching(prefix,k).push(e.theorem));
        } else {
            assert(last_at(prefix, k, p)) by {
                if let Some((i, h)) = p { assert(i < prefix.len()); }
            }
            selects(prefix,k,p);
            assert(matching(xs,k) =~= matching(prefix,k));
        }
    } else {
        reveal(Seq::filter);
        assert(matching(xs,k) =~= seq![]);
    }
}

impl Index {
    pub(super) closed spec fn width(&self) -> Option<u32> { self.width }

    #[inline]
    pub(super) fn limit(&self) -> (r: Option<u32>)
        ensures r == self.width()
    {
        self.width
    }

    pub(super) closed spec fn rows(&self) -> Seq<Entry> {
        in_window(self.older@ + self.newer@, self.width)
    }
    pub(super) closed spec fn valid(&self) -> bool {
        &&& self.used == self.newer@.len()
        &&& (match self.width {
            Some(w) => self.used <= w && (self.older@.len() == 0 || self.older@.len() == w),
            None => self.older@.len() == 0,
        })
        &&& indexes(&self.previous, self.older@)
        &&& indexes(&self.current, self.newer@)
    }

    pub(super) proof fn window_bound(&self)
        requires self.valid(), self.width() is Some,
        ensures self.rows().len() <= self.width()->Some_0,
    {}

    pub(super) fn new(width: Option<u32>) -> (r: Self)
        ensures r.valid(),r.rows() == seq![], r.width() == width,
    {
        let previous = HashMap::new();
        let current = HashMap::new();
        proof { empty(&previous); empty(&current); }
        let out = Self { previous, current, used: 0, width, older: Ghost(Seq::empty()), newer: Ghost(Seq::empty()) };
        assert(out.rows() =~= seq![]);
        out
    }

    pub(super) fn latest(&self, key: u64) -> (r: Option<u32>)
        requires self.valid(),
        ensures r == if matching(self.rows(),key).len() > 0 {
            Some(matching(self.rows(),key).last())
        } else { None },
    {
        let ghost xs = self.older@;
        let ghost ys = self.newer@;
        let ghost cut = xs.len()+ys.len()-self.rows().len();
        proof {
            assert(0 <= cut <= xs.len());
            assert(self.rows() =~= xs.skip(cut) + ys);
            assert(last_at(ys,key,get(self.current@,key)));
        }
        let a = self.current.get(&key);
        let r = if let Some(p) = a {
            let &(at, theorem) = p;
            proof { assert(last_at(self.rows(),key,Some(((xs.len()-cut+at) as usize,theorem)))); }
            Some(theorem)
        } else if let Some(p) = self.previous.get(&key) {
            let &(at, theorem) = p;
            proof {
                assert(last_at(xs,key,get(self.previous@,key)));
                assert(get(self.previous@,key) == Some(*p));
                assert(xs.len() > 0);
            }

            if at >= self.used {
                assert(self.width is Some && xs.len() == self.width->Some_0 && cut == self.used);
                assert(last_at(self.rows(),key,Some(((at-cut) as usize,theorem))));
                Some(theorem)
            } else {
                assert(self.width is Some && xs.len() == self.width->Some_0 && cut == self.used);
                assert(last_at(self.rows(),key,None));
                None
            }
        } else {
            assert(last_at(xs,key,None));
            assert(last_at(self.rows(),key,None));
            None
        };
        proof {
            if let Some(h) = r {
                let i = choose|i: usize| last_at(self.rows(),key,Some((i,h)));
                selects(self.rows(),key,Some((i,h)));
            } else {
                selects(self.rows(),key,None);
            }
        }
        r
    }

    pub(super) fn record(&mut self, entry: Entry)
        requires old(self).valid(), old(self).width() != Some(0),
            old(self).rows().len() < usize::MAX,
        ensures final(self).valid(), final(self).width() == old(self).width(),
            final(self).rows() == in_window(old(self).rows().push(entry), old(self).width()),
    {
        if let Some(w) = self.width {
            if self.used == w as usize {
                std::mem::swap(&mut self.previous,&mut self.current);
                self.current.clear();
                proof {
                    empty(&self.current);
                    assert(self.rows() =~= self.newer@);
                }
                self.older = self.newer;
                self.newer = Ghost(Seq::empty());
                self.used = 0;
                assert(self.rows() =~= old(self).rows());
            }
        }
        let ghost xs = self.older@;
        let ghost ys = self.newer@;
        assert(self.width is Some ==> self.used < self.width->Some_0);
        assert(self.rows() == old(self).rows());
        append(&mut self.current,self.used,entry,self.newer);
        self.used += 1;
        self.newer = Ghost(ys.push(entry));
        proof {
            assert(self.rows() =~= in_window(old(self).rows().push(entry), old(self).width()));
        }
    }
}

}
