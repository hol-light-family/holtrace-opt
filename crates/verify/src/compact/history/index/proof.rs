//! Exact key lookup and slot reuse in the chronological window.
use super::*;
use vstd::prelude::*;

verus! {

pub(super) proof fn selects(xs: Seq<Entry>, k: u64, p: Option<Position>)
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

proof fn newest(xs: Seq<Entry>, key: u64, i: int) -> (j: int)
    requires 0 <= i < xs.len(), xs[i].keys.contains(key),
    ensures i <= j, newer_index(xs,key,j),
    decreases xs.len(),
{
    if xs.last().keys.contains(key) {
        xs.len() - 1
    } else {
        let prev = xs.drop_last();
        assert(i < prev.len());
        let j = newest(prev,key,i);
        assert forall|k:int| j < k < xs.len() implies !(#[trigger] xs[k]).keys.contains(key) by {
            if k < prev.len() { assert(xs[k] == prev[k]); }
        }
        j
    }
}

pub(super) proof fn lookup_at(xs: Seq<Entry>, key: u64, w: u32, next: u32, p: Option<u32>,
    out: Option<Position>)
    requires
        xs.len() <= w, next < w || w == 0 && next == 0,
        forall|i:int| #[trigger] newer_index(xs,key,i) ==>
            p == Some(address(i,head(xs.len(),w,next),w) as u32),
        out == match p {
            Some(at) if at < w && 0 <= offset(at,head(xs.len(),w,next),w) < xs.len()
                && xs[offset(at,head(xs.len(),w,next),w)].keys.contains(key) =>
                Some((offset(at,head(xs.len(),w,next),w) as usize,
                    xs[offset(at,head(xs.len(),w,next),w)].theorem)),
            _ => None,
        },
        xs.len() <= usize::MAX,
    ensures last_at(xs,key,out),
{
    let start = head(xs.len(),w,next);
    assert forall|j:int| 0 <= j < xs.len() && xs[j].keys.contains(key) implies
        out matches Some((at,h)) && j <= at by {
        let i = newest(xs,key,j);
        assert(newer_index(xs,key,i));
        let s = address(i,start,w) as u32;
        assert(p == Some(s));
        assert(0 <= address(i,start,w) < w);
        assert(offset(s,start,w) == i);
    }
}

pub(super) proof fn advance(xs: Seq<Entry>, e: Entry, w: u32, at: u32, next: u32)
    requires 0 < w, xs.len() <= w, at < w, xs.len() < w ==> at == xs.len(),
        next == if at + 1 == w { 0 } else { at + 1 },
    ensures ({
        let ys = in_window(xs.push(e),Some(w));
        let start = head(ys.len(),w,next);
        &&& ys.len() > 0
        &&& address(ys.len()-1,start,w) == at
        &&& forall|i:int| 0 <= i < ys.len()-1 ==> #[trigger] address(i,start,w) ==
            address(i+if xs.len()==w {1int} else {0int},head(xs.len(),w,at),w)
    }),
{
    let ys = in_window(xs.push(e),Some(w));
    let start = head(ys.len(),w,next);
    assert forall|i:int| 0 <= i < ys.len()-1 implies #[trigger] address(i,start,w) ==
        address(i+if xs.len()==w {1int} else {0int},head(xs.len(),w,at),w) by {}
}

}
