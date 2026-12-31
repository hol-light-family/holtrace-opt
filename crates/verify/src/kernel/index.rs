//! A hash index over numbered items. It never stores the items: a miss is
//! proved from the hashes alone, so interning is exact (two different
//! numbers mean two different values), which `x != y ==> not free` needs.
use vstd::prelude::*;
verus! {

pub const NONE: u32 = 0xffff_ffff;

pub struct Index { heads: Vec<u32>, next: Vec<u32>, hs: Vec<u64> }

pub open spec fn chain(next: Seq<u32>, p: u32, i: int) -> bool
    decreases p
{
    p < next.len() && (p == i || (next[p as int] < p && chain(next, next[p as int], i)))
}
proof fn chain_push(next: Seq<u32>, x: u32, p: u32, i: int)
    requires chain(next, p, i)
    ensures chain(next.push(x), p, i)
    decreases p
{ if p != i { chain_push(next, x, next[p as int], i); } }

impl Index {
    pub closed spec fn wf(&self) -> bool {
        &&& self.heads.len() > 0
        &&& self.next.len() == self.hs.len()
        &&& self.next.len() < NONE
        &&& forall|i: int| 0 <= i < self.next.len() ==> (#[trigger] self.next@[i] == NONE || self.next@[i] < i)
        &&& forall|k: int| 0 <= k < self.heads.len() ==> (#[trigger] self.heads@[k] == NONE || self.heads@[k] < self.next.len())
        &&& forall|i: int| 0 <= i < self.hs.len() ==>
                chain(self.next@, self.heads@[(#[trigger] self.hs@[i] % self.heads.len() as u64) as int], i)
    }
    pub closed spec fn hashes(&self) -> Seq<u64> { self.hs@ }
    pub(super) fn hash_at(&self, i: u32) -> (out: u64)
        requires self.wf(), i < self.hashes().len()
        ensures out == self.hashes()[i as int]
    { self.hs[i as usize] }
    /// item i is among those still to be compared, from position p on
    pub closed spec fn cand(&self, p: u32, i: int) -> bool { chain(self.next@, p, i) }

    pub fn new() -> (r: Index) ensures r.wf(), r.hashes() == Seq::<u64>::empty() {
        let mut heads: Vec<u32> = Vec::new();
        let mut i = 0usize;
        while i < 1024
            invariant i <= 1024, heads.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] heads@[k] == NONE
            decreases 1024 - i
        { heads.push(NONE); i += 1; }
        Index { heads, next: Vec::new(), hs: Vec::new() }
    }
    pub fn first(&self, h: u64) -> (p: u32)
        requires self.wf()
        ensures p == NONE || p < self.hashes().len(),
            forall|i: int| 0 <= i < self.hashes().len() && self.hashes()[i] == h ==> #[trigger] self.cand(p, i)
    {
        let k = (h % self.heads.len() as u64) as usize;
        let p = self.heads[k];
        proof { assert forall|i: int| 0 <= i < self.hashes().len() && self.hashes()[i] == h implies #[trigger] self.cand(p, i) by { let _ = self.hs@[i]; } }
        p
    }
    pub fn next(&self, p: u32) -> (q: u32)
        requires self.wf(), p < self.hashes().len()
        ensures q == NONE || q < p,
            forall|i: int| i != p && self.cand(p, i) ==> #[trigger] self.cand(q, i)
    { self.next[p as usize] }
    pub proof fn no_cand(&self, i: int)
        requires self.wf()
        ensures !self.cand(NONE, i)
    {}
    fn link(&mut self, h: u64, i: u32)
        requires old(self).heads.len() > 0, i == old(self).next.len(), old(self).next.len() < old(self).hs.len(), old(self).hs@[i as int] == h,
            old(self).hs.len() < NONE,
            old(self).part()
        ensures final(self).part(), final(self).hs == old(self).hs, final(self).next.len() == i + 1, final(self).heads.len() == old(self).heads.len()
    {
        let k = (h % self.heads.len() as u64) as usize;
        let ghost o = *self;
        let oh = self.heads[k];
        self.next.push(oh);
        self.heads.set(k, i);
        proof {
            assert forall|j: int| 0 <= j < self.next.len() implies
                chain(self.next@, self.heads@[(#[trigger] self.hs@[j] % self.heads.len() as u64) as int], j) by {
                let kj = (self.hs@[j] % self.heads.len() as u64) as int;
                if j < i {
                    assert(chain(o.next@, o.heads@[(o.hs@[j] % o.heads.len() as u64) as int], j));
                    chain_push(o.next@, oh, o.heads@[kj], j);
                }
            }
        }
    }
    spec fn part(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.next.len() ==> (#[trigger] self.next@[i] == NONE || self.next@[i] < i)
        &&& forall|k: int| 0 <= k < self.heads.len() ==> (#[trigger] self.heads@[k] == NONE || self.heads@[k] < self.next.len())
        &&& self.next.len() <= self.hs.len()
        &&& forall|i: int| 0 <= i < self.next.len() ==>
                chain(self.next@, self.heads@[(#[trigger] self.hs@[i] % self.heads.len() as u64) as int], i)
    }
    pub fn push(&mut self, h: u64)
        requires old(self).wf(), old(self).hashes().len() + 1 < NONE
        ensures final(self).wf(), final(self).hashes() == old(self).hashes().push(h)
    {
        let n = self.next.len() as u32;
        self.hs.push(h);
        proof {
            assert forall|i: int| 0 <= i < self.next.len() implies
                chain(self.next@, self.heads@[(#[trigger] self.hs@[i] % self.heads.len() as u64) as int], i) by { let _ = old(self).hs@[i]; }
        }
        self.link(h, n);
        if self.next.len() > self.heads.len() && self.heads.len() < 0x4000_0000 { self.grow(); }
    }
    fn grow(&mut self)
        requires old(self).wf(), old(self).heads.len() < 0x4000_0000
        ensures final(self).wf(), final(self).hs == old(self).hs
    {
        let cap = self.heads.len() * 2;
        let mut heads: Vec<u32> = Vec::with_capacity(cap);
        let mut i = 0usize;
        while i < cap
            invariant i <= cap, heads.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] heads@[k] == NONE
            decreases cap - i
        { heads.push(NONE); i += 1; }
        self.heads = heads;
        self.next = Vec::with_capacity(self.hs.len());
        let n = self.hs.len();
        let mut i = 0usize;
        while i < n
            invariant i <= n, n == self.hs.len(), n < NONE, self.next.len() == i, self.part(), self.hs == old(self).hs, self.heads.len() == cap, cap > 0
            decreases n - i
        { let h = self.hs[i]; self.link(h, i as u32); i += 1; }
    }
}

pub open spec fn mix_spec(a: u64, b: u64) -> u64 {
    let k = a.wrapping_mul(0x9E37_79B9_7F4A_7C15u64) ^ b;
    let k2 = k.wrapping_mul(0xD6E8_FEB8_6659_FD93u64);
    k2 ^ (k2 >> 32)
}
pub fn mix(a: u64, b: u64) -> (r: u64) ensures r == mix_spec(a, b) {
    let k = a.wrapping_mul(0x9E37_79B9_7F4A_7C15u64) ^ b;
    let k2 = k.wrapping_mul(0xD6E8_FEB8_6659_FD93u64);
    k2 ^ (k2 >> 32)
}
}
