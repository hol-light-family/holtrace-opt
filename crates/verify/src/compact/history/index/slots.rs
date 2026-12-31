//! Sparse pages indexed by term ID and side.
#[cfg(verus_keep_ghost)]
use super::super::valid_key;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::prelude::*;

verus! {

const PAGE: usize = 1024;
const TERM_IDS: u64 = 4_294_967_296;

pub(super) struct Slots {
    pages: Vec<Vec<u32>>,
}

spec fn page(key: u64) -> int {
    ((key as int % (TERM_IDS as int)) / (PAGE as int)) * 3 + key as int / (TERM_IDS as int)
}

spec fn cell(key: u64) -> int {
    (key as int % (TERM_IDS as int)) % (PAGE as int)
}

proof fn distinct_places(a: u64, b: u64)
    requires valid_key(a), valid_key(b), page(a) == page(b), cell(a) == cell(b)
    ensures a == b,
{
    lemma_fundamental_div_mod(a as int, TERM_IDS as int);
    lemma_fundamental_div_mod(b as int, TERM_IDS as int);
    lemma_fundamental_div_mod(a as int % (TERM_IDS as int), PAGE as int);
    lemma_fundamental_div_mod(b as int % (TERM_IDS as int), PAGE as int);
}

#[inline]
fn place(key: u64) -> (out: (usize,usize))
    requires valid_key(key),
    ensures out.0 == page(key), out.1 == cell(key), out.1 < PAGE,
        out.0 < usize::MAX,
{
    let term = (key % TERM_IDS) as usize;
    let side = (key / TERM_IDS) as usize;
    ((term / PAGE) * 3 + side, term % PAGE)
}

impl Slots {
    pub(super) closed spec fn valid(&self) -> bool {
        forall|i: int| 0 <= i < self.pages@.len() ==>
            (#[trigger] self.pages@[i])@.len() == 0 || self.pages@[i]@.len() == PAGE
    }

    pub(super) closed spec fn at(&self, key: u64) -> Option<u32> {
        let p = page(key);
        if 0 <= p < self.pages@.len() && self.pages@[p]@.len() == PAGE {
            let v = self.pages@[p]@[cell(key)];
            if v == 0 { None } else { Some((v - 1) as u32) }
        } else { None }
    }

    pub(super) fn new() -> (r: Self)
        ensures r.valid(), forall|k: u64| (#[trigger] r.at(k)) is None,
    {
        Self { pages: Vec::new() }
    }

    #[inline]
    pub(super) fn get(&self, key: u64) -> (r: Option<u32>)
        requires self.valid(), valid_key(key),
        ensures r == self.at(key),
    {
        let (p,i) = place(key);
        if p >= self.pages.len() || self.pages[p].is_empty() {
            return None;
        }
        let v = self.pages[p][i];
        if v == 0 { None } else { Some(v - 1) }
    }

    #[inline]
    pub(super) fn put(&mut self, key: u64, slot: u32)
        requires old(self).valid(), valid_key(key), slot < u32::MAX,
        ensures final(self).valid(), final(self).at(key) == Some(slot),
            forall|k: u64| valid_key(k) && k != key ==>
                (#[trigger] final(self).at(k)) == old(self).at(k),
    {
        let (p,i) = place(key);
        while self.pages.len() <= p
            invariant p < usize::MAX, self.valid(),
                old(self).pages@.is_prefix_of(self.pages@),
                forall|j:int| old(self).pages@.len() <= j < self.pages@.len() ==>
                    (#[trigger] self.pages@[j])@.len() == 0,
            decreases p+1-self.pages@.len(),
        {
            self.pages.push(Vec::new());
        }
        let ghost extended = self.pages@;
        if self.pages[p].is_empty() {
            self.pages[p] = vec![0u32; PAGE];
        }
        let ghost reserved = self.pages@;
        self.pages[p][i] = slot+1;
        proof {
            assert forall|k: u64| valid_key(k) && k != key implies
                (#[trigger] self.at(k)) == old(self).at(k) by {
                if page(k) == p {
                    if cell(k) == i { distinct_places(k,key); }
                    if extended[p as int]@.len() == 0 {
                        assert(reserved[p as int]@[cell(k)] == 0);
                    }
                }
            }
        }
    }
}

}
