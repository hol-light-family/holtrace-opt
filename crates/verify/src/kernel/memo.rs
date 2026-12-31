//! A table of results for one walk over a term graph. An entry belongs to a
//! context number; asking with another number finds nothing. Trusting a
//! stale entry is a classic soundness bug; here `ok` excludes it.
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

global size_of usize == 8;

#[derive(Clone,Copy)]
struct Entry {
    stamp: u32,
    value: u32,
}

pub struct Memo {
    entries: Vec<Entry>,
    // Allocate the upper words when a stamp first exceeds u32::MAX.
    high_words: Vec<u32>,
    cur: u64,
}

spec fn stamp(high:u32,low:u32)->u64 { ((high as u64)<<32) | low as u64 }


pub type Rel = spec_fn(Tm, Tm) -> bool;

impl Memo {
    pub closed spec fn wf(&self) -> bool {
        (self.high_words.len()==0 || self.high_words.len()==self.entries.len()) &&
            forall|i:int| 0<=i<self.entries.len() ==> #[trigger] self.stamp_at(i)<=self.cur
    }
    pub closed spec fn now(&self) -> u64 { self.cur }
    spec fn stamp_at(&self,i:int)->u64 {
        stamp(if self.high_words.len()==0 {0} else {self.high_words@[i]},
              self.entries@[i].stamp)
    }
    pub closed spec fn has(&self,c:u64,i:int)->bool {
        0<=i<self.entries.len() && self.stamp_at(i)==c
    }
    pub closed spec fn at(&self,i:int)->u32 { self.entries@[i].value }
    /// since `o`, only entries of context c or of newer contexts were made
    pub open spec fn frame(&self, o: &Memo, c: u64) -> bool {
        self.now() >= o.now() && forall|s: u64, i: int| #[trigger] self.has(s, i) && 1 <= s <= o.now() && s != c ==> o.has(s, i) && self.at(i) == o.at(i)
    }
    /// every entry of context c is right: rel(term, result)
    pub open spec fn ok(&self, c: u64, rel: Rel, mv: Seq<Tm>) -> bool {
        forall|i: int| #[trigger] self.has(c, i) ==> i < mv.len() && self.at(i) < mv.len() && rel(mv[i], mv[self.at(i) as int])
    }
    pub open spec fn exhausted(&self) -> bool { self.now() == u64::MAX }
    pub fn capacity(&self)->(r:Option<crate::Capacity>)
        ensures r is Some <==> self.exhausted(), r matches Some(c) ==> c.reached()
    {
        if self.cur==u64::MAX {Some(crate::Capacity::MemoGeneration(self.cur))} else {None}
    }

    pub fn new() -> (r: Memo) ensures r.wf(), r.now() == 1 { Memo { entries: Vec::new(), high_words:Vec::new(), cur: 1 } }
    pub fn fresh(&mut self) -> (r: Option<u64>)
        requires old(self).wf()
        ensures final(self).wf(), final(self).frame(old(self), 0), r is None <==> old(self).exhausted(), r is None ==> final(self).exhausted(),
            r matches Some(c) ==> c == final(self).now() && c > old(self).now() && c >= 1 && forall|i: int| !#[trigger] final(self).has(c, i)
    {
        if self.cur == u64::MAX { return None; }
        let ghost before=*self;
        self.cur = self.cur + 1;
        proof {
            assert forall|i:int| 0<=i<self.entries.len() implies
                #[trigger] self.stamp_at(i)<=before.cur by {
                assert(self.stamp_at(i)==before.stamp_at(i));
            }
            assert forall|i:int| !#[trigger] self.has(self.cur,i) by {
                if 0<=i<self.entries.len() { assert(self.stamp_at(i)<self.cur); }
            }
        }
        Some(self.cur)
    }
    #[inline]
    pub fn get(&self, c: u64, i: u32) -> (r: Option<u32>)
        requires self.wf()
        ensures r matches Some(v) ==> self.has(c, i as int) && v == self.at(i as int)
    {
        let i=i as usize;
        if i>=self.entries.len() { return None; }
        let e=self.entries[i];
        let hi=if self.high_words.len()==0 { 0 } else { self.high_words[i] };
        if (((hi as u64)<<32)|e.stamp as u64)==c { Some(e.value) } else { None }
    }
    pub fn put(&mut self, c: u64, i: u32, v: u32)
        requires old(self).wf(), 1 <= c <= old(self).now()
        ensures final(self).wf(), final(self).frame(old(self), c), final(self).now() == old(self).now(),
            final(self).has(c, i as int), final(self).at(i as int) == v,
            forall|j: int| j != i && #[trigger] final(self).has(c, j) ==> old(self).has(c, j) && final(self).at(j) == old(self).at(j)
    {
        let ghost o=*self;
        let i=i as usize;
        let low=c & u32::MAX as u64;
        let high=c>>32;
        proof {
            assert(low<=u32::MAX) by (bit_vector) requires low==c & u32::MAX as u64;
            assert(high<=u32::MAX) by (bit_vector) requires high==c>>32;
        }
        let lo=low as u32;
        let hi=high as u32;
        proof {
            assert(stamp(hi,lo)==c) by (bit_vector)
                requires hi==(c>>32) as u32,lo==(c & u32::MAX as u64) as u32;
        }
        if i>=self.entries.len() {
            let n=i+i/2+16;
            self.entries.resize(n,Entry{stamp:0,value:0});
        }
        if self.high_words.len()!=0 || hi!=0 {
            if self.high_words.len()!=self.entries.len() {
                self.high_words.resize(self.entries.len(),0);
            }
            assert forall|k:int| 0<=k<self.high_words.len() implies
                #[trigger] self.high_words@[k]==(if k<o.high_words.len() {o.high_words@[k]} else {0}) by {};
            let ghost high=self.high_words@;
            self.high_words.set(i,hi);
            assert forall|k:int| 0<=k<self.high_words.len() && k!=i implies
                #[trigger] self.high_words@[k]==(if k<o.high_words.len() {o.high_words@[k]} else {0}) by {
                assert(self.high_words@[k]==high[k]);
            }
        }
        self.entries.set(i,Entry{stamp:lo,value:v});
        proof {
            assert(self.stamp_at(i as int)==c);
            assert forall|k:int| 0<=k<self.entries.len() && k!=i implies
                #[trigger] self.stamp_at(k)==
                    (if k<o.entries.len() {o.stamp_at(k)} else {0}) by {
                if k<o.entries.len() {
                    assert(self.entries@[k]==o.entries@[k]);
                    if self.high_words.len()>0 {
                        assert(self.high_words@[k]==(if k<o.high_words.len() {o.high_words@[k]} else {0}));
                    } else { assert(o.high_words.len()==0); }
                } else {
                    assert(self.entries@[k].stamp==0);
                    if self.high_words.len()>0 {
                        assert(self.high_words@[k]==0);
                    }
                    assert(stamp(0,0)==0) by (bit_vector);
                }
            }
            assert forall|k:int| 0<=k<self.entries.len() implies
                #[trigger] self.stamp_at(k)<=self.cur by {}
            assert forall|s:u64,k:int| #[trigger] self.has(s,k) && 1<=s<=o.now() && s!=c implies
                o.has(s,k) && self.at(k)==o.at(k) by {
                assert(k!=i && k<o.entries.len());
                assert(self.entries@[k]==o.entries@[k]);
            }
            assert forall|k:int| k!=i && #[trigger] self.has(c,k) implies
                o.has(c,k) && self.at(k)==o.at(k) by {
                assert(k<o.entries.len());
                assert(self.entries@[k]==o.entries@[k]);
            }
        }
    }
    pub proof fn frame_trans(&self, m: &Memo, o: &Memo, c: u64, d: u64)
        requires self.frame(m, d), m.frame(o, c), d == c || d > o.now() || d == 0
        ensures self.frame(o, c)
    {
        assert forall|s: u64, i: int| #[trigger] self.has(s, i) && 1 <= s <= o.now() && s != c implies o.has(s, i) && self.at(i) == o.at(i) by { assert(m.has(s, i)); }
    }
    /// a walk in another context keeps this one right, also when terms are added
    pub proof fn ok_frame(&self, o: &Memo, c: u64, d: u64, rel: Rel, mv: Seq<Tm>, mv2: Seq<Tm>)
        requires o.ok(c, rel, mv), self.frame(o, d), 1 <= c <= o.now(), c != d, mv.len() <= mv2.len(), forall|i: int| 0 <= i < mv.len() ==> #[trigger] mv2[i] == mv[i]
        ensures self.ok(c, rel, mv2)
    { assert forall|i: int| #[trigger] self.has(c, i) implies i < mv2.len() && self.at(i) < mv2.len() && rel(mv2[i], mv2[self.at(i) as int]) by { assert(o.has(c, i)); } }
    pub proof fn ok_ext(&self, c: u64, rel: Rel, mv: Seq<Tm>, mv2: Seq<Tm>)
        requires self.ok(c, rel, mv), mv.len() <= mv2.len(), forall|i: int| 0 <= i < mv.len() ==> #[trigger] mv2[i] == mv[i]
        ensures self.ok(c, rel, mv2)
    {}
}
}

#[cfg(test)]
mod tests {
    use super::Memo;

    #[test]
    fn storing_a_high_stamp_keeps_the_old_entries() {
        let mut memo = Memo::new();
        memo.cur = u32::MAX as u64 - 1;
        let low = memo.fresh().unwrap();
        memo.put(low, 0, 3);
        let high = memo.fresh().unwrap();
        memo.put(high, 32, 4);
        memo.put(low, 64, 5);
        assert_eq!(memo.get(low, 0), Some(3));
        assert_eq!(memo.get(high, 32), Some(4));
        assert_eq!(memo.get(low, 64), Some(5));
        assert_eq!(memo.get(high, 0), None);
    }
}
