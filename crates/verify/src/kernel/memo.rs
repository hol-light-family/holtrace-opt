//! A table of results for one walk over a term graph. An entry belongs to a
//! context number; asking with another number finds nothing. Trusting a
//! stale entry is a classic soundness bug; here `ok` excludes it.
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

global size_of usize == 8;

pub struct Memo { stamp: Vec<u64>, val: Vec<u32>, cur: u64 }

pub type Rel = spec_fn(Tm, Tm) -> bool;

impl Memo {
    pub closed spec fn wf(&self) -> bool {
        self.stamp.len() == self.val.len() && forall|i: int| 0 <= i < self.stamp.len() ==> #[trigger] self.stamp@[i] <= self.cur
    }
    pub closed spec fn now(&self) -> u64 { self.cur }
    pub closed spec fn has(&self, c: u64, i: int) -> bool { 0 <= i < self.stamp.len() && self.stamp@[i] == c }
    pub closed spec fn at(&self, i: int) -> u32 { self.val@[i] }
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

    pub fn new() -> (r: Memo) ensures r.wf(), r.now() == 1 { Memo { stamp: Vec::new(), val: Vec::new(), cur: 1 } }
    pub fn fresh(&mut self) -> (r: Option<u64>)
        requires old(self).wf()
        ensures final(self).wf(), final(self).frame(old(self), 0), r is None <==> old(self).exhausted(), r is None ==> final(self).exhausted(),
            r matches Some(c) ==> c == final(self).now() && c > old(self).now() && c >= 1 && forall|i: int| !#[trigger] final(self).has(c, i)
    {
        if self.cur == u64::MAX { return None; }
        self.cur = self.cur + 1;
        Some(self.cur)
    }
    #[inline]
    pub fn get(&self, c: u64, i: u32) -> (r: Option<u32>)
        requires self.wf()
        ensures r matches Some(v) ==> self.has(c, i as int) && v == self.at(i as int)
    { if (i as usize) < self.stamp.len() && self.stamp[i as usize] == c { Some(self.val[i as usize]) } else { None } }
    pub fn put(&mut self, c: u64, i: u32, v: u32)
        requires old(self).wf(), 1 <= c <= old(self).now()
        ensures final(self).wf(), final(self).frame(old(self), c), final(self).now() == old(self).now(),
            final(self).has(c, i as int), final(self).at(i as int) == v,
            forall|j: int| j != i && #[trigger] final(self).has(c, j) ==> old(self).has(c, j) && final(self).at(j) == old(self).at(j)
    {
        let ghost o = *self;
        if i as usize >= self.stamp.len() {
            let n = i as usize + (i as usize) / 2 + 16;
            self.stamp.resize(n, 0);
            self.val.resize(n, 0);
        }
        self.stamp.set(i as usize, c);
        self.val.set(i as usize, v);
        proof {
            assert forall|s: u64, j: int| #[trigger] self.has(s, j) && 1 <= s <= o.now() && s != c implies o.has(s, j) && self.at(j) == o.at(j) by { if j < o.stamp.len() { assert(self.stamp@[j] == o.stamp@[j]); } }
            assert forall|j: int| 0 <= j < self.stamp.len() implies #[trigger] self.stamp@[j] <= self.cur by { if j < o.stamp.len() && j != i { assert(self.stamp@[j] == o.stamp@[j]); } }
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
