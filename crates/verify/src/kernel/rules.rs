//! Primitive inference rules on interned terms. Each successful rule returns a sequent
//! provable in the HOL theory supplied by replay. Its exact syntax is observable in a trace.
use crate::kernel::arena::*;
use holtrace_spec::trace::rules::*;
use crate::kernel::inst::*;
use holtrace_spec::trace::syntax_facts::*;
use crate::kernel::memo::*;
use crate::kernel::ops::*;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::refine::*;
use holtrace_spec::trace::hol_facts::*;
use vstd::prelude::*;
verus! {

pub struct XThm { pub hyps: Vec<u32>, pub c: u32 }
pub open spec fn hv(mv: Seq<Tm>, h: Seq<u32>) -> Seq<Tm> { h.map_values(|i: u32| mv[i as int]) }
pub open spec fn hok(h: Seq<u32>, n: int) -> bool { forall|i: int| 0 <= i < h.len() ==> (#[trigger] h[i]) < n }
impl XThm {
    pub open spec fn ok(&self, a: &Arena) -> bool { self.c < a.mv@.len() && hok(self.hyps@, a.mv@.len() as int) }
    pub open spec fn v(&self, a: &Arena) -> Thm { Thm { hyps: hv(a.mv@, self.hyps@), c: a.mv@[self.c as int] } }
}
pub broadcast proof fn ext_tr(a: &Arena, b: &Arena, c: &Arena)
    requires #[trigger] a.ext(b), #[trigger] b.ext(c) ensures a.ext(c)
{ a.ext_trans(b, c); }
pub broadcast proof fn ext_th(a: &Arena, o: &Arena, x: &XThm)
    requires #[trigger] a.ext(o), #[trigger] x.ok(o) ensures x.ok(a), x.v(a) == x.v(o)
{ assert(hv(a.mv@, x.hyps@) =~= hv(o.mv@, x.hyps@)); }
pub proof fn ext_refl(a: &Arena) ensures a.ext(a) {}

/// The term store and the tables of partial results: everything the rules need.
pub struct Eng { pub ar: Arena, pub m: Memo, pub sm: Memo, pub fm: Memo }

impl Arena {
    fn union(&self, a: &Vec<u32>, b: &Vec<u32>) -> (r: Vec<u32>)
        requires self.wf(), hok(a@, self.mv@.len() as int), hok(b@, self.mv@.len() as int)
        ensures hok(r@, self.mv@.len() as int), hv(self.mv@, r@) == term_union(hv(self.mv@, a@), hv(self.mv@, b@))
    {
        let mut r: Vec<u32> = Vec::with_capacity(a.len());
        let (mut i, mut j) = (0usize, 0usize);
        let ghost mv = self.mv@;
        let ghost (A, B) = (hv(mv, a@), hv(mv, b@));
        proof { assert(A.skip(0) =~= A); assert(B.skip(0) =~= B); assert(hv(mv, r@) + term_union(A, B) =~= term_union(A, B)); }
        while i < a.len() && j < b.len()
            invariant self.wf(), mv == self.mv@, i <= a.len(), j <= b.len(), hok(a@, mv.len() as int), hok(b@, mv.len() as int), hok(r@, mv.len() as int),
                A == hv(mv, a@), B == hv(mv, b@), hv(mv, r@) + term_union(A.skip(i as int), B.skip(j as int)) == term_union(A, B)
            decreases a.len() - i + b.len() - j
        {
            let ghost r0 = r@;
            let c = self.alpha_ord(a[i], b[j]);
            proof {
                let (P, Q) = (A.skip(i as int), B.skip(j as int));
                assert(P[0] == mv[a@[i as int] as int]); assert(Q[0] == mv[b@[j as int] as int]);
                assert(P.skip(1) =~= A.skip(i + 1)); assert(Q.skip(1) =~= B.skip(j + 1));
            }
            if c == 0 { r.push(a[i]); i += 1; j += 1; } else if c < 0 { r.push(a[i]); i += 1; } else { r.push(b[j]); j += 1; }
            proof {
                let R = term_union(A.skip(i as int), B.skip(j as int));
                assert(hv(mv, r@) =~= hv(mv, r0).push(mv[r@.last() as int]));
                assert(hv(mv, r0) + (seq![mv[r@.last() as int]] + R) =~= hv(mv, r@) + R);
            }
        }
        let ghost r1 = r@;
        let ghost (i1, j1) = (i as int, j as int);
        proof { assert(term_union(A.skip(i1), B.skip(j1)) =~= A.skip(i1) + B.skip(j1)); }
        while i < a.len()
            invariant 0 <= i1 <= i <= a.len(), hok(a@, mv.len() as int), hok(r@, mv.len() as int), hv(mv, r@) =~= hv(mv, r1) + hv(mv, a@).subrange(i1, i as int)
            decreases a.len() - i
        {
            let ghost r0 = r@;
            r.push(a[i]);
            proof { let H = hv(mv, a@); assert(hv(mv, r@) =~= hv(mv, r0).push(mv[a@[i as int] as int])); assert(H.subrange(i1, i + 1) =~= H.subrange(i1, i as int).push(H[i as int]));
                assert(hv(mv, r1) + H.subrange(i1, i as int).push(H[i as int]) =~= (hv(mv, r1) + H.subrange(i1, i as int)).push(H[i as int])); }
            i += 1;
        }
        while j < b.len()
            invariant 0 <= i1 <= a.len(), 0 <= j1 <= j <= b.len(), hok(b@, mv.len() as int), hok(r@, mv.len() as int), hv(mv, r@) =~= hv(mv, r1) + hv(mv, a@).subrange(i1, a.len() as int) + hv(mv, b@).subrange(j1, j as int)
            decreases b.len() - j
        {
            let ghost r0 = r@;
            r.push(b[j]);
            proof { let H = hv(mv, b@); let P = hv(mv, r1) + hv(mv, a@).subrange(i1, a.len() as int); assert(hv(mv, r@) =~= hv(mv, r0).push(mv[b@[j as int] as int])); assert(H.subrange(j1, j + 1) =~= H.subrange(j1, j as int).push(H[j as int]));
                assert(P + H.subrange(j1, j as int).push(H[j as int]) =~= (P + H.subrange(j1, j as int)).push(H[j as int])); }
            j += 1;
        }
        proof { assert(hv(mv, r@) =~= hv(mv, r1) + (A.skip(i1) + B.skip(j1))); }
        r
    }
    fn remove(&self, t: u32, l: &Vec<u32>) -> (r: Vec<u32>)
        requires self.wf(), t < self.mv@.len(), hok(l@, self.mv@.len() as int)
        ensures hok(r@, self.mv@.len() as int), hv(self.mv@, r@) == term_remove(self.mv@[t as int], hv(self.mv@, l@))
    {
        let ghost (mv, L, T) = (self.mv@, hv(self.mv@, l@), self.mv@[t as int]);
        let mut r: Vec<u32> = Vec::with_capacity(l.len());
        let mut i = 0usize;
        proof { assert(L.skip(0) =~= L); }
        while i < l.len()
            invariant self.wf(), mv == self.mv@, i <= l.len(), t < mv.len(), T == mv[t as int], hok(l@, mv.len() as int), L == hv(mv, l@), r@ == l@.take(i as int),
                term_remove(T, L) =~= L.take(i as int) + term_remove(T, L.skip(i as int))
            decreases l.len() - i
        {
            let c = self.alpha_ord(t, l[i]);
            proof { assert(L.skip(i as int)[0] == L[i as int]); assert(L.skip(i as int).skip(1) =~= L.skip(i + 1)); }
            if c <= 0 {
                let mut k = if c == 0 { i + 1 } else { i };
                let ghost k0 = k as int;
                while k < l.len()
                    invariant k0 <= k <= l.len(), i <= k0, r@ =~= l@.take(i as int) + l@.subrange(k0, k as int)
                    decreases l.len() - k
                { r.push(l[k]); k += 1; }
                proof {
                    assert(hv(mv, r@) =~= L.take(i as int) + L.skip(k0));
                    assert forall|q: int| 0 <= q < r@.len() implies (#[trigger] r@[q]) < mv.len() by { if q < i { assert(r@[q] == l@[q]); } else { assert(r@[q] == l@[k0 + q - i]); } }
                }
                return r;
            }
            r.push(l[i]);
            i += 1;
            proof { assert(r@ =~= l@.take(i as int)); assert(L.take(i as int) =~= L.take(i - 1) + seq![L[i - 1]]); }
        }
        proof { assert(r@ =~= l@); assert(L.skip(i as int) =~= seq![]); assert(L.take(i as int) + seq![] =~= L); }
        r
    }
    fn image(&self, l: &Vec<u32>, m: &Vec<u32>) -> (r: Vec<u32>)
        requires self.wf(), l.len() == m.len(), hok(l@, self.mv@.len() as int), hok(m@, self.mv@.len() as int)
        ensures hok(r@, self.mv@.len() as int), hv(self.mv@, r@) == term_image(hv(self.mv@, l@), hv(self.mv@, m@))
    {
        let ghost (mv, L, M) = (self.mv@, hv(self.mv@, l@), hv(self.mv@, m@));
        let mut r: Vec<u32> = Vec::new();
        let mut i = l.len();
        proof { assert(hv(mv, r@) =~= term_image(L.skip(i as int), M.skip(i as int))); }
        while i > 0
            invariant self.wf(), mv == self.mv@, i <= l.len(), l.len() == m.len(), hok(l@, mv.len() as int), hok(m@, mv.len() as int), hok(r@, mv.len() as int), L == hv(mv, l@), M == hv(mv, m@),
                hv(mv, r@) == term_image(L.skip(i as int), M.skip(i as int))
            decreases i
        {
            i -= 1;
            proof {
                assert(L.skip(i as int)[0] == mv[l@[i as int] as int]); assert(M.skip(i as int)[0] == mv[m@[i as int] as int]);
                assert(L.skip(i as int).skip(1) =~= L.skip(i + 1)); assert(M.skip(i as int).skip(1) =~= M.skip(i + 1));
                self.inj(l@[i as int] as int, m@[i as int] as int);
            }
            let mut same = m[i] == l[i] && r.len() == l.len() - i - 1;
            if same {
                let mut k = 0usize;
                while k < r.len()
                    invariant k <= r.len(), r.len() == l.len() - i - 1, i < l.len(), forall|q: int| 0 <= q < k ==> r@[q] == l@[i + 1 + q]
                    ensures k <= r.len(), k == r.len() || (k < r.len() && r@[k as int] != l@[i + 1 + k])
                    decreases r.len() - k
                { if r[k] != l[i + 1 + k] { break; } k += 1; }
                same = k == r.len();
                proof { if !same { self.inj(r@[k as int] as int, l@[i + 1 + k] as int); assert(hv(mv, r@)[k as int] != L.skip(i + 1)[k as int]); } }
            }
            if same {
                proof { assert(hv(mv, r@) =~= L.skip(i + 1)); }
                r.insert(0, l[i]);
                proof { assert(hv(mv, r@) =~= L.skip(i as int));
                    assert forall|q: int| 0 <= q < r@.len() implies (#[trigger] r@[q]) < mv.len() by { if q > 0 { assert(r@[q] == l@[i + q]); } } }
            } else {
                proof { if m@[i as int] == l@[i as int] && r.len() != l.len() - i - 1 { assert(hv(mv, r@).len() != L.skip(i + 1).len()); } }
                let mut one: Vec<u32> = Vec::new();
                one.push(m[i]);
                proof { assert(hv(mv, one@) =~= seq![M.skip(i as int)[0]]); }
                r = self.union(&one, &r);
            }
        }
        proof { assert(L.skip(0) =~= L); assert(M.skip(0) =~= M); }
        r
    }
}

impl Eng {
    pub open spec fn wf(&self) -> bool { self.ar.wf() && self.m.wf() && self.sm.wf() && self.fm.wf() }
    pub open spec fn exhausted(&self) -> bool {
        self.ar.full() || self.m.exhausted() || self.sm.exhausted() || self.fm.exhausted()
    }

    pub fn capacity(&self)->(r:Option<crate::Capacity>)
        requires self.wf()
        ensures r is Some <==> self.exhausted(), r matches Some(c) ==> c.reached()
    {
        if let Some(c)=self.ar.capacity() {return Some(c);}
        if let Some(c)=self.m.capacity() {return Some(c);}
        if let Some(c)=self.sm.capacity() {return Some(c);}
        self.fm.capacity()
    }

    pub fn new() -> (r: Option<Eng>)
        ensures r matches Some(e) && e.wf() && !e.ar.wire@ && e.ar.nv@.len()<=3 && e.ar.tv@.len()<=1 && e.ar.mv@.len()==0
    {Self::with_names(Ghost(false))}

    pub fn with_names(Ghost(wire):Ghost<bool>) -> (r: Option<Eng>)
        ensures r matches Some(e) && e.wf() && e.ar.wire@==wire && e.ar.nv@.len() <= 3 && e.ar.tv@.len() <= 1 && e.ar.mv@.len() == 0
    { match Arena::with_names(Ghost(wire)) { Some(ar) => Some(Eng { ar, m: Memo::new(), sm: Memo::new(), fm: Memo::new() }), None => None } }

    pub fn refl(&mut self, theory: Ghost<Theory>, t: u32) -> (r: Option<XThm>)
        requires old(self).wf(), t < old(self).ar.mv@.len(),
            sane(theory@), fine(theory@, old(self).ar.mv@[t as int])
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] refl_result(old(self).ar.mv@[t as int], out),
            r matches Some(x) ==> x.ok(&final(self).ar) && refl_result(old(self).ar.mv@[t as int], x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        let ghost before = self.ar;
        let c = match self.ar.mk_eq(t, t) { Some(c) => c, None => return None };
        let r = XThm { hyps: Vec::new(), c };
        proof {
            assert(r.v(&self.ar).hyps =~= seq![]);
            ok_refl(theory@, before.mv@[t as int], r.v(&self.ar));
        }
        Some(r)
    }
    pub fn assume(&mut self, theory: Ghost<Theory>, t: u32) -> (r: Option<XThm>)
        requires old(self).wf(), t < old(self).ar.mv@.len(),
            sane(theory@), fine(theory@, old(self).ar.mv@[t as int])
        ensures *final(self) == *old(self),
            r is None ==> forall|out: Thm| !#[trigger] assume_result(old(self).ar.mv@[t as int], out),
            r matches Some(x) ==> x.ok(&final(self).ar) && assume_result(old(self).ar.mv@[t as int], x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        let y = self.ar.ty_of(t);
        proof { reveal(Arena::wf_base); self.ar.inj_ty(y as int, self.ar.bool_id as int); }
        if y != self.ar.bool_id { return None; }
        let mut hyps = Vec::new(); hyps.push(t);
        let r = XThm { hyps, c: t };
        proof {
            assert(r.v(&self.ar).hyps =~= seq![self.ar.mv@[t as int]]);
            ok_assume(theory@, self.ar.mv@[t as int], r.v(&self.ar));
        }
        Some(r)
    }
    pub fn beta(&mut self, theory: Ghost<Theory>, t: u32) -> (r: Option<XThm>)
        requires old(self).wf(), t < old(self).ar.mv@.len(),
            sane(theory@), fine(theory@, old(self).ar.mv@[t as int])
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] beta_result(old(self).ar.mv@[t as int], out),
            r matches Some(x) ==> x.ok(&final(self).ar) && beta_result(old(self).ar.mv@[t as int], x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        let ghost before = self.ar;
        let (f, x) = match self.ar.node(t) { TmNode::Comb(f, x) => (f, x), _ => return None };
        let (v, b) = match self.ar.node(f) { TmNode::Abs(v, b) => (v, b), _ => return None };
        proof { self.ar.inj(v as int, x as int); }
        if v != x { return None; }
        let c = match self.ar.mk_eq(t, b) { Some(c) => c, None => return None };
        let r = XThm { hyps: Vec::new(), c };
        proof {
            assert(r.v(&self.ar).hyps =~= seq![]);
            ok_beta(theory@, before.mv@[t as int], r.v(&self.ar));
        }
        Some(r)
    }
    pub fn trans(&mut self, theory: Ghost<Theory>, a: &XThm, b: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), b.ok(&old(self).ar),
            sane(theory@), proved(theory@, a.v(&old(self).ar)), proved(theory@, b.v(&old(self).ar))
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] trans_result(a.v(&old(self).ar), b.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && trans_result(a.v(&old(self).ar), b.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        broadcast use ext_th;
        let (l1, r1, e1) = match self.ar.dest_eq(a.c) { Some(p) => p, None => return None };
        let (l2, r2, _) = match self.ar.dest_eq(b.c) { Some(p) => p, None => return None };
        if self.ar.alpha_ord(r1, l2) != 0 { return None; }
        let hyps = self.ar.union(&a.hyps, &b.hyps);
        let ghost o = self.ar;
        let c = match self.ar.mk_comb(e1, r2) { Some(c) => c, None => return None };
        let r = XThm { hyps, c };
        proof { assert(hv(self.ar.mv@, hyps@) =~= hv(o.mv@, hyps@)); }
        proof { ok_trans(theory@, a.v(&o), b.v(&o), r.v(&self.ar)); }
        Some(r)
    }
    pub fn mk_comb(&mut self, theory: Ghost<Theory>, a: &XThm, b: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), b.ok(&old(self).ar),
            sane(theory@), proved(theory@, a.v(&old(self).ar)), proved(theory@, b.v(&old(self).ar))
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] mk_comb_result(a.v(&old(self).ar), b.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && mk_comb_result(a.v(&old(self).ar), b.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        broadcast use ext_tr;
        let (l1, r1, _) = match self.ar.dest_eq(a.c) { Some(p) => p, None => return None };
        let (l2, r2, _) = match self.ar.dest_eq(b.c) { Some(p) => p, None => return None };
        let (fy, xy) = (self.ar.ty_of(r1), self.ar.ty_of(r2));
        match self.ar.dest_fun(fy) { Some((d, _)) => { proof { self.ar.inj_ty(d as int, xy as int); } if d != xy { return None; } } None => return None }
        let hyps = self.ar.union(&a.hyps, &b.hyps);
        let ghost o = self.ar;
        let l = match self.ar.mk_comb(l1, l2) { Some(c) => c, None => return None };
        let ghost o1 = self.ar;
        let rr = match self.ar.mk_comb(r1, r2) { Some(c) => c, None => return None };
        let ghost o2 = self.ar;
        let c = match self.ar.mk_eq(l, rr) { Some(c) => c, None => return None };
        proof { assert(o2.ext(&o)); assert(self.ar.ext(&o)); assert(hv(self.ar.mv@, hyps@) =~= hv(o.mv@, hyps@)); }
        let r = XThm { hyps, c };
        proof { ok_mk_comb(theory@, a.v(&o), b.v(&o), r.v(&self.ar)); }
        Some(r)
    }
    pub fn eq_mp(&mut self, theory: Ghost<Theory>, a: &XThm, b: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), b.ok(&old(self).ar),
            sane(theory@), proved(theory@, a.v(&old(self).ar)), proved(theory@, b.v(&old(self).ar))
        ensures *final(self) == *old(self),
            r is None ==> forall|out: Thm| !#[trigger] eq_mp_result(a.v(&old(self).ar), b.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && eq_mp_result(a.v(&old(self).ar), b.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        let (l1, r1, _) = match self.ar.dest_eq(a.c) { Some(p) => p, None => return None };
        if self.ar.alpha_ord(l1, b.c) != 0 { return None; }
        let r = XThm { hyps: self.ar.union(&a.hyps, &b.hyps), c: r1 };
        proof { ok_eq_mp(theory@, a.v(&self.ar), b.v(&self.ar), r.v(&self.ar)); }
        Some(r)
    }
    pub fn deduct(&mut self, theory: Ghost<Theory>, a: &XThm, b: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), b.ok(&old(self).ar),
            sane(theory@), proved(theory@, a.v(&old(self).ar)), proved(theory@, b.v(&old(self).ar))
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] deduct_result(a.v(&old(self).ar), b.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && deduct_result(a.v(&old(self).ar), b.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        let h1 = self.ar.remove(b.c, &a.hyps);
        let h2 = self.ar.remove(a.c, &b.hyps);
        let hyps = self.ar.union(&h1, &h2);
        let ghost o = self.ar;
        let c = match self.ar.mk_eq(a.c, b.c) { Some(c) => c, None => return None };
        proof { assert(hv(self.ar.mv@, hyps@) =~= hv(o.mv@, hyps@)); }
        let r = XThm { hyps, c };
        proof { ok_deduct(theory@, a.v(&o), b.v(&o), r.v(&self.ar)); }
        Some(r)
    }
    pub fn abs(&mut self, theory: Ghost<Theory>, v: u32, a: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), v < old(self).ar.mv@.len(),
            sane(theory@), fine(theory@, old(self).ar.mv@[v as int]), proved(theory@, a.v(&old(self).ar))
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] abs_result(old(self).ar.mv@[v as int], a.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && abs_result(old(self).ar.mv@[v as int], a.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        broadcast use ext_tr;
        let ghost o = self.ar;
        match self.ar.node(v) { TmNode::Var(..) => {} _ => return None }
        let (l1, r1, _) = match self.ar.dest_eq(a.c) { Some(p) => p, None => return None };
        let mut i = 0usize;
        while i < a.hyps.len()
            invariant i <= a.hyps.len(), self.wf(), self.ar == o, a.ok(&o), v < o.mv@.len(), o.mv@[v as int] is Var,
                forall|k: int| 0 <= k < i ==> !vfree_in(o.mv@[v as int], o.mv@[#[trigger] a.hyps@[k] as int])
            decreases a.hyps.len() - i
        {
            proof {
                assert(a.hyps@[i as int] < o.mv@.len());
                assert(a.v(&o).hyps[i as int] == o.mv@[a.hyps@[i as int] as int]);
            }
            match self.ar.is_free(&mut self.fm, v, a.hyps[i]) { Some(false) => {} _ => return None }
            i += 1;
        }
        let l = match self.ar.mk_abs(v, l1) { Some(c) => c, None => return None };
        let ghost o1 = self.ar;
        let rr = match self.ar.mk_abs(v, r1) { Some(c) => c, None => return None };
        let ghost o2 = self.ar;
        let c = match self.ar.mk_eq(l, rr) { Some(c) => c, None => return None };
        let hyps = clone_u32s(&a.hyps);
        proof { assert(o2.ext(&o)); assert(self.ar.ext(&o)); assert(hv(self.ar.mv@, hyps@) =~= hv(o.mv@, hyps@)); }
        let r = XThm { hyps, c };
        proof { ok_abs(theory@, o.mv@[v as int], a.v(&o), r.v(&self.ar)); }
        Some(r)
    }
    /// pairs: (replacement, variable)
    pub fn inst(&mut self, theory: Ghost<Theory>, th: &Vec<(u32, u32)>, a: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), ids_ok(th@, old(self).ar.mv@.len() as int),
            sane(theory@), proved(theory@, a.v(&old(self).ar)),
            forall|i: int| 0 <= i < sv(old(self).ar.mv@, th@).len() ==> fine(theory@, (#[trigger] sv(old(self).ar.mv@, th@)[i]).0)
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] inst_result(sv(old(self).ar.mv@, th@), a.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && inst_result(sv(old(self).ar.mv@, th@), a.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        broadcast use ext_tr;
        let ghost o = self.ar;
        let ghost S = sv(o.mv@, th@);
        let mut i = 0usize;
        while i < th.len()
            invariant i <= th.len(), *self == *old(self), self.ar == o, self.wf(), ids_ok(th@, o.mv@.len() as int), S == sv(o.mv@, th@),
                forall|k: int| 0 <= k < i ==> ((#[trigger] S[k]).1 matches Tm::Var(_, y) && type_of(S[k].0) == y), forall|k: int| 0 <= k < i ==> o.mv@[(#[trigger] th@[k]).1 as int] is Var
            decreases th.len() - i
        {
            let (x, v) = th[i];
            proof { assert(th@[i as int].0 < o.mv@.len()); assert(S[i as int] == (o.mv@[x as int], o.mv@[v as int])); }
            let (xy, vy) = (self.ar.ty_of(x), self.ar.ty_of(v));
            match self.ar.node(v) { TmNode::Var(..) => {} _ => return None }
            proof { self.ar.inj_ty(xy as int, vy as int); }
            if xy != vy { return None; }
            i += 1;
        }
        let bl = Arena::filter_of(th);
        let c0 = match self.m.fresh() { Some(x) => x, None => return None };
        proof { ext_refl(&o); }
        let mut h: Vec<u32> = Vec::with_capacity(a.hyps.len());
        let mut i = 0usize;
        while i < a.hyps.len()
            invariant i <= a.hyps.len(), h.len() == i, o == old(self).ar, self.wf(), self.ar.ext(&o), a.ok(&o), 1 <= c0 <= self.m.now(), S == sv(o.mv@, th@), S == sv(self.ar.mv@, th@), ids_ok(th@, self.ar.mv@.len() as int), vars_ok(self.ar.mv@, th@), fits(bl, th@),
                self.m.ok(c0, r_subst(S), self.ar.mv@), forall|k: int| 0 <= k < i ==> (#[trigger] h@[k]) < self.ar.mv@.len() && self.ar.mv@[h@[k] as int] == vsubst(S, o.mv@[a.hyps@[k] as int])
            decreases a.hyps.len() - i
        {
            let ghost o1 = self.ar;
            proof { assert(a.hyps@[i as int] < o.mv@.len()); }
            let x = match self.ar.vsubst_rec(&mut self.m, &mut self.fm, c0, th, bl, a.hyps[i]) { Some(x) => x, None => { proof { assert(self.ar.ext(&o1)); } return None } };
            proof { assert(self.ar.ext(&o1)); sv_ext(o1.mv@, self.ar.mv@, th@); }
            h.push(x);
            i += 1;
        }
        let ghost o1 = self.ar;
        let c = match self.ar.vsubst_rec(&mut self.m, &mut self.fm, c0, th, bl, a.c) { Some(x) => x, None => { proof { assert(self.ar.ext(&o1)); } return None } };
        proof { assert(self.ar.ext(&o1));
            assert(hv(self.ar.mv@, h@) =~= hv(o.mv@, a.hyps@).map_values(|h: Tm| vsubst(S, h))); assert(hv(self.ar.mv@, a.hyps@) =~= hv(o.mv@, a.hyps@)); }
        let hyps = self.ar.image(&a.hyps, &h);
        let r = XThm { hyps, c };
        proof { ok_inst(theory@, sv(o.mv@, th@), a.v(&o), r.v(&self.ar)); }
        Some(r)
    }
    pub fn inst_type(&mut self, theory: Ghost<Theory>, th: &Vec<(u32, u32)>, a: &XThm) -> (r: Option<XThm>)
        requires old(self).wf(), a.ok(&old(self).ar), tids_ok(th@, old(self).ar.tv@.len() as int, old(self).ar.nv@.len() as int),
            sane(theory@), proved(theory@, a.v(&old(self).ar)),
            forall|i: int| 0 <= i < tsv(old(self).ar.tv@, old(self).ar.nv@, th@).len() ==> is_type(theory@, (#[trigger] tsv(old(self).ar.tv@, old(self).ar.nv@, th@)[i]).0)
        ensures final(self).wf(), final(self).ar.ext(&old(self).ar),
            r is None && !final(self).exhausted() ==> forall|out: Thm| !#[trigger] inst_type_result(tsv(old(self).ar.tv@, old(self).ar.nv@, th@), a.v(&old(self).ar), out),
            r matches Some(x) ==> x.ok(&final(self).ar) && inst_type_result(tsv(old(self).ar.tv@, old(self).ar.nv@, th@), a.v(&old(self).ar), x.v(&final(self).ar))
                && proved(theory@, x.v(&final(self).ar))
    {
        broadcast use ext_tr;
        let ghost o = self.ar;
        let ghost T = tsv(o.tv@, o.nv@, th@);
        let ghost E: Env = seq![];
        let mut env: Vec<(u32, u32)> = Vec::new();
        let c0 = match self.m.fresh() { Some(x) => x, None => return None };
        proof { ext_refl(&o); assert(sv(o.mv@, env@) =~= E); }
        let mut h: Vec<u32> = Vec::with_capacity(a.hyps.len());
        let mut i = 0usize;
        while i < a.hyps.len()
            invariant i <= a.hyps.len(), h.len() == i, o == old(self).ar, self.wf(), self.ar.ext(&o), a.ok(&o), 1 <= c0 <= self.m.now(), env@.len() == 0, E == Seq::<(Tm, Tm)>::empty(), sv(self.ar.mv@, env@) == E,
                T == tsv(self.ar.tv@, self.ar.nv@, th@), tids_ok(th@, self.ar.tv@.len() as int, self.ar.nv@.len() as int),
                self.m.ok(c0, r_inst_s(E, T), self.ar.mv@), forall|k: int| 0 <= k < i ==> (#[trigger] h@[k]) < self.ar.mv@.len() && insts(E, T, o.mv@[a.hyps@[k] as int]) == IRes::Ok(self.ar.mv@[h@[k] as int])
            decreases a.hyps.len() - i
        {
            let ghost o1 = self.ar;
            proof { assert(a.hyps@[i as int] < o.mv@.len()); }
            proof { holtrace_spec::trace::substitutions::inst_total(T, self.ar.mv@[a.hyps@[i as int] as int]); }
            let x = match self.ar.inst_rec(&mut self.m, &mut self.sm, &mut self.fm, c0, th, &mut env, true, a.hyps[i]) { XRes::Ok(x) => x, _ => { proof { assert(self.ar.ext(&o1)); } return None } };
            proof { assert(self.ar.ext(&o1)); tsv_ext(&self.ar, &o1, th@); assert(sv(self.ar.mv@, env@) =~= E); }
            h.push(x);
            i += 1;
        }
        let ghost o1 = self.ar;
        proof { holtrace_spec::trace::substitutions::inst_total(T, self.ar.mv@[a.c as int]); }
        let c = match self.ar.inst_rec(&mut self.m, &mut self.sm, &mut self.fm, c0, th, &mut env, true, a.c) { XRes::Ok(x) => x, _ => { proof { assert(self.ar.ext(&o1)); } return None } };
        proof { assert(self.ar.ext(&o1));
            let A = a.v(&o);
            assert forall|k: int| 0 <= k < A.hyps.len() implies inst_top(T, #[trigger] A.hyps[k]) is Ok by { assert(h@[k] < o1.mv@.len()); }
            assert forall|k: int| 0 <= k < A.hyps.len() implies self.ar.mv@[h@[k] as int] == inst_top(T, #[trigger] A.hyps[k])->Ok_0 by { assert(h@[k] < o1.mv@.len()); }
            assert(hv(self.ar.mv@, h@) =~= A.hyps.map_values(|h: Tm| inst_top(T, h)->Ok_0)); assert(hv(self.ar.mv@, a.hyps@) =~= A.hyps); }
        let hyps = self.ar.image(&a.hyps, &h);
        let r = XThm { hyps, c };
        proof { ok_inst_type(theory@, tsv(o.tv@, o.nv@, th@), a.v(&o), r.v(&self.ar)); }
        Some(r)
    }
}
}
