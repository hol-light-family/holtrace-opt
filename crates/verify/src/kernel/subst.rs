//! vsubst: substitution of terms for variables, with HOL Light's renaming.
use crate::kernel::arena::*;
use holtrace_spec::trace::syntax_facts::*;
use crate::kernel::memo::*;
use crate::kernel::ops::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

impl Arena {
    pub fn filter_of(th: &Vec<(u32, u32)>) -> (bl: u64) ensures fits(bl, th@) {
        let mut bl = 0u64;
        let mut i = 0usize;
        while i < th.len()
            invariant i <= th.len(), forall|k: int| 0 <= k < i ==> bl & bit((#[trigger] th@[k]).1) == bit(th@[k].1)
            decreases th.len() - i
        {
            let v = th[i].1;
            proof { assert(((v & 63) as u64) < 64) by (bit_vector); }
            let w = 1u64 << ((v & 63) as u64);
            proof {
                assert((bl | w) & w == w) by (bit_vector);
                assert forall|k: int| 0 <= k < i implies (bl | w) & bit((#[trigger] th@[k]).1) == bit(th@[k].1) by { let x = bit(th@[k].1); assert((bl | w) & x == x) by (bit_vector) requires bl & x == x; }
            }
            bl = bl | w;
            i += 1;
        }
        bl
    }
    /// Var with one more prime
    pub fn primed(&mut self, v: u32) -> (r: Option<u32>)
        requires old(self).wf(), v < old(self).mv@.len(), old(self).mv@[v as int] is Var
        ensures r is None ==> final(self).full(),
            final(self).wf(), final(self).ext(old(self)),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == Tm::Var(old(self).mv@[v as int]->Var_0.push(39u8), old(self).mv@[v as int]->Var_1)
    {
        let ghost o = *self;
        match self.node(v) {
            TmNode::Var(n, y) => {
                proof { reveal(Arena::wf_names); }
                let mut s = clone_bytes(&self.names[n as usize]);
                s.push(39u8);
                proof {
                    if self.wire@ {
                        assert(holtrace_spec::spelling::printable_name(self.nv@[n as int]));
                        assert forall|i:int|0<=i<s.len() implies 32<=#[trigger] s@[i]<=126 by {
                            if i<self.nv@[n as int].len() {assert(self.nv@[n as int][i]==s@[i]);}
                        }
                    }
                }
                let m = match self.name(s) { Some(m) => m, None => return None };
                let ghost o1 = *self;
                let r = self.mk_tm(TmNode::Var(m, y), y);
                proof { self.ext_trans(&o1, &o); }
                r
            }
            _ => None,
        }
    }
    /// the variable that `variant` picks, avoiding the free variables of t
    fn variant_of(&mut self, fm: &mut Memo, v: u32, t: u32) -> (r: Option<u32>)
        requires old(self).wf(), v < old(self).mv@.len(), t < old(self).mv@.len(), old(self).mv@[v as int] is Var, old(fm).wf()
        ensures r is None ==> final(self).full() || final(fm).exhausted(),
            final(self).wf(), final(self).ext(old(self)), final(fm).wf(),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == Tm::Var(variant(free_in(old(self).mv@[t as int]), old(self).mv@[v as int]->Var_0, old(self).mv@[v as int]->Var_1), old(self).mv@[v as int]->Var_1)
    {
        let ghost (o, n, ty) = (*self, self.mv@[v as int]->Var_0, self.mv@[v as int]->Var_1);
        let ghost av = free_in(o.mv@[t as int]);
        let ghost mut k: nat = 0;
        let mut w = v;
        loop
            invariant o == *old(self), self.wf(), self.ext(&o), fm.wf(), w < self.mv@.len(), t < o.mv@.len(), self.mv@[w as int] == Tm::Var(primes(n, k), ty), av == free_in(o.mv@[t as int]),
                forall|j: nat| j < k ==> av(Tm::Var(#[trigger] primes(n, j), ty))
            ensures w < self.mv@.len(), self.mv@[w as int] == Tm::Var(primes(n, k), ty), is_variant_count(av, n, ty, k)
            decreases holtrace_spec::trace::refine::longest(o.mv@[t as int]) + 1 - k
        {
            match self.is_free(fm, w, t) { None => return None, Some(b) => if !b { break; } }
            proof {
                holtrace_spec::trace::refine::longest_is(o.mv@[t as int], primes(n, k), ty);
                primes_len(n, k);
            }
            let ghost o1 = *self;
            w = match self.primed(w) { Some(x) => x, None => return None };
            proof { self.ext_trans(&o1, &o); primes_step(n, k); k = k + 1; }
        }
        proof { variant_is(av, n, ty, k); }
        Some(w)
    }
    fn captured(&self, fm: &mut Memo, th: &Vec<(u32, u32)>, v: u32, s: u32) -> (r: Option<bool>)
        requires self.wf(), old(fm).wf(), ids_ok(th@, self.mv@.len() as int), vars_ok(self.mv@, th@), v < self.mv@.len(), s < self.mv@.len(), self.mv@[v as int] is Var
        ensures r is None ==> final(fm).exhausted(),
            final(fm).wf(), r matches Some(b) ==> b == captures(sv(self.mv@, th@), self.mv@[v as int], self.mv@[s as int])
    {
        let mut i = 0usize;
        let ghost S = sv(self.mv@, th@);
        while i < th.len()
            invariant i <= th.len(), S == sv(self.mv@, th@), self.wf(), fm.wf(), ids_ok(th@, self.mv@.len() as int), vars_ok(self.mv@, th@), v < self.mv@.len(), s < self.mv@.len(), self.mv@[v as int] is Var,
                forall|k: int| 0 <= k < i ==> !(vfree_in(self.mv@[v as int], (#[trigger] S[k]).0) && vfree_in(S[k].1, self.mv@[s as int]))
            decreases th.len() - i
        {
            let (t, x) = th[i];
            let a = match self.is_free(fm, v, t) { Some(b) => b, None => return None };
            if a {
                let b = match self.is_free(fm, x, s) { Some(b) => b, None => return None };
                if b { proof { assert(S[i as int].0 == self.mv@[t as int]); } return Some(true); }
            }
            i += 1;
        }
        Some(false)
    }
    /// th without the pairs for v; None if there are none
    fn drop_var(&self, th: &Vec<(u32, u32)>, v: u32) -> (r: Option<Vec<(u32, u32)>>)
        requires self.wf(), ids_ok(th@, self.mv@.len() as int), vars_ok(self.mv@, th@), v < self.mv@.len()
        ensures match r { Some(t2) => sv(self.mv@, t2@) == without(sv(self.mv@, th@), self.mv@[v as int]) && ids_ok(t2@, self.mv@.len() as int) && vars_ok(self.mv@, t2@),
                          None => without(sv(self.mv@, th@), self.mv@[v as int]) == sv(self.mv@, th@) }
    {
        let ghost S = sv(self.mv@, th@);
        let ghost x = self.mv@[v as int];
        let mut i = 0usize; let mut hit = false;
        while i < th.len()
            invariant i <= th.len(), self.wf(), S == sv(self.mv@, th@), x == self.mv@[v as int], ids_ok(th@, self.mv@.len() as int), v < self.mv@.len(),
                !hit ==> forall|k: int| 0 <= k < i ==> (#[trigger] S[k]).1 != x
            decreases th.len() - i
        { proof { self.inj(th@[i as int].1 as int, v as int); } if th[i].1 == v { hit = true; } i += 1; }
        if !hit { proof { without_in(S, x); } return None; }
        let mut out: Vec<(u32, u32)> = Vec::new();
        let mut i = 0usize;
        proof { assert(S.take(0) =~= seq![]); assert(without(seq![], x) =~= seq![]) by { reveal(Seq::filter); } assert(sv(self.mv@, out@) =~= seq![]); }
        while i < th.len()
            invariant i <= th.len(), self.wf(), S == sv(self.mv@, th@), x == self.mv@[v as int], ids_ok(th@, self.mv@.len() as int), vars_ok(self.mv@, th@), v < self.mv@.len(),
                sv(self.mv@, out@) == without(S.take(i as int), x), ids_ok(out@, self.mv@.len() as int), vars_ok(self.mv@, out@)
            decreases th.len() - i
        {
            let p = th[i];
            proof {
                self.inj(p.1 as int, v as int);
                assert(S.take(i + 1) =~= S.take(i as int).push(S[i as int]));
                without_push(S.take(i as int), S[i as int], x);
                assert(sv(self.mv@, out@.push(p)) =~= sv(self.mv@, out@).push(S[i as int]));
            }
            if p.1 != v { out.push(p); }
            i += 1;
        }
        proof { assert(S.take(i as int) =~= S); }
        Some(out)
    }

    pub fn vsubst_rec(&mut self, m: &mut Memo, fm: &mut Memo, c: u64, th: &Vec<(u32, u32)>, bl: u64, t: u32) -> (r: Option<u32>)
        requires old(self).wf(), old(m).wf(), old(fm).wf(), 1 <= c <= old(m).now(), ids_ok(th@, old(self).mv@.len() as int), vars_ok(old(self).mv@, th@), fits(bl, th@), t < old(self).mv@.len(),
            old(m).ok(c, r_subst(sv(old(self).mv@, th@)), old(self).mv@)
        ensures r is None ==> final(self).full() || final(m).exhausted() || final(fm).exhausted(),
            final(self).wf(), final(self).ext(old(self)), final(m).wf(), final(fm).wf(), final(m).frame(old(m), c), final(m).ok(c, r_subst(sv(old(self).mv@, th@)), final(self).mv@),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == vsubst(sv(old(self).mv@, th@), old(self).mv@[t as int])
        decreases t, 1nat
    {
        let ghost (o, om, S) = (*self, *m, sv(self.mv@, th@));
        let ghost rel = r_subst(S);
        proof { reveal(Arena::wf_tms); }
        if self.vb[t as usize] & bl == 0 {
            proof {
                let w = self.vb@[t as int];
                assert forall|i: int| 0 <= i < S.len() implies !vfree_in((#[trigger] S[i]).1, self.mv@[t as int]) by {
                    reveal(Arena::wf_vb);
                    let v = th@[i].1; let x = bit(v);
                    assert(bl & x == x);
                    assert(w & x == 0) by (bit_vector) requires w & bl == 0, bl & x == x;
                    assert(self.vb@[t as int] & bit(v) == 0);
                    assert(self.mv@[v as int] is Var);
                }
                vsubst_miss(S, self.mv@[t as int]);
            }
            return Some(t);
        }
        match self.node(t) {
            TmNode::Var(..) => {
                let mut i = 0usize;
                proof { assert(S.skip(0) =~= S); }
                while i < th.len()
                    invariant i <= th.len(), self.wf(), *self == o, S == sv(self.mv@, th@), ids_ok(th@, self.mv@.len() as int), t < self.mv@.len(), *m == om, m.ok(c, rel, self.mv@), rel == r_subst(S), fm.wf(), m.wf(),
                        self.mv@[t as int] is Var, lookup(S, self.mv@[t as int]) == lookup(S.skip(i as int), self.mv@[t as int])
                    decreases th.len() - i
                {
                    proof { self.inj(th@[i as int].1 as int, t as int); assert(S.skip(i as int)[0] == S[i as int]); assert(S.skip(i as int).skip(1) =~= S.skip(i + 1)); }
                    if th[i].1 == t { return Some(th[i].0); }
                    i += 1;
                }
                Some(t)
            }
            TmNode::Const(..) => Some(t),
            TmNode::Comb(a, b) => {
                if let Some(r) = m.get(c, t) { return Some(r); }
                let a2 = match self.vsubst_rec(m, fm, c, th, bl, a) { Some(x) => x, None => return None };
                let ghost (o1, m1) = (*self, *m);
                proof { sv_ext(o.mv@, o1.mv@, th@); assert(vars_ok(o1.mv@, th@)); }
                let b2 = match self.vsubst_rec(m, fm, c, th, bl, b) { Some(x) => x, None => { proof { self.ext_trans(&o1, &o); m.frame_trans(&m1, &om, c, c); } return None } };
                let ghost (o2, m2) = (*self, *m);
                proof { o2.ext_trans(&o1, &o); m2.frame_trans(&m1, &om, c, c); }
                let r = if a2 == a && b2 == b { t } else { match self.mk_comb(a2, b2) { Some(x) => x, None => { proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); } return None } } };
                proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); }
                m.put(c, t, r);
                proof { m.frame_trans(&m2, &om, c, c); }
                Some(r)
            }
            TmNode::Abs(v, s) => {
                if let Some(r) = m.get(c, t) { return Some(r); }
                let r = match self.vsubst_abs(m, fm, c, th, bl, t, v, s) { Some(x) => x, None => return None };
                let ghost m2 = *m;
                m.put(c, t, r);
                proof { m.frame_trans(&m2, &om, c, c); }
                Some(r)
            }
        }
    }
    fn vsubst_abs(&mut self, m: &mut Memo, fm: &mut Memo, c: u64, th: &Vec<(u32, u32)>, bl: u64, t: u32, v: u32, s: u32) -> (r: Option<u32>)
        requires old(self).wf(), old(m).wf(), old(fm).wf(), 1 <= c <= old(m).now(), ids_ok(th@, old(self).mv@.len() as int), vars_ok(old(self).mv@, th@), fits(bl, th@), t < old(self).mv@.len(),
            old(m).ok(c, r_subst(sv(old(self).mv@, th@)), old(self).mv@), v < t, s < t, old(self).mv@[v as int] is Var,
            old(self).mv@[t as int] == abs(old(self).mv@[v as int]->Var_0, old(self).mv@[v as int]->Var_1, old(self).mv@[s as int])
        ensures r is None ==> final(self).full() || final(m).exhausted() || final(fm).exhausted(),
            final(self).wf(), final(self).ext(old(self)), final(m).wf(), final(fm).wf(), final(m).frame(old(m), c), final(m).ok(c, r_subst(sv(old(self).mv@, th@)), final(self).mv@),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == vsubst(sv(old(self).mv@, th@), old(self).mv@[t as int])
        decreases t, 0nat
    {
        let ghost (o, om, S) = (*self, *m, sv(self.mv@, th@));
        let ghost (rel, x) = (r_subst(S), self.mv@[v as int]);
        let ghost S1 = without(S, x);
        match self.drop_var(th, v) {
            None => {
                let s1 = match self.vsubst_rec(m, fm, c, th, bl, s) { Some(z) => z, None => return None };
                let ghost (o1, m1) = (*self, *m);
                proof { self.inj(s1 as int, s as int); sv_ext(o.mv@, o1.mv@, th@); assert(vars_ok(o1.mv@, th@)); }
                if th.len() == 0 || s1 == s { return Some(t); }
                let r = self.under(m, fm, th, v, s, s1);
                proof { self.ext_trans(&o1, &o); m.frame_trans(&m1, &om, c, 0); m.ok_frame(&m1, c, 0, rel, o1.mv@, self.mv@); }
                r
            }
            Some(th1) => {
                if th1.len() == 0 { return Some(t); }
                let bl1 = Self::filter_of(&th1);
                let c1 = match m.fresh() { Some(z) => z, None => { proof { m.ok_frame(&om, c, 0, rel, o.mv@, o.mv@); } return None } };
                let ghost m0 = *m;
                proof { m0.ok_frame(&om, c, 0, rel, o.mv@, o.mv@); }
                let s1 = match self.vsubst_rec(m, fm, c1, &th1, bl1, s) { Some(z) => z, None => { proof { m.frame_trans(&m0, &om, c, c1); m.ok_frame(&m0, c, c1, rel, o.mv@, self.mv@); } return None } };
                let ghost (o1, m1) = (*self, *m);
                proof { m1.frame_trans(&m0, &om, c, c1); m1.ok_frame(&m0, c, c1, rel, o.mv@, self.mv@); self.inj(s1 as int, s as int); sv_ext(o.mv@, o1.mv@, th1@); assert(vars_ok(o1.mv@, th1@)); }
                if s1 == s { return Some(t); }
                let r = self.under(m, fm, &th1, v, s, s1);
                proof { self.ext_trans(&o1, &o); m.frame_trans(&m1, &om, c, 0); m.ok_frame(&m1, c, 0, rel, o1.mv@, self.mv@); }
                r
            }
        }
    }
    /// The rest of the abstraction case, once s1 = vsubst th1 s differs from s.
    fn under(&mut self, m: &mut Memo, fm: &mut Memo, th1: &Vec<(u32, u32)>, v: u32, s: u32, s1: u32) -> (r: Option<u32>)
        requires old(self).wf(), old(m).wf(), old(fm).wf(), ids_ok(th1@, old(self).mv@.len() as int), vars_ok(old(self).mv@, th1@),
            v < old(self).mv@.len(), s < old(self).mv@.len(), s1 < old(self).mv@.len(), old(self).mv@[v as int] is Var,
            old(self).mv@[s1 as int] == vsubst(sv(old(self).mv@, th1@), old(self).mv@[s as int])
        ensures r is None ==> final(self).full() || final(m).exhausted() || final(fm).exhausted(),
            final(self).wf(), final(self).ext(old(self)), final(m).wf(), final(fm).wf(), final(m).frame(old(m), 0),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == ({
                let x = old(self).mv@[v as int]; let S1 = sv(old(self).mv@, th1@); let b = old(self).mv@[s as int]; let b1 = old(self).mv@[s1 as int];
                if captures(S1, x, b) { let n2 = variant(free_in(b1), x->Var_0, x->Var_1); abs(n2, x->Var_1, vsubst(seq![(Tm::Var(n2, x->Var_1), x)] + S1, b)) }
                else { abs(x->Var_0, x->Var_1, b1) } })
        decreases s, 2nat
    {
        let ghost (o, om) = (*self, *m);
        let ghost S1 = sv(self.mv@, th1@);
        let cap = match self.captured(fm, th1, v, s) { Some(b) => b, None => return None };
        if !cap { return self.mk_abs(v, s1); }
        let v2 = match self.variant_of(fm, v, s1) { Some(z) => z, None => return None };
        let ghost o1 = *self;
        let mut th3: Vec<(u32, u32)> = Vec::new();
        th3.push((v2, v));
        let mut i = 0usize;
        while i < th1.len()
            invariant i <= th1.len(), th3@.len() == i + 1, th3@[0] == (v2, v), forall|k: int| 0 <= k < i ==> #[trigger] th3@[k + 1] == th1@[k]
            decreases th1.len() - i
        { th3.push(th1[i]); i += 1; }
        proof {
            assert forall|k: int| 0 <= k < th3@.len() implies (#[trigger] th3@[k]).0 < o1.mv@.len() && th3@[k].1 < o1.mv@.len() && o1.mv@[th3@[k].1 as int] is Var by { if k > 0 { assert(th3@[(k - 1) + 1] == th1@[k - 1]); assert(o.mv@[th1@[k - 1].1 as int] is Var); } }
            assert(sv(o1.mv@, th3@) =~= seq![(o1.mv@[v2 as int], o.mv@[v as int])] + S1) by {
                assert forall|k: int| 0 <= k < th3@.len() implies #[trigger] sv(o1.mv@, th3@)[k] == (seq![(o1.mv@[v2 as int], o.mv@[v as int])] + S1)[k] by { if k > 0 { assert(th3@[(k - 1) + 1] == th1@[k - 1]); } }
            }
        }
        let bl3 = Self::filter_of(&th3);
        let c3 = match m.fresh() { Some(z) => z, None => return None };
        let ghost m1 = *m;
        let b2 = match self.vsubst_rec(m, fm, c3, &th3, bl3, s) { Some(z) => z, None => { proof { self.ext_trans(&o1, &o); m.frame_trans(&m1, &om, 0, c3); } return None } };
        let ghost o2 = *self;
        proof { o2.ext_trans(&o1, &o); m.frame_trans(&m1, &om, 0, c3); }
        let r = self.mk_abs(v2, b2);
        proof { self.ext_trans(&o2, &o); }
        r
    }
}
pub fn clone_bytes(a: &Vec<u8>) -> (r: Vec<u8>) ensures r@ == a@ {
    let mut r: Vec<u8> = Vec::with_capacity(a.len());
    let mut i = 0usize;
    while i < a.len() invariant i <= a.len(), r@ == a@.take(i as int) decreases a.len() - i { r.push(a[i]); proof { assert(a@.take(i + 1) =~= a@.take(i as int).push(a@[i as int])); } i += 1; }
    proof { assert(a@.take(i as int) =~= a@); }
    r
}
}
