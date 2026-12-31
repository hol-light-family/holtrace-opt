//! Executable term operations: each returns exactly what the
//! specification function of the same name says.
use crate::kernel::arena::*;
use crate::kernel::index::*;
use holtrace_spec::trace::syntax_facts::*;
use crate::kernel::memo::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

pub open spec fn sv(mv: Seq<Tm>, th: Seq<(u32, u32)>) -> Seq<(Tm, Tm)> { th.map_values(|p: (u32, u32)| (mv[p.0 as int], mv[p.1 as int])) }
pub open spec fn ids_ok(th: Seq<(u32, u32)>, n: int) -> bool { forall|i: int| 0 <= i < th.len() ==> (#[trigger] th[i]).0 < n && th[i].1 < n }
pub proof fn sv_ext(mv: Seq<Tm>, mv2: Seq<Tm>, th: Seq<(u32, u32)>)
    requires ids_ok(th, mv.len() as int), mv.len() <= mv2.len(), forall|i: int| 0 <= i < mv.len() ==> #[trigger] mv2[i] == mv[i]
    ensures sv(mv2, th) == sv(mv, th), ids_ok(th, mv2.len() as int)
{ assert(sv(mv2, th) =~= sv(mv, th)); }
pub open spec fn fits(bl: u64, th: Seq<(u32, u32)>) -> bool { forall|i: int| 0 <= i < th.len() ==> bl & bit((#[trigger] th[i]).1) == bit(th[i].1) }
pub open spec fn vars_ok(mv: Seq<Tm>, th: Seq<(u32, u32)>) -> bool { forall|i: int| 0 <= i < th.len() ==> mv[(#[trigger] th[i]).1 as int] is Var }
pub open spec fn r_subst(th: Subst) -> Rel { |a: Tm, b: Tm| b == vsubst(th, a) }
pub open spec fn r_notfree(v: Tm) -> Rel { |a: Tm, b: Tm| !vfree_in(v, a) }

impl Arena {
    #[inline]
    pub fn node(&self, t: u32) -> (n: TmNode)
        requires self.wf(), t < self.mv@.len()
        ensures n == self.tms@[t as int], tm_ok(self.nv@, self.tv@, self.mv@, n, t as int), self.mv@[t as int] == tm_val(self.nv@, self.tv@, self.mv@, n), t < self.tms.len()
    { proof { reveal(Arena::wf_tms); } self.tms[t as usize] }
    #[inline]
    pub fn ty_of(&self, t: u32) -> (y: u32)
        requires self.wf(), t < self.mv@.len()
        ensures y < self.tv@.len(), self.tv@[y as int] == type_of(self.mv@[t as int])
    { proof { reveal(Arena::wf_tms); } self.tty[t as usize] }
    /// numbers are equal exactly if the terms are
    pub proof fn inj(&self, a: int, b: int)
        requires self.wf(), 0 <= a < self.mv@.len(), 0 <= b < self.mv@.len()
        ensures (a == b) <==> self.mv@[a] == self.mv@[b]
    { reveal(Arena::wf_tms); if a < b { assert(self.mv@[a] != self.mv@[b]); } if b < a { assert(self.mv@[b] != self.mv@[a]); } }
    pub proof fn inj_ty(&self, a: int, b: int)
        requires self.wf(), 0 <= a < self.tv@.len(), 0 <= b < self.tv@.len()
        ensures (a == b) <==> self.tv@[a] == self.tv@[b]
    { reveal(Arena::wf_tys); if a < b { assert(self.tv@[a] != self.tv@[b]); } if b < a { assert(self.tv@[b] != self.tv@[a]); } }
    pub proof fn inj_name(&self, a: int, b: int)
        requires self.wf_names(), 0 <= a < self.nv@.len(), 0 <= b < self.nv@.len()
        ensures (a == b) <==> self.nv@[a] == self.nv@[b]
    { reveal(Arena::wf_names); if a < b { assert(self.nv@[a] != self.nv@[b]); } if b < a { assert(self.nv@[b] != self.nv@[a]); } }

    // ------------------------------------------------------------ construction
    pub fn dest_fun(&self, y: u32) -> (r: Option<(u32, u32)>)
        requires self.wf(), y < self.tv@.len()
        ensures match r { Some(p) => is_fun(self.tv@[y as int]) && p.0 < self.tv@.len() && p.1 < self.tv@.len() && self.tv@[p.0 as int] == dom(self.tv@[y as int]) && self.tv@[p.1 as int] == cod(self.tv@[y as int]),
                          None => !is_fun(self.tv@[y as int]) }
    {
        proof { reveal(Arena::wf_tys); reveal(Arena::wf_base); assert(ty_ok(self.nv@, self.tv@, self.tys@[y as int], y as int)); }
        match &self.tys[y as usize] {
            TyNode::App(n, a) => {
                proof { self.inj_name(*n as int, self.fun_id as int); assert(self.tv@[y as int]->App_1.len() == a@.len()); }
                if *n == self.fun_id && a.len() == 2 { Some((a[0], a[1])) } else { None }
            }
            _ => None,
        }
    }
    pub fn mk_fun(&mut self, d: u32, r: u32) -> (o: Option<u32>)
        requires old(self).wf(), d < old(self).tv@.len(), r < old(self).tv@.len()
        ensures final(self).wf(), final(self).ext(old(self)), final(self).mv == old(self).mv, final(self).nv == old(self).nv,
            o is None ==> final(self).full(), final(self).tv@.len() <= old(self).tv@.len()+1,
            o matches Some(i) ==> i < final(self).tv@.len() && final(self).tv@[i as int] == fun_ty(old(self).tv@[d as int], old(self).tv@[r as int])
    {
        let a = vec![d, r];
        proof { reveal(Arena::wf_base); let tv = self.tv@; assert(a@.map_values(|k: u32| tv[k as int]) =~= seq![tv[d as int], tv[r as int]]); }
        self.mk_ty(TyNode::App(self.fun_id, a))
    }
    pub fn mk_comb(&mut self, f: u32, x: u32) -> (o: Option<u32>)
        requires old(self).wf(), f < old(self).mv@.len(), x < old(self).mv@.len()
        ensures final(self).wf(), final(self).ext(old(self)),
            o is None ==> final(self).full(),
            o matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == comb(old(self).mv@[f as int], old(self).mv@[x as int])
    {
        let ft = self.ty_of(f);
        let y = match self.dest_fun(ft) { Some(p) => p.1, None => ft };
        self.mk_tm(TmNode::Comb(f, x), y)
    }
    pub fn mk_abs(&mut self, v: u32, b: u32) -> (o: Option<u32>)
        requires old(self).wf(), v < old(self).mv@.len(), b < old(self).mv@.len(), old(self).mv@[v as int] is Var
        ensures final(self).wf(), final(self).ext(old(self)),
            o is None ==> final(self).full(),
            o matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == abs(old(self).mv@[v as int]->Var_0, old(self).mv@[v as int]->Var_1, old(self).mv@[b as int])
    {
        let ghost o = *self;
        let (vt, bt) = (self.ty_of(v), self.ty_of(b));
        let y = match self.mk_fun(vt, bt) { Some(y) => y, None => return None };
        let ghost o2 = *self;
        let r = self.mk_tm(TmNode::Abs(v, b), y);
        proof { self.ext_trans(&o2, &o); }
        r
    }
    pub fn mk_eq(&mut self, l: u32, r: u32) -> (o: Option<u32>)
        requires old(self).wf(), l < old(self).mv@.len(), r < old(self).mv@.len()
        ensures final(self).wf(), final(self).ext(old(self)),
            o is None ==> final(self).full(),
            o matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == holtrace_spec::trace::syntax::mk_eq(old(self).mv@[l as int], old(self).mv@[r as int])
    {
        let ghost o0 = *self;
        let ty = self.ty_of(l);
        proof { reveal(Arena::wf_base); }
        let a = match self.mk_fun(ty, self.bool_id) { Some(y) => y, None => return None };
        let ghost o1 = *self;
        let b = match self.mk_fun(ty, a) { Some(y) => y, None => return None };
        let ghost o2 = *self;
        proof { reveal(Arena::wf_base); o2.ext_trans(&o1, &o0); }
        let c = match self.mk_tm(TmNode::Const(self.eq_id, b), b) { Some(y) => y, None => return None };
        let ghost o3 = *self;
        proof { o3.ext_trans(&o2, &o0); }
        let d = match self.mk_comb(c, l) { Some(y) => y, None => return None };
        let ghost o4 = *self;
        proof { o4.ext_trans(&o3, &o0); }
        let e = self.mk_comb(d, r);
        proof { self.ext_trans(&o4, &o0); }
        e
    }
    /// (left side, right side, `(=) l` as a term)
    pub fn dest_eq(&self, t: u32) -> (r: Option<(u32, u32, u32)>)
        requires self.wf(), t < self.mv@.len()
        ensures match r { Some(p) => is_eq(self.mv@[t as int]) && p.0 < self.mv@.len() && p.1 < self.mv@.len() && p.2 < self.mv@.len()
                && self.mv@[p.0 as int] == eq_l(self.mv@[t as int]) && self.mv@[p.1 as int] == eq_r(self.mv@[t as int]) && self.mv@[p.2 as int] == *self.mv@[t as int]->Comb_0,
            None => !is_eq(self.mv@[t as int]) }
    {
        proof { reveal(Arena::wf_base); }
        match self.node(t) {
            TmNode::Comb(f, r) => match self.node(f) {
                TmNode::Comb(g, l) => match self.node(g) {
                    TmNode::Const(n, _) => { proof { self.inj_name(n as int, self.eq_id as int); } if n == self.eq_id { Some((l, r, f)) } else { None } }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    // ------------------------------------------------------------ order
    pub fn ord_name(&self, a: u32, b: u32) -> (r: i8)
        requires self.wf(), a < self.nv@.len(), b < self.nv@.len()
        ensures r as int == cmp_name(self.nv@[a as int], self.nv@[b as int])
    {
        proof { reveal(Arena::wf_names); cmp_name_refl(self.nv@[a as int]); }
        if a == b { return 0; }
        let (s, t) = (&self.names[a as usize], &self.names[b as usize]);
        let mut i = 0usize;
        proof { assert(s@.skip(0) =~= s@); assert(t@.skip(0) =~= t@); }
        while i < s.len() && i < t.len()
            invariant i <= s.len(), i <= t.len(), s@ == self.nv@[a as int], t@ == self.nv@[b as int], cmp_name(s@, t@) == cmp_name(s@.skip(i as int), t@.skip(i as int))
            decreases s.len() - i
        {
            if s[i] < t[i] { return -1; }
            if s[i] > t[i] { return 1; }
            proof { assert(s@.skip(i as int).skip(1) =~= s@.skip(i + 1)); assert(t@.skip(i as int).skip(1) =~= t@.skip(i + 1)); }
            i += 1;
        }
        if i < s.len() { 1 } else if i < t.len() { -1 } else { 0 }
    }
    pub fn ord_ty(&self, a: u32, b: u32) -> (r: i8)
        requires self.wf(), a < self.tv@.len(), b < self.tv@.len()
        ensures r as int == cmp_ty(self.tv@[a as int], self.tv@[b as int])
        decreases a
    {
        proof { cmp_ty_refl(self.tv@[a as int]); }
        if a == b { return 0; }
        proof { reveal(Arena::wf_tys); assert(ty_ok(self.nv@, self.tv@, self.tys@[a as int], a as int)); assert(ty_ok(self.nv@, self.tv@, self.tys@[b as int], b as int)); }
        match (&self.tys[a as usize], &self.tys[b as usize]) {
            (TyNode::Var(x), TyNode::Var(y)) => self.ord_name(*x, *y),
            (TyNode::Var(_), _) => -1,
            (_, TyNode::Var(_)) => 1,
            (TyNode::App(m, s), TyNode::App(n, t)) => {
                let c = self.ord_name(*m, *n);
                if c != 0 { return c; }
                let ghost (ta, sa, sb) = (self.tv@[a as int], self.tv@[a as int]->App_1, self.tv@[b as int]->App_1);
                let mut i = 0usize;
                while i < s.len() && i < t.len()
                    invariant self.wf(), i <= s.len(), i <= t.len(), cmp_ty(self.tv@[a as int], self.tv@[b as int]) == cmp_tys(ta, sa, sb, 0), cmp_tys(ta, sa, sb, 0) == cmp_tys(ta, sa, sb, i as nat), ta matches Ty::App(_, s2) && s2 == sa,
                        sa.len() == s.len(), sb.len() == t.len(), a < self.tv@.len(), b < self.tv@.len(),
                        forall|k: int| 0 <= k < s.len() ==> #[trigger] s@[k] < a && sa[k] == self.tv@[s@[k] as int], forall|k: int| 0 <= k < t.len() ==> #[trigger] t@[k] < b && sb[k] == self.tv@[t@[k] as int]
                    decreases s.len() - i
                {
                    let c = self.ord_ty(s[i], t[i]);
                    if c != 0 { return c; }
                    i += 1;
                }
                if i < s.len() { 1 } else if i < t.len() { -1 } else { 0 }
            }
        }
    }
    fn ord_atom(&self, a: u32, b: u32) -> (r: i8)
        requires self.wf(), a < self.mv@.len(), b < self.mv@.len(), (self.mv@[a as int] is Var && self.mv@[b as int] is Var) || (self.mv@[a as int] is Const && self.mv@[b as int] is Const)
        ensures r as int == cmp_atom(self.mv@[a as int], self.mv@[b as int])
    {
        match (self.node(a), self.node(b)) {
            (TmNode::Var(m, s), TmNode::Var(n, t)) => { let c = self.ord_name(m, n); if c != 0 { c } else { self.ord_ty(s, t) } }
            (TmNode::Const(m, s), TmNode::Const(n, t)) => { let c = self.ord_name(m, n); if c != 0 { c } else { self.ord_ty(s, t) } }
            _ => 0,
        }
    }
    fn ord_var(&self, env: &Vec<(u32, u32)>, a: u32, b: u32) -> (r: i8)
        requires self.wf(), a < self.mv@.len(), b < self.mv@.len(), self.mv@[a as int] is Var && self.mv@[b as int] is Var, ids_ok(env@, self.mv@.len() as int)
        ensures r as int == ordav(sv(self.mv@, env@), self.mv@[a as int], self.mv@[b as int])
    {
        let mut k = env.len();
        let ghost e = sv(self.mv@, env@);
        proof { assert(e.take(k as int) =~= e); }
        while k > 0
            invariant self.wf(), k <= env.len(), e == sv(self.mv@, env@), a < self.mv@.len(), b < self.mv@.len(), ids_ok(env@, self.mv@.len() as int),
                ordav(e, self.mv@[a as int], self.mv@[b as int]) == ordav(e.take(k as int), self.mv@[a as int], self.mv@[b as int])
            decreases k
        {
            let (p, q) = env[k - 1];
            proof {
                assert(e.take(k as int).last() == (self.mv@[p as int], self.mv@[q as int])); assert(e.take(k as int).drop_last() =~= e.take(k - 1));
                self.inj(a as int, p as int); self.inj(b as int, q as int);
            }
            if a == p { return if b == q { 0 } else { -1 }; }
            if b == q { return 1; }
            k -= 1;
        }
        self.ord_atom(a, b)
    }
    pub fn ord(&self, env: &mut Vec<(u32, u32)>, triv: bool, a: u32, b: u32) -> (r: i8)
        requires self.wf(), a < self.mv@.len(), b < self.mv@.len(), ids_ok(old(env)@, self.mv@.len() as int), triv ==> trivial(sv(self.mv@, old(env)@))
        ensures final(env)@ == old(env)@, r as int == orda(sv(self.mv@, old(env)@), self.mv@[a as int], self.mv@[b as int])
        decreases a
    {
        if triv && a == b { proof { orda_refl(sv(self.mv@, env@), self.mv@[a as int]); } return 0; }
        match (self.node(a), self.node(b)) {
            (TmNode::Var(..), TmNode::Var(..)) => self.ord_var(env, a, b),
            (TmNode::Const(..), TmNode::Const(..)) => self.ord_atom(a, b),
            (TmNode::Comb(s1, t1), TmNode::Comb(s2, t2)) => {
                let c = self.ord(env, triv, s1, s2);
                if c != 0 { c } else { self.ord(env, triv, t1, t2) }
            }
            (TmNode::Abs(v1, t1), TmNode::Abs(v2, t2)) => {
                let (y1, y2) = (self.ty_of(v1), self.ty_of(v2));
                let c = self.ord_ty(y1, y2);
                if c != 0 { return c; }
                let ghost e0 = env@;
                env.push((v1, v2));
                proof {
                    assert(sv(self.mv@, env@) =~= sv(self.mv@, e0).push((self.mv@[v1 as int], self.mv@[v2 as int])));
                    if triv && v1 == v2 { assert forall|i: int| 0 <= i < sv(self.mv@, env@).len() implies (#[trigger] sv(self.mv@, env@)[i]).0 == sv(self.mv@, env@)[i].1 by { if i < e0.len() { assert(sv(self.mv@, e0)[i].0 == sv(self.mv@, e0)[i].1); } } }
                }
                let r = self.ord(env, triv && v1 == v2, t1, t2);
                env.pop();
                proof { assert(env@ =~= e0); }
                r
            }
            (TmNode::Const(..), _) => -1,
            (_, TmNode::Const(..)) => 1,
            (TmNode::Var(..), _) => -1,
            (_, TmNode::Var(..)) => 1,
            (TmNode::Comb(..), _) => -1,
            (_, TmNode::Comb(..)) => 1,
        }
    }
    pub fn alpha_ord(&self, a: u32, b: u32) -> (r: i8)
        requires self.wf(), a < self.mv@.len(), b < self.mv@.len()
        ensures r as int == alphaorder(self.mv@[a as int], self.mv@[b as int])
    {
        let mut env: Vec<(u32, u32)> = Vec::new();
        proof { assert(sv(self.mv@, env@) =~= seq![]); }
        self.ord(&mut env, true, a, b)
    }

    // ------------------------------------------------------------ free variables
    fn free_rec(&self, fm: &mut Memo, c: u64, v: u32, t: u32) -> (r: bool)
        requires self.wf(), v < self.mv@.len(), t < self.mv@.len(), self.mv@[v as int] is Var, old(fm).wf(), 1 <= c <= old(fm).now(), old(fm).ok(c, r_notfree(self.mv@[v as int]), self.mv@)
        ensures final(fm).wf(), final(fm).now() == old(fm).now(), final(fm).ok(c, r_notfree(self.mv@[v as int]), self.mv@), r == vfree_in(self.mv@[v as int], self.mv@[t as int])
        decreases t
    {
        proof { reveal(Arena::wf_tms); reveal(Arena::wf_vb); assert(((v & 63) as u64) < 64) by (bit_vector); }
        if self.vb[t as usize] & (1u64 << ((v & 63) as u64)) == 0 { proof { assert(self.vb@[t as int] & bit(v) == 0); } return false; }
        match self.node(t) {
            TmNode::Var(..) => { proof { self.inj(t as int, v as int); } t == v }
            TmNode::Const(..) => false,
            TmNode::Comb(a, b) => {
                if fm.get(c, t).is_some() { return false; }
                let r = self.free_rec(fm, c, v, a) || self.free_rec(fm, c, v, b);
                if !r { fm.put(c, t, t); }
                r
            }
            TmNode::Abs(x, b) => {
                proof { self.inj(x as int, v as int); }
                if x == v { return false; }
                if fm.get(c, t).is_some() { return false; }
                let r = self.free_rec(fm, c, v, b);
                if !r { fm.put(c, t, t); }
                r
            }
        }
    }
    pub fn is_free(&self, fm: &mut Memo, v: u32, t: u32) -> (r: Option<bool>)
        requires self.wf(), v < self.mv@.len(), t < self.mv@.len(), self.mv@[v as int] is Var, old(fm).wf()
        ensures final(fm).wf(), r is None ==> final(fm).exhausted(), r matches Some(b) ==> b == vfree_in(self.mv@[v as int], self.mv@[t as int])
    {
        let c = match fm.fresh() { Some(c) => c, None => return None };
        Some(self.free_rec(fm, c, v, t))
    }
}
}
