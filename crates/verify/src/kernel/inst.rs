//! Type substitution, `inst`, and the variable lists that definitions need.
use crate::kernel::arena::*;
use holtrace_spec::trace::syntax_facts::*;
use crate::kernel::memo::*;
use crate::kernel::ops::*;
use holtrace_spec::trace::syntax::*;
use crate::kernel::subst::*;
use vstd::prelude::*;
verus! {

pub open spec fn tsv(tv: Seq<Ty>, nv: Seq<Name>, th: Seq<(u32, u32)>) -> TySubst { th.map_values(|p: (u32, u32)| (tv[p.0 as int], nv[p.1 as int])) }
pub open spec fn tids_ok(th: Seq<(u32, u32)>, n: int, m: int) -> bool { forall|i: int| 0 <= i < th.len() ==> (#[trigger] th[i]).0 < n && th[i].1 < m }
pub open spec fn r_inst_s(env: Env, th: TySubst) -> Rel { |a: Tm, b: Tm| insts(env, th, a) == IRes::Ok(b) }
/// A recursive call returns a term, signals capture, or exhausts a table or memo.
pub enum XRes { Ok(u32), Clash(u32), Stop }

pub proof fn tsv_ext(a: &Arena, o: &Arena, th: Seq<(u32, u32)>)
    requires a.ext(o), tids_ok(th, o.tv@.len() as int, o.nv@.len() as int)
    ensures tsv(a.tv@, a.nv@, th) == tsv(o.tv@, o.nv@, th), tids_ok(th, a.tv@.len() as int, a.nv@.len() as int)
{ assert(tsv(a.tv@, a.nv@, th) =~= tsv(o.tv@, o.nv@, th)); }

impl Arena {
    pub fn type_subst(&mut self, th: &Vec<(u32, u32)>, y: u32) -> (r: Option<u32>)
        requires old(self).wf(), tids_ok(th@, old(self).tv@.len() as int, old(self).nv@.len() as int), y < old(self).tv@.len()
        ensures r is None ==> final(self).full(),
            final(self).wf(), final(self).ext(old(self)), final(self).mv == old(self).mv, final(self).nv == old(self).nv,
            r matches Some(i) ==> i < final(self).tv@.len() && final(self).tv@[i as int] == type_subst(tsv(old(self).tv@, old(self).nv@, th@), old(self).tv@[y as int])
        decreases y
    {
        let ghost (o, T, ty) = (*self, tsv(self.tv@, self.nv@, th@), self.tv@[y as int]);
        proof { reveal(Arena::wf_tys); assert(ty_ok(self.nv@, self.tv@, self.tys@[y as int], y as int)); }
        if !self.tyv[y as usize] { proof { assert(ty_no_tyvars(ty)); type_subst_id(T, ty); } return Some(y); }
        let (n, args) = match &self.tys[y as usize] {
            TyNode::Var(n) => {
                let n = *n;
                let mut i = 0usize;
                proof { assert(T.skip(0) =~= T); }
                while i < th.len()
                    invariant i <= th.len(), self.wf(), *self == o, T == tsv(self.tv@, self.nv@, th@), tids_ok(th@, self.tv@.len() as int, self.nv@.len() as int), n < self.nv@.len(), o == *old(self), y < o.tv@.len(), o.tv@[y as int] == Ty::Var(o.nv@[n as int]),
                        ty_lookup(T, self.nv@[n as int]) == ty_lookup(T.skip(i as int), self.nv@[n as int])
                    decreases th.len() - i
                {
                    proof { self.inj_name(th@[i as int].1 as int, n as int); assert(T.skip(i as int)[0] == T[i as int]); assert(T.skip(i as int).skip(1) =~= T.skip(i + 1)); }
                    if th[i].1 == n { return Some(th[i].0); }
                    i += 1;
                }
                return Some(y);
            }
            TyNode::App(n, a) => (*n, clone_u32s(a)),
        };
        let ghost s = ty->App_1;
        proof { assert(s.len() == args@.len()); assert(forall|k: int| 0 <= k < args.len() ==> #[trigger] args@[k] < y && s[k] == o.tv@[args@[k] as int]); }
        let mut out: Vec<u32> = Vec::new();
        let mut i = 0usize;
        while i < args.len()
            invariant i <= args.len(), i == out.len(), o == *old(self), self.wf(), self.ext(&o), self.mv == o.mv, self.nv == o.nv, T == tsv(o.tv@, o.nv@, th@), tids_ok(th@, o.tv@.len() as int, o.nv@.len() as int),
                y < o.tv@.len(), s.len() == args.len(), forall|k: int| 0 <= k < args.len() ==> #[trigger] args@[k] < y && s[k] == o.tv@[args@[k] as int],
                forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]) < self.tv@.len() && self.tv@[out@[k] as int] == type_subst(T, s[k])
            decreases args.len() - i
        {
            let ghost o1 = *self;
            proof { tsv_ext(&o1, &o, th@); assert(args@[i as int] < y); }
            let r = match self.type_subst(th, args[i]) { Some(r) => r, None => { proof { self.ext_trans(&o1, &o); } return None } };
            proof { self.ext_trans(&o1, &o); }
            out.push(r);
            i += 1;
        }
        let ghost o1 = *self;
        proof { assert(ty_val(o1.nv@, o1.tv@, TyNode::App(n, out))->App_1 =~= type_subst(T, ty)->App_1); }
        let r = self.mk_ty(TyNode::App(n, out));
        proof { self.ext_trans(&o1, &o); }
        r
    }
    fn retype(&mut self, th: &Vec<(u32, u32)>, v: u32) -> (r: Option<u32>)
        requires old(self).wf(), tids_ok(th@, old(self).tv@.len() as int, old(self).nv@.len() as int), v < old(self).mv@.len(), old(self).mv@[v as int] is Var
        ensures r is None ==> final(self).full(),
            final(self).wf(), final(self).ext(old(self)),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == Tm::Var(old(self).mv@[v as int]->Var_0, type_subst(tsv(old(self).tv@, old(self).nv@, th@), old(self).mv@[v as int]->Var_1))
    {
        let ghost o = *self;
        match self.node(v) {
            TmNode::Var(n, y) => {
                let y2 = match self.type_subst(th, y) { Some(x) => x, None => return None };
                let ghost o1 = *self;
                let r = self.mk_tm(TmNode::Var(n, y2), y2);
                proof { self.ext_trans(&o1, &o); }
                r
            }
            _ => None,
        }
    }

    /// The free variables of t.
    pub fn frees(&self, t: u32) -> (r: Vec<u32>)
        requires self.wf(), t < self.mv@.len()
        ensures forall|i: int| 0 <= i < r.len() ==> (#[trigger] r@[i]) < self.mv@.len() && self.mv@[r@[i] as int] is Var && vfree_in(self.mv@[r@[i] as int], self.mv@[t as int]),
            forall|x: Tm| #[trigger] vfree_in(x, self.mv@[t as int]) ==> exists|i: int| 0 <= i < r.len() && self.mv@[#[trigger] r@[i] as int] == x
        decreases t
    {
        let mut r: Vec<u32> = Vec::new();
        match self.node(t) {
            TmNode::Var(..) => { r.push(t); proof { assert(r@[0] == t); } r }
            TmNode::Const(..) => r,
            TmNode::Comb(a, b) => {
                let mut r = self.frees(a);
                let ghost ra = r@;
                let rb = self.frees(b);
                let mut i = 0usize;
                while i < rb.len()
                    invariant i <= rb.len(), ra.len() <= r.len(), forall|k: int| 0 <= k < ra.len() ==> #[trigger] r@[k] == ra[k],
                        forall|k: int| 0 <= k < r.len() ==> ra.contains(#[trigger] r@[k]) || rb@.contains(r@[k]),
                        forall|k: int| 0 <= k < i ==> r@.contains(#[trigger] rb@[k])
                    decreases rb.len() - i
                {
                    let x = rb[i];
                    let ghost r0 = r@;
                    if !has_u32(&r, x) { r.push(x); }
                    proof {
                        assert forall|k: int| 0 <= k < i + 1 implies r@.contains(#[trigger] rb@[k]) by {
                            if k < i { let j = choose|j: int| 0 <= j < r0.len() && r0[j] == rb@[k]; assert(r@[j] == rb@[k]); }
                            else if r@.len() > r0.len() { assert(r@[r@.len() - 1] == x); }
                        }
                    }
                    i += 1;
                }
                proof {
                    let T = self.mv@[t as int];
                    assert forall|x: Tm| #[trigger] vfree_in(x, T) implies exists|i: int| 0 <= i < r.len() && self.mv@[#[trigger] r@[i] as int] == x by {
                        if vfree_in(x, self.mv@[a as int]) { let j = choose|j: int| 0 <= j < ra.len() && self.mv@[#[trigger] ra[j] as int] == x; assert(self.mv@[r@[j] as int] == x); }
                        else { assert(vfree_in(x, self.mv@[b as int])); let j = choose|j: int| 0 <= j < rb.len() && self.mv@[#[trigger] rb@[j] as int] == x; assert(r@.contains(rb@[j])); let k = choose|k: int| 0 <= k < r.len() && r@[k] == rb@[j]; assert(self.mv@[r@[k] as int] == x); }
                    }
                    assert forall|k: int| 0 <= k < r.len() implies (#[trigger] r@[k]) < self.mv@.len() && self.mv@[r@[k] as int] is Var && vfree_in(self.mv@[r@[k] as int], T) by {
                        if ra.contains(r@[k]) { let j = choose|j: int| 0 <= j < ra.len() && ra[j] == r@[k]; assert(ra[j] < self.mv@.len()); }
                        else { let j = choose|j: int| 0 <= j < rb.len() && rb@[j] == r@[k]; assert(rb@[j] < self.mv@.len()); }
                    }
                }
                r
            }
            TmNode::Abs(v, b) => {
                let rb = self.frees(b);
                let mut i = 0usize;
                while i < rb.len()
                    invariant i <= rb.len(), forall|k: int| 0 <= k < r.len() ==> rb@.contains(#[trigger] r@[k]) && r@[k] != v,
                        forall|k: int| 0 <= k < i && #[trigger] rb@[k] != v ==> r@.contains(rb@[k])
                    decreases rb.len() - i
                {
                    let x = rb[i];
                    let ghost r0 = r@;
                    if x != v { r.push(x); }
                    proof {
                        assert forall|k: int| 0 <= k < i + 1 && #[trigger] rb@[k] != v implies r@.contains(rb@[k]) by {
                            if k < i { let j = choose|j: int| 0 <= j < r0.len() && r0[j] == rb@[k]; assert(r@[j] == rb@[k]); } else { assert(r@[r@.len() - 1] == x); } }
                        assert forall|k: int| 0 <= k < r.len() implies rb@.contains(#[trigger] r@[k]) && r@[k] != v by { if k < r0.len() { assert(r0[k] == r@[k]); } else { assert(rb@[i as int] == x); } }
                    }
                    i += 1;
                }
                proof {
                    let T = self.mv@[t as int];
                    assert forall|x: Tm| #[trigger] vfree_in(x, T) implies exists|i: int| 0 <= i < r.len() && self.mv@[#[trigger] r@[i] as int] == x by {
                        assert(vfree_in(x, self.mv@[b as int]));
                        let j = choose|j: int| 0 <= j < rb.len() && self.mv@[#[trigger] rb@[j] as int] == x;
                        assert(rb@[j] != v); assert(r@.contains(rb@[j])); let k = choose|k: int| 0 <= k < r.len() && r@[k] == rb@[j]; assert(self.mv@[r@[k] as int] == x);
                    }
                    assert forall|k: int| 0 <= k < r.len() implies (#[trigger] r@[k]) < self.mv@.len() && self.mv@[r@[k] as int] is Var && vfree_in(self.mv@[r@[k] as int], T) by {
                        let j = choose|j: int| 0 <= j < rb.len() && rb@[j] == r@[k]; assert(rb@[j] < self.mv@.len()); self.inj(r@[k] as int, v as int);
                    }
                }
                r
            }
        }
    }
    /// the variable `z` of fusion.ml's inst, with the OLD type of v
    fn variant_inst(&mut self, th: &Vec<(u32, u32)>, v: u32, y2: u32, b: u32) -> (r: Option<u32>)
        requires old(self).wf(), tids_ok(th@, old(self).tv@.len() as int, old(self).nv@.len() as int), v < old(self).mv@.len(), y2 < old(self).mv@.len(), b < old(self).mv@.len(),
            old(self).mv@[v as int] is Var, old(self).mv@[y2 as int] == Tm::Var(old(self).mv@[v as int]->Var_0, type_subst(tsv(old(self).tv@, old(self).nv@, th@), old(self).mv@[v as int]->Var_1))
        ensures r is None ==> final(self).full(),
            final(self).wf(), final(self).ext(old(self)),
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] ==
                Tm::Var(variant(inst_free(tsv(old(self).tv@, old(self).nv@, th@), old(self).mv@[b as int]), old(self).mv@[v as int]->Var_0, old(self).mv@[y2 as int]->Var_1), old(self).mv@[v as int]->Var_1)
    {
        let ghost (o, T, n, ty2) = (*self, tsv(self.tv@, self.nv@, th@), self.mv@[v as int]->Var_0, self.mv@[y2 as int]->Var_1);
        let ghost B = self.mv@[b as int];
        let ghost av = inst_free(T, B);
        let fr = self.frees(b);
        let mut fl: Vec<u32> = Vec::new();
        let mut i = 0usize;
        while i < fr.len()
            invariant i <= fr.len(), fl.len() == i, o == *old(self), self.wf(), self.ext(&o), T == tsv(o.tv@, o.nv@, th@), tids_ok(th@, o.tv@.len() as int, o.nv@.len() as int),
                forall|k: int| 0 <= k < fr.len() ==> (#[trigger] fr@[k]) < o.mv@.len() && o.mv@[fr@[k] as int] is Var,
                forall|k: int| 0 <= k < i ==> (#[trigger] fl@[k]) < self.mv@.len() && self.mv@[fl@[k] as int] == Tm::Var(o.mv@[fr@[k] as int]->Var_0, type_subst(T, o.mv@[fr@[k] as int]->Var_1))
            decreases fr.len() - i
        {
            let ghost o1 = *self;
            proof { tsv_ext(&o1, &o, th@); assert(fr@[i as int] < o.mv@.len()); }
            let x = match self.retype(th, fr[i]) { Some(x) => x, None => { proof { self.ext_trans(&o1, &o); } return None } };
            proof { self.ext_trans(&o1, &o); }
            fl.push(x);
            i += 1;
        }
        let ghost L = |x: Tm| exists|k: int| 0 <= k < fl.len() && self.mv@[#[trigger] fl@[k] as int] == x;
        let ghost o2 = *self;
        proof {
            assert forall|m: Name| #[trigger] av(Tm::Var(m, ty2)) <==> exists|k: int| 0 <= k < fl.len() && o2.mv@[#[trigger] fl@[k] as int] == Tm::Var(m, ty2) by {
                let x = Tm::Var(m, ty2);
                if av(x) { let (m1, t1) = choose|m1: Name, t1: Ty| #[trigger] vfree_in(Tm::Var(m1, t1), B) && x == Tm::Var(m1, type_subst(T, t1));
                    let k = choose|k: int| 0 <= k < fr.len() && o.mv@[#[trigger] fr@[k] as int] == Tm::Var(m1, t1); assert(o2.mv@[fl@[k] as int] == x); }
                if exists|k: int| 0 <= k < fl.len() && o2.mv@[#[trigger] fl@[k] as int] == x { let k = choose|k: int| 0 <= k < fl.len() && o2.mv@[#[trigger] fl@[k] as int] == x;
                    assert(fr@[k] < o.mv@.len()); let y = o.mv@[fr@[k] as int]; assert(vfree_in(Tm::Var(y->Var_0, y->Var_1), B)); }
            }
        }
        let mut w = y2;
        let ghost mut k: nat = 0;
        loop
            invariant self.wf(), self.ext(&o2), self.ext(&o), o == *old(self), w < self.mv@.len(), self.mv@[w as int] == Tm::Var(primes(n, k), ty2),
                av == inst_free(T, B),
                forall|j: int| 0 <= j < fl.len() ==> (#[trigger] fl@[j]) < o2.mv@.len(),
                forall|m: Name| #[trigger] av(Tm::Var(m, ty2)) <==> exists|k: int| 0 <= k < fl.len() && o2.mv@[#[trigger] fl@[k] as int] == Tm::Var(m, ty2),
                forall|j: nat| j < k ==> av(Tm::Var(#[trigger] primes(n, j), ty2))
            ensures w < self.mv@.len(), self.mv@[w as int] == Tm::Var(primes(n, k), ty2), is_variant_count(av, n, ty2, k)
            decreases holtrace_spec::trace::refine::longest(B) + 1 - k
        {
            let hit = has_u32(&fl, w);
            proof {
                if hit { let j = choose|j: int| 0 <= j < fl.len() && fl@[j] == w; assert(o2.mv@[fl@[j] as int] == Tm::Var(primes(n, k), ty2)); }
                else if av(Tm::Var(primes(n, k), ty2)) { let j = choose|j: int| 0 <= j < fl.len() && o2.mv@[#[trigger] fl@[j] as int] == Tm::Var(primes(n, k), ty2); self.inj(fl@[j] as int, w as int); }
            }
            if !hit { break; }
            proof {
                let name = primes(n, k);
                assert(av(Tm::Var(name, ty2)));
                let (m, a) = choose|m: Name, a: Ty| #[trigger] vfree_in(Tm::Var(m, a), B)
                    && Tm::Var(name, ty2) == Tm::Var(m, type_subst(T, a));
                holtrace_spec::trace::refine::longest_is(B, m, a);
                primes_len(n, k);
            }
            let ghost o1 = *self;
            w = match self.primed(w) { Some(x) => x, None => { proof { self.ext_trans(&o1, &o); } return None } };
            proof { self.ext_trans(&o1, &o); self.ext_trans(&o1, &o2); primes_step(n, k); k = k + 1; }
        }
        proof { variant_is(av, n, ty2, k); }
        let vt = self.ty_of(v);
        match self.node(w) {
            TmNode::Var(m, _) => { let ghost o1 = *self; let r = self.mk_tm(TmNode::Var(m, vt), vt); proof { self.ext_trans(&o1, &o); } r }
            _ => None,
        }
    }

    pub fn inst_rec(&mut self, m: &mut Memo, sm: &mut Memo, fm: &mut Memo, c: u64, th: &Vec<(u32, u32)>, env: &mut Vec<(u32, u32)>, triv: bool, t: u32) -> (r: XRes)
        requires old(self).wf(), old(m).wf(), old(sm).wf(), old(fm).wf(), 1 <= c <= old(m).now(), tids_ok(th@, old(self).tv@.len() as int, old(self).nv@.len() as int),
            ids_ok(old(env)@, old(self).mv@.len() as int), triv ==> trivial(sv(old(self).mv@, old(env)@)), t < old(self).mv@.len(),
            old(m).ok(c, r_inst_s(sv(old(self).mv@, old(env)@), tsv(old(self).tv@, old(self).nv@, th@)), old(self).mv@)
        ensures r is Stop ==> final(self).full() || final(m).exhausted() || final(sm).exhausted() || final(fm).exhausted(),
            final(self).wf(), final(self).ext(old(self)), final(m).wf(), final(sm).wf(), final(fm).wf(), final(env)@ == old(env)@, final(m).frame(old(m), c),
            final(m).ok(c, r_inst_s(sv(old(self).mv@, old(env)@), tsv(old(self).tv@, old(self).nv@, th@)), final(self).mv@),
            r matches XRes::Ok(i) ==> i < final(self).mv@.len() && insts(sv(old(self).mv@, old(env)@), tsv(old(self).tv@, old(self).nv@, th@), old(self).mv@[t as int]) == IRes::Ok(final(self).mv@[i as int]),
            r matches XRes::Clash(i) ==> i < final(self).mv@.len() && insts(sv(old(self).mv@, old(env)@), tsv(old(self).tv@, old(self).nv@, th@), old(self).mv@[t as int]) == IRes::Clash(final(self).mv@[i as int]),
        decreases size(old(self).mv@[t as int])
    {
        let ghost (o, om, E, T) = (*self, *m, sv(self.mv@, env@), tsv(self.tv@, self.nv@, th@));
        let ghost (rel, X) = (r_inst_s(E, T), self.mv@[t as int]);
        proof { reveal(Arena::wf_tms); }
        if triv && !self.htv[t as usize] { proof { assert(no_tyvars(X)); inst_id(size(X), E, T, X); } return XRes::Ok(t); }
        match self.node(t) {
            TmNode::Var(n, y) => {
                let t2 = match self.retype(th, t) { Some(x) => x, None => { proof { m.ok_ext(c, rel, o.mv@, self.mv@); } return XRes::Stop } };
                proof { m.ok_ext(c, rel, o.mv@, self.mv@); sv_ext(o.mv@, self.mv@, env@); }
                let ghost X2 = self.mv@[t2 as int];
                let mut k = env.len();
                proof { assert(E.take(k as int) =~= E); }
                while k > 0
                    invariant k <= env.len(), self.wf(), self.ext(&o), o == *old(self), E == sv(self.mv@, env@), E == sv(o.mv@, env@), T == tsv(o.tv@, o.nv@, th@), om == *old(m), t < o.mv@.len(), X == o.mv@[t as int], m.frame(&om, c), env@ == old(env)@, ids_ok(env@, self.mv@.len() as int), t < self.mv@.len(), t2 < self.mv@.len(), X2 == self.mv@[t2 as int], X == self.mv@[t as int],
                        X == Tm::Var(X->Var_0, X->Var_1), X2 == Tm::Var(X->Var_0, type_subst(T, X->Var_1)), *m == om, m.wf(), sm.wf(), fm.wf(), m.ok(c, rel, self.mv@), rel == r_inst_s(E, T), insts(E, T, X) == (if env_lookup(E, X, X2) == X { IRes::Ok(X2) } else { IRes::Clash(X2) }),
                        env_lookup(E, X, X2) == env_lookup(E.take(k as int), X, X2)
                    decreases k
                {
                    let (p, q) = env[k - 1];
                    proof { assert(E.take(k as int).last() == (self.mv@[p as int], self.mv@[q as int])); assert(E.take(k as int).drop_last() =~= E.take(k - 1)); self.inj(q as int, t2 as int); self.inj(p as int, t as int); }
                    if q == t2 { return if p == t { XRes::Ok(t2) } else { XRes::Clash(t2) }; }
                    k -= 1;
                }
                XRes::Ok(t2)
            }
            TmNode::Const(n, y) => {
                let y2 = match self.type_subst(th, y) { Some(x) => x, None => return XRes::Stop };
                let ghost o1 = *self;
                let r = self.mk_tm(TmNode::Const(n, y2), y2);
                proof { self.ext_trans(&o1, &o); m.ok_ext(c, rel, o.mv@, self.mv@); }
                match r { Some(x) => XRes::Ok(x), None => XRes::Stop }
            }
            TmNode::Comb(a, b) => {
                if let Some(r) = m.get(c, t) { return XRes::Ok(r); }
                let ghost fu = (size(X) - 1) as nat;
                proof { inst_fuel(fu, E, T, o.mv@[a as int]); inst_fuel(fu, E, T, o.mv@[b as int]); }
                let a2 = match self.inst_rec(m, sm, fm, c, th, env, triv, a) { XRes::Ok(x) => x, e => return e };
                let ghost (o1, m1) = (*self, *m);
                proof { sv_ext(o.mv@, o1.mv@, env@); tsv_ext(&o1, &o, th@); }
                let b2 = match self.inst_rec(m, sm, fm, c, th, env, triv, b) { XRes::Ok(x) => x, e => { proof { self.ext_trans(&o1, &o); m.frame_trans(&m1, &om, c, c); } return e } };
                let ghost (o2, m2) = (*self, *m);
                proof { o2.ext_trans(&o1, &o); m2.frame_trans(&m1, &om, c, c); }
                let r = match self.mk_comb(a2, b2) { Some(x) => x, None => { proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); } return XRes::Stop } };
                proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); }
                m.put(c, t, r);
                proof { m.frame_trans(&m2, &om, c, c); }
                XRes::Ok(r)
            }
            TmNode::Abs(v, b) => {
                if let Some(r) = m.get(c, t) { return XRes::Ok(r); }
                let ghost fu = (size(X) - 1) as nat;
                let ghost (n, ty, B) = (X->Abs_0, X->Abs_1, o.mv@[b as int]);
                let ghost ty2 = type_subst(T, ty);
                let y2 = match self.retype(th, v) { Some(x) => x, None => { proof { m.ok_ext(c, rel, o.mv@, self.mv@); } return XRes::Stop } };
                let ghost o1 = *self;
                proof { sv_ext(o.mv@, o1.mv@, env@); tsv_ext(&o1, &o, th@); m.ok_ext(c, rel, o.mv@, o1.mv@); }
                let c1 = match m.fresh() { Some(x) => x, None => { proof { m.ok_frame(&om, c, 0, rel, o1.mv@, o1.mv@); } return XRes::Stop } };
                let ghost m1 = *m;
                proof { m1.ok_frame(&om, c, 0, rel, o1.mv@, o1.mv@); }
                let ghost env0 = env@;
                env.push((v, y2));
                let ghost E1 = E.push((o.mv@[v as int], o1.mv@[y2 as int]));
                proof { assert(sv(o1.mv@, env@) =~= E1); inst_fuel(fu, E1, T, B);
                    if triv && v == y2 { assert forall|i: int| 0 <= i < E1.len() implies (#[trigger] E1[i]).0 == E1[i].1 by { if i < E.len() { assert(E[i].0 == E[i].1); } } } }
                let r1 = self.inst_rec(m, sm, fm, c1, th, env, triv && v == y2, b);
                env.pop();
                let ghost (o2, m2) = (*self, *m);
                proof { assert(env@ =~= env0); o2.ext_trans(&o1, &o); m2.frame_trans(&m1, &om, c, c1); m2.ok_frame(&m1, c, c1, rel, o1.mv@, o2.mv@); sv_ext(o.mv@, o2.mv@, env@); tsv_ext(&o2, &o, th@); }
                match r1 {
                    XRes::Stop => XRes::Stop,
                    XRes::Ok(b2) => {
                        let r = match self.mk_abs(y2, b2) { Some(x) => x, None => { proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); } return XRes::Stop } };
                        proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); }
                        m.put(c, t, r);
                        proof { m.frame_trans(&m2, &om, c, c); }
                        XRes::Ok(r)
                    }
                    XRes::Clash(w) => {
                        proof { self.inj(w as int, y2 as int); }
                        if w != y2 { return XRes::Clash(w); }
                        // rename the binder, once
                        let z = match self.variant_inst(th, v, y2, b) { Some(x) => x, None => { proof { self.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, self.mv@); } return XRes::Stop } };
                        let ghost o3 = *self;
                        proof { o3.ext_trans(&o2, &o); m2.ok_ext(c, rel, o2.mv@, o3.mv@); }
                        let mut one: Vec<(u32, u32)> = Vec::new();
                        one.push((z, v));
                        let ghost zn = variant(inst_free(T, B), n, ty2);
                        let ghost th0 = seq![(Tm::Var(zn, ty), Tm::Var(n, ty))];
                        proof { assert(sv(o3.mv@, one@) =~= th0); vsubst_size(th0, B); }
                        let bl = Self::filter_of(&one);
                        let cs = match sm.fresh() { Some(x) => x, None => return XRes::Stop };
                        let b1 = match self.vsubst_rec(sm, fm, cs, &one, bl, b) { Some(x) => x, None => { proof { self.ext_trans(&o3, &o); m2.ok_ext(c, rel, o3.mv@, self.mv@); } return XRes::Stop } };
                        let ghost o4 = *self;
                        proof { o4.ext_trans(&o3, &o); m2.ok_ext(c, rel, o3.mv@, o4.mv@); tsv_ext(&o4, &o, th@); }
                        let z2 = match self.retype(th, z) { Some(x) => x, None => { proof { self.ext_trans(&o4, &o); m2.ok_ext(c, rel, o4.mv@, self.mv@); } return XRes::Stop } };
                        let ghost o5 = *self;
                        proof { o5.ext_trans(&o4, &o); m2.ok_ext(c, rel, o4.mv@, o5.mv@); sv_ext(o.mv@, o5.mv@, env@); tsv_ext(&o5, &o, th@); }
                        let c2 = match m.fresh() { Some(x) => x, None => { proof { m.frame_trans(&m2, &om, c, 0); m.ok_frame(&m2, c, 0, rel, o5.mv@, o5.mv@); } return XRes::Stop } };
                        let ghost m3 = *m;
                        proof { m3.frame_trans(&m2, &om, c, 0); m3.ok_frame(&m2, c, 0, rel, o5.mv@, o5.mv@); }
                        env.push((z, z2));
                        let ghost E2 = E.push((Tm::Var(zn, ty), Tm::Var(zn, ty2)));
                        proof { assert(sv(o5.mv@, env@) =~= E2); inst_fuel(fu, E2, T, vsubst(th0, B)); }
                        let r2 = self.inst_rec(m, sm, fm, c2, th, env, false, b1);
                        env.pop();
                        let ghost (o6, m4) = (*self, *m);
                        proof { assert(env@ =~= env0); o6.ext_trans(&o5, &o); m4.frame_trans(&m3, &om, c, c2); m4.ok_frame(&m3, c, c2, rel, o5.mv@, o6.mv@); }
                        match r2 {
                            XRes::Stop => XRes::Stop,
                            XRes::Clash(w2) => { proof { self.inj(w2 as int, z2 as int); } if w2 == z2 {
                                proof {
                                    assert(insts(E,T,X) is Stuck);
                                    holtrace_spec::trace::substitutions::inst_never_stuck(E,T,X);
                                }
                                XRes::Stop
                            } else { XRes::Clash(w2) } }
                            XRes::Ok(b2) => {
                                let r = match self.mk_abs(z2, b2) { Some(x) => x, None => { proof { self.ext_trans(&o6, &o); m4.ok_ext(c, rel, o6.mv@, self.mv@); } return XRes::Stop } };
                                proof { self.ext_trans(&o6, &o); m4.ok_ext(c, rel, o6.mv@, self.mv@); }
                                m.put(c, t, r);
                                proof { m.frame_trans(&m4, &om, c, c); }
                                XRes::Ok(r)
                            }
                        }
                    }
                }
            }
        }
    }
}
pub fn has_u32(a: &Vec<u32>, x: u32) -> (r: bool) ensures r == a@.contains(x) {
    let mut i = 0usize;
    while i < a.len() invariant i <= a.len(), forall|k: int| 0 <= k < i ==> a@[k] != x decreases a.len() - i { if a[i] == x { return true; } i += 1; }
    false
}
pub fn clone_u32s(a: &Vec<u32>) -> (r: Vec<u32>) ensures r@ == a@ {
    let mut r: Vec<u32> = Vec::with_capacity(a.len());
    let mut i = 0usize;
    while i < a.len() invariant i <= a.len(), r@ == a@.take(i as int) decreases a.len() - i { r.push(a[i]); proof { assert(a@.take(i + 1) =~= a@.take(i as int).push(a@[i as int])); } i += 1; }
    proof { assert(a@.take(i as int) =~= a@); }
    r
}
}
