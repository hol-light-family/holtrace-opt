//! What definitions need: closed terms, type variables, instances of types.
use crate::kernel::arena::*;
use crate::kernel::inst::*;
use crate::kernel::memo::*;
use crate::kernel::ops::*;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::state::*;
use vstd::prelude::*;
verus! {

pub open spec fn r_notyvar(a: Name) -> Rel { |x: Tm, y: Tm| !tm_has_tyvar(a, x) }

proof fn name_order(a:Name,b:Name,c:Name)
    ensures cmp_name(a,b)==-cmp_name(b,a),
        cmp_name(a,b)<0 && cmp_name(b,c)<0 ==> cmp_name(a,c)<0
    decreases a.len()
{
    if a.len()>0 && b.len()>0 && a[0]==b[0] {
        if c.len()>0 && c[0]==b[0] { name_order(a.skip(1),b.skip(1),c.skip(1)); }
        else { name_order(a.skip(1),b.skip(1),seq![]); }
    }
}

proof fn insert_name(names:Seq<Name>, x:Name, i:int)
    requires sorted_names(names), 0<=i<=names.len(),
        forall|j:int| 0<=j<names.len() ==> #[trigger] names[j]!=x,
        forall|j:int| 0<=j<i ==> cmp_name(#[trigger] names[j],x)<0,
        i<names.len() ==> cmp_name(names[i],x)>=0
    ensures sorted_names(names.insert(i,x))
{
    let out=names.insert(i,x);
    if i<names.len() {
        name_order(names[i],x,names[i]);
        holtrace_spec::trace::syntax_facts::cmp_name_eq(names[i],x);
    }
    assert forall|j:int,k:int| 0<=j<k<out.len() implies cmp_name(#[trigger] out[j],#[trigger] out[k])<0 by {
        if j<i && k<i { assert(out[j]==names[j] && out[k]==names[k]); }
        else if j<i && k==i { assert(out[j]==names[j]); }
        else if j<i { assert(out[j]==names[j] && out[k]==names[k-1]); }
        else if j==i { if k-1>i { name_order(x,names[i],names[k-1]); } }
        else { assert(out[j]==names[j-1] && out[k]==names[k-1]); }
    }
}

/// In a strictly sorted list the head is smaller than every other member.
proof fn first_name(a:Seq<Name>,n:Name)
    requires sorted_names(a), a.contains(n), a[0]!=n
    ensures a.len()>0, cmp_name(a[0],n)<0
{
    let i=choose|i:int| 0<=i<a.len() && a[i]==n;
    assert(i>0);
}

proof fn names_tail(a:Seq<Name>)
    requires sorted_names(a), a.len()>0
    ensures sorted_names(a.skip(1)), forall|n:Name| #[trigger] a.skip(1).contains(n) == (a.contains(n) && n!=a[0])
{
    let b=a.skip(1);
    assert forall|i:int,j:int| 0<=i<j<b.len() implies cmp_name(#[trigger] b[i],#[trigger] b[j])<0 by {
        assert(b[i]==a[i+1] && b[j]==a[j+1]);
    }
    assert forall|n:Name| #[trigger] b.contains(n) == (a.contains(n) && n!=a[0]) by {
        if b.contains(n) {
            let i=choose|i:int| 0<=i<b.len() && b[i]==n;
            assert(a[i+1]==n); assert(cmp_name(a[0],a[i+1])<0);
            if n==a[0] { holtrace_spec::trace::syntax_facts::cmp_name_refl(n); }
        } else if a.contains(n) && n!=a[0] {
            let i=choose|i:int| 0<=i<a.len() && a[i]==n;
            assert(i>0 && b[i-1]==n);
        }
    }
}

/// Sorted parameter lists with the same members are equal position by position.
pub proof fn same_sorted(a:Seq<Name>,b:Seq<Name>)
    requires sorted_names(a), sorted_names(b), forall|n:Name| a.contains(n) <==> b.contains(n)
    ensures a==b
    decreases a.len()
{
    if a.len()==0 {
        if b.len()>0 { assert(b.contains(b[0])); }
        assert(a =~= b);
    } else {
        assert(a.contains(a[0])); assert(b.contains(a[0]));
        assert(b.len()>0); assert(b.contains(b[0])); assert(a.contains(b[0]));
        if a[0]!=b[0] {
            first_name(a,b[0]); first_name(b,a[0]); name_order(a[0],b[0],a[0]);
        }
        names_tail(a); names_tail(b);
        assert forall|n:Name| a.skip(1).contains(n) == b.skip(1).contains(n) by {
            assert(a.contains(n)==b.contains(n));
        }
        same_sorted(a.skip(1),b.skip(1));
        assert(a =~= seq![a[0]]+a.skip(1)); assert(b =~= seq![b[0]]+b.skip(1));
    }
}

impl Arena {
    proof fn free_has_id(&self, x: Tm, t: int)
        requires self.wf(), 0 <= t < self.mv@.len(), vfree_in(x, self.mv@[t])
        ensures exists|v: int| 0 <= v <= t && #[trigger] self.mv@[v] == x && x is Var
        decreases t
    {
        reveal(Arena::wf_tms);
        assert(tm_ok(self.nv@, self.tv@, self.mv@, self.tms@[t], t) && self.mv@[t] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[t]));
        match self.tms@[t] {
            TmNode::Comb(a, b) => { if vfree_in(x, self.mv@[a as int]) { self.free_has_id(x, a as int); } else { self.free_has_id(x, b as int); } }
            TmNode::Abs(a, b) => { self.free_has_id(x, b as int); }
            TmNode::Var(..) => { assert(self.mv@[t] == x); }
            _ => {}
        }
    }
    pub fn is_closed(&self, fm: &mut Memo, t: u32) -> (r: bool)
        requires self.wf(), t < self.mv@.len(), old(fm).wf()
        ensures final(fm).wf(), r ==> closed(self.mv@[t as int]), !r ==> self.full() || final(fm).exhausted() || !closed(self.mv@[t as int])
    {
        let ghost T = self.mv@[t as int];
        proof { reveal(Arena::wf_tms); }
        let f = self.vb[t as usize];
        if t == u32::MAX { return false; }
        if f != 0 {
            let mut v = 0u32;
            while v <= t
                invariant self.wf(), t < self.mv@.len(), T == self.mv@[t as int], fm.wf(), v <= t + 1, t < u32::MAX, forall|k: int| 0 <= k < v && #[trigger] self.mv@[k] is Var ==> !vfree_in(self.mv@[k], T)
                decreases t + 1 - v
            {
                match self.node(v) { TmNode::Var(..) => match self.is_free(fm, v, t) { Some(false) => {} _ => return false }, _ => {} }
                v += 1;
            }
        }
        proof {
            assert forall|x: Tm| !#[trigger] vfree_in(x, T) by {
                if vfree_in(x, T) { self.free_has_id(x, t as int); let v = choose|v: int| 0 <= v <= t && #[trigger] self.mv@[v] == x;
                    if f == 0 { reveal(Arena::wf_vb); let b = bit(v as u32); assert(0u64 & b == 0) by (bit_vector); assert(self.vb@[t as int] & bit(v as u32) == 0); } }
            }
        }
        true
    }

    pub fn ty_has(&self, n: u32, y: u32) -> (r: bool)
        requires self.wf(), n < self.nv@.len(), y < self.tv@.len()
        ensures r == ty_has_var(self.nv@[n as int], self.tv@[y as int])
        decreases y
    {
        proof { reveal(Arena::wf_tys); assert(ty_ok(self.nv@, self.tv@, self.tys@[y as int], y as int)); }
        if !self.tyv[y as usize] { return false; }
        match &self.tys[y as usize] {
            TyNode::Var(m) => { proof { self.inj_name(n as int, *m as int); } n == *m }
            TyNode::App(_, a) => {
                let ghost s = self.tv@[y as int]->App_1;
                let mut i = 0usize;
                while i < a.len()
                    invariant i <= a.len(), self.wf(), n < self.nv@.len(), y < self.tv@.len(), forall|k: int| 0 <= k < a.len() ==> (#[trigger] a@[k]) < y, s == a@.map_values(|k: u32| self.tv@[k as int]),
                        forall|k: int| 0 <= k < i ==> !ty_has_var(self.nv@[n as int], #[trigger] s[k])
                    ensures i <= a.len(), forall|k: int| 0 <= k < i ==> !ty_has_var(self.nv@[n as int], #[trigger] s[k]), i < a.len() ==> ty_has_var(self.nv@[n as int], s[i as int])
                    decreases a.len() - i
                {
                    proof { assert(a@[i as int] < y); assert(s[i as int] == self.tv@[a@[i as int] as int]); }
                    if self.ty_has(n, a[i]) { break; }
                    i += 1;
                }
                i < a.len()
            }
        }
    }
    fn tm_has_rec(&self, m: &mut Memo, c: u64, n: u32, t: u32) -> (r: bool)
        requires self.wf(), n < self.nv@.len(), t < self.mv@.len(), old(m).wf(), 1 <= c <= old(m).now(), old(m).ok(c, r_notyvar(self.nv@[n as int]), self.mv@)
        ensures final(m).wf(), final(m).now() == old(m).now(), final(m).ok(c, r_notyvar(self.nv@[n as int]), self.mv@), r == tm_has_tyvar(self.nv@[n as int], self.mv@[t as int])
        decreases t
    {
        proof { reveal(Arena::wf_tms); }
        if !self.htv[t as usize] { return false; }
        match self.node(t) {
            TmNode::Var(_, y) => self.ty_has(n, y),
            TmNode::Const(_, y) => self.ty_has(n, y),
            TmNode::Comb(a, b) => {
                if m.get(c, t).is_some() { return false; }
                let r = self.tm_has_rec(m, c, n, a) || self.tm_has_rec(m, c, n, b);
                if !r { m.put(c, t, t); }
                r
            }
            TmNode::Abs(v, b) => {
                if m.get(c, t).is_some() { return false; }
                let r = self.tm_has_rec(m, c, n, v) || self.tm_has_rec(m, c, n, b);
                if !r { m.put(c, t, t); }
                r
            }
        }
    }
    proof fn ty_tyvar_id(&self, a: Name, y: int)
        requires self.wf(), 0 <= y < self.tv@.len(), ty_has_var(a, self.tv@[y])
        ensures exists|k: int| 0 <= k < self.tv@.len() && #[trigger] self.tv@[k] == Ty::Var(a)
        decreases y
    {
        reveal(Arena::wf_tys);
        assert(ty_ok(self.nv@, self.tv@, self.tys@[y], y) && self.tv@[y] == ty_val(self.nv@, self.tv@, self.tys@[y]));
        match self.tys@[y] {
            TyNode::Var(_) => { assert(self.tv@[y] == Ty::Var(a)); }
            TyNode::App(_, s) => { let S = self.tv@[y]->App_1; let i = choose|i: int| 0 <= i < S.len() && ty_has_var(a, #[trigger] S[i]); assert(s@[i] < y); self.ty_tyvar_id(a, s@[i] as int); }
        }
    }
    proof fn tm_tyvar_id(&self, a: Name, t: int)
        requires self.wf(), 0 <= t < self.mv@.len(), tm_has_tyvar(a, self.mv@[t])
        ensures exists|k: int| 0 <= k < self.tv@.len() && #[trigger] self.tv@[k] == Ty::Var(a)
        decreases t
    {
        reveal(Arena::wf_tms);
        assert(tm_ok(self.nv@, self.tv@, self.mv@, self.tms@[t], t) && self.mv@[t] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[t]));
        match self.tms@[t] {
            TmNode::Comb(x, b) => { if tm_has_tyvar(a, self.mv@[x as int]) { self.tm_tyvar_id(a, x as int); } else { self.tm_tyvar_id(a, b as int); } }
            TmNode::Abs(x, b) => { if tm_has_tyvar(a, self.mv@[b as int]) { self.tm_tyvar_id(a, b as int); } else { self.tm_tyvar_id(a, x as int); } }
            TmNode::Var(_, y) => { self.ty_tyvar_id(a, y as int); }
            TmNode::Const(_, y) => { self.ty_tyvar_id(a, y as int); }
        }
    }
    /// The type variables of t, sorted (names; and the types, in step).
    pub fn tyvars(&self, m: &mut Memo, t: u32) -> (r: Option<(Vec<u32>, Vec<u32>)>)
        requires self.wf(), t < self.mv@.len(), old(m).wf()
        ensures final(m).wf(), r is None ==> self.full() || final(m).exhausted(), r matches Some(p) ==> p.0.len()<=self.tv@.len() && hok2(p.0@, self.nv@.len() as int) && hok2(p.1@, self.tv@.len() as int) && p.0.len() == p.1.len()
            && sorted_tyvars(self.mv@[t as int], nmv(self.nv@, p.0@)) && (forall|k: int| 0 <= k < p.0.len() ==> self.tv@[#[trigger] p.1@[k] as int] == Ty::Var(self.nv@[p.0@[k] as int]))
    {
        let ghost T = self.mv@[t as int];
        let mut r: Vec<u32> = Vec::new();
        let mut s: Vec<u32> = Vec::new();
        let mut y = 0usize;
        proof { reveal(Arena::wf_tys); }
        while y < self.tys.len()
            invariant y <= self.tys.len(), self.tys.len() == self.tv@.len(), self.wf(), t < self.mv@.len(), T == self.mv@[t as int], m.wf(), r.len() == s.len(), r.len()<=y, sorted_names(nmv(self.nv@,r@)),
                forall|k:int| 0<=k<s.len() ==> (#[trigger] s@[k])<y,
                hok2(r@, self.nv@.len() as int), hok2(s@, self.tv@.len() as int),
                forall|k: int| 0 <= k < r.len() ==> self.tv@[#[trigger] s@[k] as int] == Ty::Var(self.nv@[r@[k] as int]) && tm_has_tyvar(self.nv@[r@[k] as int], T),
                forall|k: int| 0 <= k < y && #[trigger] self.tv@[k] is Var && tm_has_tyvar(self.tv@[k]->Var_0, T) ==> exists|i: int| 0 <= i < r.len() && #[trigger] s@[i] == k
            decreases self.tys.len() - y
        {
            let ghost (r0, s0) = (r@, s@);
            proof { reveal(Arena::wf_tys); assert(ty_ok(self.nv@, self.tv@, self.tys@[y as int], y as int) && self.tv@[y as int] == ty_val(self.nv@, self.tv@, self.tys@[y as int])); }
            if y >= 0xffff_ffff { return None; }
            if let TyNode::Var(n) = &self.tys[y] {
                let n = *n;
                let c = match m.fresh() { Some(c) => c, None => return None };
                if self.tm_has_rec(m, c, n, t) {
                    let mut i = 0usize;
                    while i < r.len() && self.ord_name(r[i], n) < 0
                        invariant i <= r.len(), self.wf(), n < self.nv@.len(), hok2(r@, self.nv@.len() as int),
                            forall|k:int| 0<=k<i ==> cmp_name(self.nv@[(#[trigger] r@[k]) as int],self.nv@[n as int])<0
                        decreases r.len() - i
                    { i += 1; }
                    proof {
                        let names=nmv(self.nv@,r@); let x=self.nv@[n as int];
                        assert forall|j:int| 0<=j<names.len() implies #[trigger] names[j] != x by {
                            assert(s@[j] < y);
                            assert(self.tv@[s@[j] as int]==Ty::Var(self.nv@[r@[j] as int]));
                            self.inj_ty(s@[j] as int,y as int);
                        }
                        insert_name(names,x,i as int);
                    }
                    r.insert(i, n);
                    proof { assert(nmv(self.nv@,r@) =~= nmv(self.nv@,r0).insert(i as int,self.nv@[n as int])); }
                    s.insert(i, y as u32);
                    proof {
                        assert forall|k: int| 0 <= k <= y && #[trigger] self.tv@[k] is Var && tm_has_tyvar(self.tv@[k]->Var_0, T) implies exists|i: int| 0 <= i < r.len() && #[trigger] s@[i] == k by {
                            if k < y { let j = choose|j: int| 0 <= j < r0.len() && #[trigger] s0[j] == k; assert(s@[if j < i { j } else { j + 1 }] == k); } else { assert(s@[i as int] == y as u32); } }
                        assert forall|k: int| 0 <= k < r.len() implies self.tv@[#[trigger] s@[k] as int] == Ty::Var(self.nv@[r@[k] as int]) && tm_has_tyvar(self.nv@[r@[k] as int], T) by {
                            if k < i { assert(s@[k] == s0[k]); } else if k > i { assert(s@[k] == s0[k - 1]); } }
                        assert forall|k: int| 0 <= k < r.len() implies (#[trigger] r@[k]) < self.nv@.len() by { if k < i { assert(r@[k] == r0[k]); } else if k > i { assert(r@[k] == r0[k - 1]); } }
                        assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s@[k]) < self.tv@.len() by { if k < i { assert(s@[k] == s0[k]); } else if k > i { assert(s@[k] == s0[k - 1]); } }
                    }
                }
            }
            y += 1;
        }
        let ghost N = nmv(self.nv@, r@);
        proof {
            assert forall|a: Name| N.contains(a) <==> #[trigger] tm_has_tyvar(a, T) by {
                if tm_has_tyvar(a, T) { self.tm_tyvar_id(a, t as int); let k = choose|k: int| 0 <= k < self.tv@.len() && #[trigger] self.tv@[k] == Ty::Var(a);
                    let i = choose|i: int| 0 <= i < r.len() && #[trigger] s@[i] == k; assert(N[i] == a); }
                if N.contains(a) { let i = choose|i: int| 0 <= i < N.len() && N[i] == a; assert(self.tv@[s@[i] as int] == Ty::Var(self.nv@[r@[i] as int])); }
            }
        }
        Some((r, s))
    }
    /// Collect the images of generic type variables. If the target is an
    /// instance, all occurrences of each variable have the same image.
    fn guess(&self, g: u32, t: u32, th: &mut Vec<(u32, u32)>, instance: Ghost<TySubst>)
        requires self.wf(), g < self.tv@.len(), t < self.tv@.len(), tids_ok(old(th)@, self.tv@.len() as int, self.nv@.len() as int)
        ensures tids_ok(final(th)@, self.tv@.len() as int, self.nv@.len() as int),
            old(th)@.is_prefix_of(final(th)@),
            type_subst(instance@,self.tv@[g as int]) == self.tv@[t as int] ==> (
                matches_from(tsv(self.tv@,self.nv@,final(th)@),old(th)@.len(),instance@)
                && forall|n:Name| #[trigger] ty_has_var(n,self.tv@[g as int])
                    ==> includes(tsv(self.tv@,self.nv@,final(th)@),n))
        decreases g
    {
        proof { reveal(Arena::wf_tys); assert(ty_ok(self.nv@, self.tv@, self.tys@[g as int], g as int)); assert(ty_ok(self.nv@, self.tv@, self.tys@[t as int], t as int)); }
        match (&self.tys[g as usize], &self.tys[t as usize]) {
            (TyNode::Var(n), _) => {
                th.push((t, *n));
                proof { assert(tsv(self.tv@,self.nv@,th@).last() == (self.tv@[t as int],self.nv@[*n as int])); }
            }
            (TyNode::App(_, a), TyNode::App(_, b)) => {
                let ghost generic = self.tv@[g as int];
                let ghost target = self.tv@[t as int];
                let mut i = 0usize;
                while i < a.len() && i < b.len()
                    invariant
                        i <= a.len(), i <= b.len(), self.wf(), g < self.tv@.len(), t < self.tv@.len(),
                        generic == self.tv@[g as int], target == self.tv@[t as int],
                        generic matches Ty::App(_,args) && args == a@.map_values(|x:u32| self.tv@[x as int]),
                        target matches Ty::App(_,args) && args == b@.map_values(|x:u32| self.tv@[x as int]),
                        forall|k: int| 0 <= k < a.len() ==> (#[trigger] a@[k]) < g,
                        forall|k: int| 0 <= k < b.len() ==> (#[trigger] b@[k]) < t,
                        tids_ok(th@,self.tv@.len() as int,self.nv@.len() as int), old(th)@.is_prefix_of(th@),
                        type_subst(instance@,generic)==target ==> matches_from(tsv(self.tv@,self.nv@,th@),old(th)@.len(),instance@),
                        forall|k:int,n:Name| 0<=k<i && type_subst(instance@,generic)==target
                            && #[trigger] ty_has_var(n,generic->App_1[k]) ==> includes(tsv(self.tv@,self.nv@,th@),n)
                    decreases a.len() - i
                {
                    let ghost prev=th@;
                    proof {
                        assert(a@[i as int] < g); assert(b@[i as int] < t);
                        assert(generic->App_1[i as int]==self.tv@[a@[i as int] as int]);
                        assert(target->App_1[i as int]==self.tv@[b@[i as int] as int]);
                        if type_subst(instance@,generic)==target {
                            assert(type_subst(instance@,generic->App_1[i as int]) == target->App_1[i as int]);
                        }
                    }
                    self.guess(a[i], b[i], th, instance);
                    proof {
                        let before=tsv(self.tv@,self.nv@,prev);
                        let now=tsv(self.tv@,self.nv@,th@);
                        assert(old(th)@.is_prefix_of(th@)) by {
                            assert forall|k:int| 0<=k<old(th)@.len() implies #[trigger] old(th)@[k]==th@[k] by {
                                assert(prev[k]==th@[k]);
                            }
                        }
                        if type_subst(instance@,generic)==target {
                            assert forall|k:int| old(th)@.len()<=k<now.len() implies
                                (#[trigger] now[k]).0==ty_lookup(instance@,now[k].1) by {
                                if k<prev.len() { assert(before[k]==now[k]); }
                            }
                            assert forall|k:int,n:Name| 0<=k<=i && #[trigger] ty_has_var(n,generic->App_1[k])
                                implies includes(now,n) by {
                                if k<i {
                                    let j=choose|j:int| 0<=j<before.len() && (#[trigger] before[j]).1==n;
                                    assert(now[j]==before[j]);
                                }
                            }
                        }
                    }
                    i += 1;
                }
                proof {
                    if type_subst(instance@,generic)==target {
                        assert(i==a.len());
                        assert forall|n:Name| #[trigger] ty_has_var(n,generic) implies includes(tsv(self.tv@,self.nv@,th@),n) by {
                            let j=choose|j:int| 0<=j<generic->App_1.len() && ty_has_var(n,#[trigger] generic->App_1[j]);
                            assert(j<i);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    pub fn is_inst(&mut self, g: u32, t: u32) -> (r: bool)
        requires old(self).wf(), g < old(self).tv@.len(), t < old(self).tv@.len()
        ensures final(self).wf(), final(self).ext(old(self)), final(self).mv == old(self).mv,
            r ==> is_instance(old(self).tv@[g as int], old(self).tv@[t as int]),
            !r ==> final(self).full() || !is_instance(old(self).tv@[g as int],old(self).tv@[t as int])
    {
        let ghost generic=self.tv@[g as int]; let ghost target=self.tv@[t as int];
        let ghost instance=choose|s:TySubst| target==#[trigger] type_subst(s,generic);
        let mut th = Vec::new();
        self.guess(g,t,&mut th,Ghost(instance));
        let ghost T = tsv(self.tv@, self.nv@, th@);
        proof {
            if is_instance(generic,target) { match_result(T,instance,generic); }
        }
        match self.type_subst(&th, g) {
            Some(r) => {
                proof {
                    self.inj_ty(r as int,t as int);
                    assert(self.tv@[t as int] == old(self).tv@[t as int]);
                    if r == t { assert(old(self).tv@[t as int] == type_subst(T, old(self).tv@[g as int])); }
                }
                r == t
            }
            None => false
        }
    }
}

spec fn matches_from(pairs:TySubst, start:nat, instance:TySubst) -> bool {
    forall|i:int| start<=i<pairs.len() ==> (#[trigger] pairs[i]).0==ty_lookup(instance,pairs[i].1)
}

spec fn includes(pairs:TySubst,n:Name) -> bool {
    exists|i:int| 0<=i<pairs.len() && (#[trigger] pairs[i]).1==n
}

proof fn matched_lookup(pairs:TySubst,instance:TySubst,n:Name)
    requires matches_from(pairs,0,instance), includes(pairs,n)
    ensures ty_lookup(pairs,n)==ty_lookup(instance,n)
    decreases pairs.len()
{
    if pairs[0].1!=n {
        let i=choose|i:int| 0<=i<pairs.len() && (#[trigger] pairs[i]).1==n;
        assert(pairs.skip(1)[i-1]==pairs[i]);
        assert forall|j:int| 0<=j<pairs.skip(1).len() implies (#[trigger] pairs.skip(1)[j]).0==ty_lookup(instance,pairs.skip(1)[j].1)
            by { assert(pairs.skip(1)[j]==pairs[j+1]); }
        matched_lookup(pairs.skip(1),instance,n);
    }
}

proof fn match_result(pairs:TySubst,instance:TySubst,g:Ty)
    requires matches_from(pairs,0,instance), forall|n:Name| #[trigger] ty_has_var(n,g) ==> includes(pairs,n)
    ensures type_subst(pairs,g)==type_subst(instance,g)
    decreases g
{
    match g {
        Ty::Var(n) => { assert(ty_has_var(n,g)); matched_lookup(pairs,instance,n); }
        Ty::App(_,args) => {
            let a=type_subst(pairs,g)->App_1; let b=type_subst(instance,g)->App_1;
            assert forall|i:int| 0<=i<args.len() implies #[trigger] a[i]==b[i] by {
                assert forall|n:Name| #[trigger] ty_has_var(n,args[i]) implies includes(pairs,n) by { assert(ty_has_var(n,g)); }
                match_result(pairs,instance,args[i]);
            }
            assert(a =~= b);
        }
    }
}
pub open spec fn hok2(h: Seq<u32>, n: int) -> bool { forall|i: int| 0 <= i < h.len() ==> (#[trigger] h[i]) < n }
pub open spec fn nmv(nv: Seq<Name>, h: Seq<u32>) -> Seq<Name> { h.map_values(|i: u32| nv[i as int]) }
}
