//! What definitions need: closed terms, type variables, instances of types.
mod closed_walk;
mod tyvars;
use crate::kernel::arena::*;
use crate::kernel::inst::*;
use crate::kernel::memo::*;
use crate::kernel::ops::*;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::state::*;
use vstd::prelude::*;
verus! {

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
