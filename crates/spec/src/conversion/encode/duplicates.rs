//! Repeated variables in a substitution. The first pair counts in both formats, and
//! HOLTrace-c drops the others before it substitutes.
use crate::compact::derived;
use crate::trace::syntax::*;
use crate::trace::refine::*;
use vstd::prelude::*;

verus! {

pub(super) open spec fn substitutions(ps:Seq<(Ty,Ty)>)->TySubst {
    ps.map_values(|p:(Ty,Ty)| (p.1,p.0->Var_0))
}

proof fn lookup(ps:Seq<(Ty,Ty)>,seen:Set<Ty>,n:Name)
    requires !seen.contains(Ty::Var(n)),forall|j:int|0<=j<ps.len() ==> (#[trigger] ps[j]).0 is Var
    ensures ty_lookup(substitutions(derived::distinct(ps,seen)),n)==ty_lookup(substitutions(ps),n)
    decreases ps.len()
{
    if ps.len()>0 {
        let (var,value)=ps[0];
        let tail=ps.skip(1);
        assert(substitutions(ps).skip(1) =~= substitutions(tail));
        assert forall|j:int|0<=j<tail.len() implies (#[trigger] tail[j]).0 is Var by {assert(tail[j]==ps[j+1]);}
        if seen.contains(var) {lookup(tail,seen,n);}
        else {
            if var!=Ty::Var(n) {lookup(tail,seen.insert(var),n);}
            let kept=derived::distinct(tail,seen.insert(var));
            assert(substitutions(seq![(var,value)]+kept).skip(1) =~= substitutions(kept));
        }
    }
}

pub(super) proof fn same_lookup(ps:Seq<(Ty,Ty)>)
    requires forall|j:int|0<=j<ps.len() ==> (#[trigger] ps[j]).0 is Var
    ensures as_tyfun(substitutions(derived::distinct(ps,Set::empty())))==as_tyfun(substitutions(ps))
{
    assert(as_tyfun(substitutions(derived::distinct(ps,Set::empty()))) =~= as_tyfun(substitutions(ps))) by {
        assert forall|n:Name| #[trigger] as_tyfun(substitutions(derived::distinct(ps,Set::empty())))(n)==as_tyfun(substitutions(ps))(n) by {
            lookup(ps,Set::empty(),n);
        }
    }
}

pub(super) proof fn members<A>(ps:Seq<(A,A)>,seen:Set<A>)
    ensures forall|j:int|0<=j<derived::distinct(ps,seen).len() ==> ps.contains(#[trigger] derived::distinct(ps,seen)[j])
    decreases ps.len()
{
    if ps.len()>0 {
        let tail=ps.skip(1);
        let rest=if seen.contains(ps[0].0) {seen} else {seen.insert(ps[0].0)};
        members(tail,rest);
        assert forall|j:int|0<=j<derived::distinct(ps,seen).len() implies ps.contains(#[trigger] derived::distinct(ps,seen)[j]) by {
            let q=derived::distinct(ps,seen)[j];
            if !seen.contains(ps[0].0) && j==0 {assert(q==ps[0]);}
            else {
                let i=if seen.contains(ps[0].0) {j} else {j-1};
                assert(q==derived::distinct(tail,rest)[i]);
                let pos=choose|k:int|0<=k<tail.len() && tail[k]==q;
                assert(ps[pos+1]==q);
            }
        }
    }
}

proof fn same_type(a:TySubst,b:TySubst,ty:Ty)
    requires as_tyfun(a)==as_tyfun(b)
    ensures type_subst(a,ty)==type_subst(b,ty)
{ type_subst_same(a,ty);type_subst_same(b,ty); }

pub(super) proof fn same_inst(a:TySubst,b:TySubst,f:nat,e:Env,t:Tm)
    requires as_tyfun(a)==as_tyfun(b)
    ensures inst(f,e,a,t)==inst(f,e,b,t)
    decreases f
{
    if f==0 {return;}
    let n=(f-1) as nat;
    match t {
        Tm::Var(_,ty)|Tm::Const(_,ty)=>same_type(a,b,ty),
        Tm::Comb(l,r)=>{same_inst(a,b,n,e,*l);same_inst(a,b,n,e,*r);}
        Tm::Abs(x,ty,body)=>{
            same_type(a,b,ty);
            let newty=type_subst(a,ty);
            let v=Tm::Var(x,ty);
            let w=Tm::Var(x,newty);
            same_inst(a,b,n,e.push((v,w)),*body);
            assert forall|z:Ty| #[trigger] type_subst(a,z)==type_subst(b,z) by {same_type(a,b,z);}
            assert(inst_free(a,*body) =~= inst_free(b,*body));
            let y=variant(inst_free(a,*body),x,newty);
            let env=e.push((Tm::Var(y,ty),Tm::Var(y,newty)));
            same_inst(a,b,n,env,vsubst(seq![(Tm::Var(y,ty),v)],*body));
        },
    }
}

}
