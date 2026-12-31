use holtrace_spec::compact::{derived,goals::Goal,lemma::*,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{hol_facts::*,refine::*,syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn typed(th:Theory,vs:Values)->bool {
    forall|v:Tm| #[trigger] vs.contains_key(v) ==> v is Var && fine(th,v) && fine(th,vs[v]) && type_of(v)==type_of(vs[v])
}

pub(crate) proof fn insert(th:Theory,vs:Values,v:Tm,t:Tm)
    requires sane(th),typed(th,vs),v is Var,fine(th,t),type_of(t)==type_of(v)
    ensures typed(th,vs.insert(v,t))
{
    type_same(th,t);
    typing_ok(th,seq![],nameless(t));
    assert(fine(th,v));
    assert forall|x:Tm| #[trigger] vs.insert(v,t).contains_key(x) implies x is Var &&
        fine(th,x) && fine(th,vs.insert(v,t)[x]) && type_of(x)==type_of(vs.insert(v,t)[x]) by {
        if x!=v {assert(vs.contains_key(x));}
    }
}

pub(crate) proof fn capture_typed(th:Theory,p:Term,t:Subject,b:Set<Tm>,vs:Values)
    requires sane(th),fine(th,t.term),typed(th,vs)
    ensures capture(p,t,b,vs) matches Some(ws) ==> typed(th,ws)
    decreases p
{
    if known(p,vs){return;}
    match (p,t.term) {
        (Term::Free(n,y),u)=>{if type_of(u)==y{insert(th,vs,Tm::Var(n,y),u);}},
        (Term::App(f,x),Tm::Comb(g,y))=>{
            let a=Subject{term:*g,..t};
            capture_typed(th,*f,a,b,vs);
            if let Some(ws)=capture(*f,a,b,vs){capture_typed(th,*x,Subject{term:*y,..t},b,ws);}
        }
        (Term::Lam(_,q),Tm::Abs(n,y,z))=>{
            abs_fine(th,n,y,*z);
            capture_typed(th,*q,Subject{term:*z,..t},b.insert(Tm::Var(n,y)),vs);
        }
        _=>{}
    }
}

pub(crate) proof fn typed_pairs(th:Theory,vars:Seq<Tm>,vs:Values)
    requires typed(th,vs)
    ensures forall|j:int| 0<=j<pairs(vars,vs).len() ==> {
        let p=#[trigger] pairs(vars,vs)[j]; p.0 is Var && fine(th,p.0) && fine(th,p.1) && type_of(p.0)==type_of(p.1)
    }
    decreases vars.len()
{
    if vars.len()>0 {
        let v=vars[0];
        let rest=pairs(vars.skip(1),vs);
        typed_pairs(th,vars.skip(1),vs);
        assert forall|j:int| 0<=j<pairs(vars,vs).len() implies {
            let p=#[trigger] pairs(vars,vs)[j]; p.0 is Var && fine(th,p.0) && fine(th,p.1) && type_of(p.0)==type_of(p.1)
        } by {
            if vs.contains_key(v) && vs[v]!=v && j>0 {assert(pairs(vars,vs)[j]==rest[j-1]);}
        }
    }
}

proof fn replaced(th:Theory,t:Tm,vs:Values)
    requires typed(th,vs),fine(th,t)
    ensures fine(th,replace(t,vs))
{
    let vars=variables(nameless(t),seq![]);
    let pairs=pairs(vars,vs);
    typed_pairs(th,vars,vs);
    let sub=pairs.map_values(|q:(Tm,Tm)|(q.1,q.0));
    let s=as_fun(sub);
    assert forall|n:Name,ty:Ty| is_type(th,ty) implies has_type(th,#[trigger] s(n,ty),ty) by {
        let v=Tm::Var(n,ty);holtrace_spec::trace::syntax_facts::lookup_in(sub,v);
        if lookup(sub,v)!=v {
            let j=choose|j:int| 0<=j<sub.len() && sub[j].1==v && lookup(sub,v)==#[trigger] sub[j].0;
            assert(sub[j]==(pairs[j].1,pairs[j].0));
            type_same(th,pairs[j].1);
        }
    }
    typing_subst(th,seq![],s,nameless(t));vsubst_same(sub,t);
}

pub(crate) open spec fn pending_typed(th:Theory,ps:Seq<Pending>)->bool {
    forall|j:int| 0<=j<ps.len() ==> fine(th,(#[trigger] ps[j]).term)
}

pub(crate) proof fn goal_typed(th:Theory,p:Pending,vs:Values)
    requires sane(th),fine(th,p.term),typed(th,vs)
    ensures match premise_goal(p,vs) { Goal::Any=>true,Goal::Whole(t)|Goal::Form(t)|Goal::Left(t)|Goal::Right(t)=>fine(th,t) }
{
    replaced(th,p.term,vs);
    if is_eq(p.term){eq_shape(th,p.term);replaced(th,eq_l(p.term),vs);replaced(th,eq_r(p.term),vs);}
}

pub(crate) open spec fn indexed(ps:Seq<Pending>)->bool {
    forall|j:int| 0<=j<ps.len() ==> (#[trigger] ps[j]).index==j
}

pub(crate) proof fn strip_indexed(s:machine::State,c:Tm,ps:Seq<Pending>,ants:nat,eq:bool)
    requires indexed(ps)
    ensures strip(s,c,ps,ants,eq) matches Some((_,qs)) ==> indexed(qs)
    decreases ants
{
    if ants>0 {
        if let Some((_,(a,b)))=derived::split_imp(s,c) {
            let row=Pending{index:ps.len(),term:a,hypothesis:false};
            assert(indexed(ps.push(row))) by {
                assert forall|j:int| 0<=j<ps.push(row).len() implies (#[trigger] ps.push(row)[j]).index==j by {
                    if j<ps.len(){assert(ps.push(row)[j]==ps[j]);}
                }
            }
            strip_indexed(s,b,ps.push(row),(ants-1) as nat,eq);
        }
    }else if eq && is_eq(c) {
        let row=Pending{index:ps.len(),term:eq_l(c),hypothesis:false};
        assert(indexed(ps.push(row))) by {
            assert forall|j:int| 0<=j<ps.push(row).len() implies (#[trigger] ps.push(row)[j]).index==j by {
                if j<ps.len(){assert(ps.push(row)[j]==ps[j]);}
            }
        }
    }
}

pub(crate) proof fn strip_typed(th:Theory,s:machine::State,c:Tm,ps:Seq<Pending>,ants:nat,eq:bool)
    requires sane(th),fine(th,c),pending_typed(th,ps)
    ensures strip(s,c,ps,ants,eq) matches Some((c,qs)) ==> fine(th,c) && pending_typed(th,qs)
    decreases ants
{
    if ants>0 {
        if let Some((_,(a,b)))=derived::split_imp(s,c) {
            reveal_with_fuel(nameless,3);reveal_with_fuel(typing,3);
            let x=Pending{index:ps.len(),term:a,hypothesis:false};
            assert(pending_typed(th,ps.push(x))) by {
                assert forall|j:int|0<=j<ps.push(x).len() implies fine(th,(#[trigger] ps.push(x)[j]).term) by {
                    if j<ps.len(){assert(ps.push(x)[j]==ps[j]);}
                }
            }
            strip_typed(th,s,b,ps.push(x),(ants-1) as nat,eq);
        }
    }else if eq && is_eq(c) {
        eq_shape(th,c);
        let x=Pending{index:ps.len(),term:eq_l(c),hypothesis:false};
        assert(pending_typed(th,ps.push(x))) by {
            assert forall|j:int|0<=j<ps.push(x).len() implies fine(th,(#[trigger] ps.push(x)[j]).term) by {
                if j<ps.len(){assert(ps.push(x)[j]==ps[j]);}
            }
        }
    }
}
}
