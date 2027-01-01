//! Comparison of two HOLTrace 1 files, as `holtrace-opt compare` does it.
//! `compares` requires the same named theorems, no new axioms, and the same
//! definitions for everything that the output refers to.
use super::{axioms::*,reach::*,sound::*,state::*,syntax::*,*};
use super::Theory;
use vstd::prelude::*;

verus! {

/// A statement contributes its conclusion and each hypothesis to the roots.
pub open spec fn root_term(output:St,named:Seq<(Name,Thm)>,t:Tm)->bool {
    output.axioms.contains(t) || exists|i:int|0<=i<named.len() && {
        let h=(#[trigger] named[i]).1;
        h.c==t || h.hyps.contains(t)
    }
}

pub open spec fn selected_symbols(output:St,named:Seq<(Name,Thm)>)->Marked {
    |x:Sym| exists|t:Tm| #[trigger] root_term(output,named,t) && #[trigger] reachable(output,t,Vertex::Symbol(x))
}

/// Whether two replayed sequents agree. In alpha mode, compare the nameless
/// forms of the conclusion and the hypotheses in their HOL ordering.
pub open spec fn same_sequent(a:Thm,b:Thm,alpha:bool)->bool {
    if alpha {
        nameless(a.c)==nameless(b.c)
            && a.hyps.map_values(|t:Tm| nameless(t))==b.hyps.map_values(|t:Tm| nameless(t))
    } else { a==b }
}

pub open spec fn same_named(a:Seq<(Name,Thm)>,b:Seq<(Name,Thm)>,alpha:bool)->bool {
    if alpha {
        a.len()==b.len() && forall|i:int| 0<=i<a.len() ==>
            (#[trigger] a[i]).0==b[i].0 && same_sequent(a[i].1,b[i].1,alpha)
    } else { a==b }
}

/// Definitions for the output's symbols have the same rows in both files.
/// Only the output axioms and selected names seed the dependency traversal.
pub open spec fn agrees(input:St,output:St,names:Seq<Name>)->bool {
    exists|named:Seq<(Name,Thm)>| {
        let m=selected_symbols(output,named);
        &&& #[trigger] select(input,names,named)
        &&& #[trigger] select(output,names,named)
        &&& part(output.axioms,input.axioms)
        &&& output.defs.filter(dm(m))==input.defs.filter(dm(m))
        &&& output.tydefs.filter(tm_(m))==input.tydefs.filter(tm_(m))
    }
}

pub open spec fn agrees_with(input:St,output:St,names:Seq<Name>,alpha:bool)->bool {
    if !alpha { agrees(input,output,names) } else {
        exists|old:Seq<(Name,Thm)>,named:Seq<(Name,Thm)>| {
            let m=selected_symbols(output,named);
            &&& #[trigger] select(input,names,old)
            &&& #[trigger] select(output,names,named)
            &&& same_named(old,named,alpha)
            &&& part(output.axioms,input.axioms)
            &&& output.defs.filter(dm(m))==input.defs.filter(dm(m))
            &&& output.tydefs.filter(tm_(m))==input.tydefs.filter(tm_(m))
        }
    }
}

proof fn follows_type(s:St,t:Tm,ty:Ty,x:Sym)
    requires reachable(s,t,Vertex::Type(ty)),ty_mentions(x,ty)
    ensures reachable(s,t,Vertex::Symbol(x))
    decreases ty
{
    if let Ty::App(n,ys)=ty {
        if x==Sym::Ty(n) {followed(s,t,Vertex::Type(ty),Vertex::Symbol(x));}
        else {
            let i=choose|i:int| 0<=i<ys.len() && ty_mentions(x,#[trigger] ys[i]);
            followed(s,t,Vertex::Type(ty),Vertex::Type(ys[i]));
            follows_type(s,t,ys[i],x);
        }
    }
}

proof fn follows_term(s:St,root:Tm,t:Tm,x:Sym)
    requires reachable(s,root,Vertex::Term(t)),mentions(x,t)
    ensures reachable(s,root,Vertex::Symbol(x))
    decreases t
{
    let v=Vertex::Term(t);
    match t {
        Tm::Var(_,ty)=>{followed(s,root,v,Vertex::Type(ty));follows_type(s,root,ty,x);}
        Tm::Const(n,ty)=>if x==Sym::Const(n) {followed(s,root,v,Vertex::Symbol(x));}
            else {followed(s,root,v,Vertex::Type(ty));follows_type(s,root,ty,x);},
        Tm::Comb(f,a)=>{
            let next=if mentions(x,*f){*f}else{*a};
            followed(s,root,v,Vertex::Term(next));follows_term(s,root,next,x);
        }
        Tm::Abs(n,ty,b)=>if ty_mentions(x,ty) {
            let var=Vertex::Term(Tm::Var(n,ty));
            followed(s,root,v,var);followed(s,root,var,Vertex::Type(ty));follows_type(s,root,ty,x);
        } else {followed(s,root,v,Vertex::Term(*b));follows_term(s,root,*b,x);},
    }
}

pub proof fn covers_output(s:St,n:Seq<(Name,Thm)>,ds:Seq<Decl>)
    requires good(s,ds)
    ensures covers(s,n,selected_symbols(s,n))
{
    let m=selected_symbols(s,n);
    assert forall|x:Sym| #[trigger] root(s,n,x) implies m(x) by {
        let t=if exists|i:int| 0<=i<s.axioms.len() && mentions(x,#[trigger] s.axioms[i]) {
            let i=choose|i:int| 0<=i<s.axioms.len() && mentions(x,#[trigger] s.axioms[i]);
            s.axioms[i]
        } else {
            let i=choose|i:int| 0<=i<n.len() && thm_mentions(x,(#[trigger] n[i]).1);
            let h=n[i].1;
            if mentions(x,h.c){h.c} else {
                let j=choose|j:int|0<=j<h.hyps.len() && mentions(x,#[trigger] h.hyps[j]);
                h.hyps[j]
            }
        };
        assert(root_term(s,n,t));source(s,t);follows_term(s,t,t,x);
    }
    assert forall|i:int,x:Sym|0<=i<s.defs.len() && dm(m)(s.defs[i]) && #[trigger] mentions(x,s.defs[i].1) implies m(x) by {
        let (name,c)=s.defs[i];
        let y=Sym::Const(name);
        let t=choose|t:Tm|#[trigger] root_term(s,n,t) && #[trigger] reachable(s,t,Vertex::Symbol(y));
        assert(declares(s,y,c));
        followed(s,t,Vertex::Symbol(y),Vertex::Term(c));
        follows_term(s,t,c,x);
    }
    assert forall|i:int,x:Sym|0<=i<s.tydefs.len() && tm_(m)(s.tydefs[i]) && #[trigger] thm_mentions(x,s.tydefs[i].rth) implies m(x) by {
        let d=s.tydefs[i];
        assert(td_shape(d)); assert(d.rth.hyps.len()==0);
        let y=if m(Sym::Ty(d.ty)){Sym::Ty(d.ty)}else if m(Sym::Const(d.abs)){Sym::Const(d.abs)}else{Sym::Const(d.rep)};
        let t=choose|t:Tm|#[trigger] root_term(s,n,t) && #[trigger] reachable(s,t,Vertex::Symbol(y));
        assert(declares(s,y,d.rth.c));
        followed(s,t,Vertex::Symbol(y),Vertex::Term(d.rth.c));
        follows_term(s,t,d.rth.c,x);
    }
}

/// Selection and definition equality imply the directional theorem for
/// the output theory. The input may contain further axioms and definitions.
pub proof fn agreement_supports(input:St,output:St,names:Seq<Name>,ds:Seq<Decl>)
    requires agrees(input,output,names),uniq(input),good(output,ds)
    ensures exists|t:Theory| #[trigger] holds(input,names,t),
        forall|t:Theory| #[trigger] holds(input,names,t) ==> exists|u:Theory| #[trigger] holds(output,names,u) && within(u,t)
{
    let named=choose|n:Seq<(Name,Thm)>| #[trigger] select(input,names,n) && #[trigger] select(output,names,n) &&
        part(output.axioms,input.axioms) && output.defs.filter(dm(selected_symbols(output,n)))==input.defs.filter(dm(selected_symbols(output,n))) &&
        output.tydefs.filter(tm_(selected_symbols(output,n)))==input.tydefs.filter(tm_(selected_symbols(output,n)));
    covers_output(output,named,ds);
    within_ok(output,input,named,selected_symbols(output,named));
    assert(holds(input,names,theory(input,named)));
    assert forall|t:Theory| #[trigger] holds(input,names,t) implies exists|u:Theory| #[trigger] holds(output,names,u) && within(u,t) by {
        select_uniq(input,names,named,t.named);
        assert(holds(output,names,theory(output,named)));
    }
}

/// The names to compare: the requested ones, or else all names of the input
pub open spec fn names_for(input:St,asked:Seq<Name>)->Seq<Name> {
    if asked.len()==0 {input.names.map_values(|n:(Name,Thm)|n.0)} else {asked}
}

/// The comparison on replayed traces. Without requested names, the output has
/// exactly the names of the input.
pub open spec fn accepts(input:St,output:St,asked:Seq<Name>)->bool {
    let ns=names_for(input,asked);
    &&& ns.len()>0 && agrees(input,output,ns)
    &&& asked.len()==0 ==> ns.to_set()==names_for(output,seq![]).to_set()
}

/// The comparison on the bytes of two files
pub open spec fn compares(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>)->bool {
    exists|s:St,t:St| #[trigger] ordinary(input,s) && #[trigger] ordinary(output,t) && #[trigger] accepts(s,t,asked)
}


pub open spec fn accepts_with(input:St,output:St,asked:Seq<Name>,alpha:bool)->bool {
    if !alpha { accepts(input,output,asked) } else {
        let ns=names_for(input,asked);
        &&& ns.len()>0 && agrees_with(input,output,ns,alpha)
        &&& asked.len()==0 ==> ns.to_set()==names_for(output,seq![]).to_set()
    }
}

pub open spec fn compares_with(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>,alpha:bool)->bool {
    if !alpha { compares(input,output,asked) } else {
        exists|s:St,t:St| #[trigger] ordinary(input,s) && #[trigger] ordinary(output,t) && #[trigger] accepts_with(s,t,asked,alpha)
    }
}

}
