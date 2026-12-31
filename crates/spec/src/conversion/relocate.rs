//! Relocating syntax references when a translation inserts type or term records.
use crate::trace::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::v1::write as encode_v1;
use vstd::prelude::*;

verus! {

/// The additional records for claim terms can change type and term indices.
/// Theorem and definition indices are unchanged.
pub struct Indices { pub tys: Seq<nat>, pub tms: Seq<nat> }

pub open spec fn indexes<A>(ids:Seq<nat>,old:Seq<A>,new:Seq<A>) -> bool {
    ids.len()==old.len() &&
        forall|i:int| 0<=i<ids.len() ==> #[trigger] ids[i]<new.len() && new[ids[i] as int]==old[i]
}

pub open spec fn represents(s:St,t:St,m:Indices) -> bool {
    t==(St{tys:t.tys,tms:t.tms,..s}) && indexes(m.tys,s.tys,t.tys) && indexes(m.tms,s.tms,t.tms)
}

pub open spec fn mapped(ids:Seq<nat>, xs:Seq<nat>) -> Seq<nat> {
    xs.map_values(|i:nat| ids[i as int])
}

pub open spec fn mapped_pairs(ids:Seq<nat>,xs:Seq<(nat,nat)>) -> Seq<(nat,nat)> {
    xs.map_values(|p:(nat,nat)| (ids[p.0 as int],ids[p.1 as int]))
}

pub open spec fn relocate(m:Indices,l:Line) -> Line {
    let y=m.tys; let t=m.tms;
    match l {
        Line::TyApp(n,ids) => Line::TyApp(n,mapped(y,ids)),
        Line::Const(n,i) => Line::Const(n,y[i as int]),
        Line::Var(n,i) => Line::Var(n,y[i as int]),
        Line::Comb(i,f,x) => Line::Comb(y[i as int],t[f as int],t[x as int]),
        Line::Abs(i,v,b) => Line::Abs(y[i as int],t[v as int],t[b as int]),
        Line::Def(n,h) => Line::Def(n,t[h as int]),
        Line::TyDef(i,p,h,n,a,r,vs) => Line::TyDef(y[i as int],t[p as int],h,n,a,r,vs),
        Line::Refl(x) => Line::Refl(t[x as int]),
        Line::Assume(x) => Line::Assume(t[x as int]),
        Line::Beta(x) => Line::Beta(t[x as int]),
        Line::Axiom(x) => Line::Axiom(t[x as int]),
        Line::AbsR(v,h) => Line::AbsR(t[v as int],h),
        Line::Inst(h,ps) => Line::Inst(h,mapped_pairs(t,ps)),
        Line::InstType(h,ps) => Line::InstType(h,mapped_pairs(y,ps)),
        Line::Claim(xs) => Line::Claim(mapped(t,xs)),
        _ => l,
    }
}

proof fn adjusted_types(ids:Seq<nat>,a:Seq<Ty>,b:Seq<Ty>,xs:Seq<nat>)
    requires indexes(ids,a,b), encode_v1::bounded(xs,a.len())
    ensures encode_v1::bounded(mapped(ids,xs),b.len()),
        xs.map_values(|i:nat| a[i as int]) == mapped(ids,xs).map_values(|i:nat| b[i as int])
{
    assert forall|j:int| 0<=j<xs.len() implies #[trigger] mapped(ids,xs)[j]<b.len()
        && a[xs[j] as int]==b[mapped(ids,xs)[j] as int] by { assert(xs[j]<a.len()); }
    assert(xs.map_values(|i:nat| a[i as int]) =~= mapped(ids,xs).map_values(|i:nat| b[i as int]));
}

proof fn adjusted_pairs<A>(ids:Seq<nat>,a:Seq<A>,b:Seq<A>,ps:Seq<(nat,nat)>)
    requires indexes(ids,a,b), encode_v1::bounded_pairs(ps,a.len())
    ensures ({
        let qs=mapped_pairs(ids,ps);
        encode_v1::bounded_pairs(qs,b.len()) && forall|j:int| 0<=j<ps.len() ==>
            b[(#[trigger] qs[j]).0 as int]==a[ps[j].0 as int] && b[qs[j].1 as int]==a[ps[j].1 as int]
    })
{
    let qs=mapped_pairs(ids,ps);
    assert forall|j:int| 0<=j<qs.len() implies (#[trigger] qs[j]).0<b.len() && qs[j].1<b.len()
        && b[qs[j].0 as int]==a[ps[j].0 as int] && b[qs[j].1 as int]==a[ps[j].1 as int] by {
        assert(ps[j].0<a.len() && ps[j].1<a.len());
    }
}

proof fn adjusted_inference(s:St,t:St,m:Indices,l:Line,r:Thm)
    requires represents(s,t,m), inference_result(s,l,r)
    ensures inference_result(t,relocate(m,l),r)
{
    match l {
        Line::Inst(_,ps) => {
            adjusted_pairs(m.tms,s.tms,t.tms,ps);
            let qs=mapped_pairs(m.tms,ps);
            assert(ps.map_values(|p:(nat,nat)| (s.tms[p.1 as int],s.tms[p.0 as int])) =~=
                qs.map_values(|p:(nat,nat)| (t.tms[p.1 as int],t.tms[p.0 as int])));
        }
        Line::InstType(_,ps) => {
            adjusted_pairs(m.tys,s.tys,t.tys,ps);
            let qs=mapped_pairs(m.tys,ps);
            assert forall|j:int| 0<=j<qs.len() implies (#[trigger] qs[j]).0<t.tys.len() && qs[j].1<t.tys.len()
                && t.tys[qs[j].0 as int] is Var by { assert(s.tys[ps[j].0 as int] is Var); }
            assert(ps.map_values(|p:(nat,nat)| (s.tys[p.1 as int],s.tys[p.0 as int]->Var_0)) =~=
                qs.map_values(|p:(nat,nat)| (t.tys[p.1 as int],t.tys[p.0 as int]->Var_0)));
        }
        _ => {}
    }
}

proof fn unique_result(s:St,l:Line,a:Thm,b:Thm)
    requires inference_result(s,l,a), inference_result(s,l,b)
    ensures a==b
{
    match l {
        Line::Refl(..)|Line::Assume(..)|Line::Beta(..)|Line::Trans(..)|Line::MkComb(..)|
        Line::AbsR(..)|Line::EqMp(..)|Line::Deduct(..)|Line::Inst(..)|Line::InstType(..)=>{},
        _=>{},
    }
}

pub proof fn indexes_push<A>(ids:Seq<nat>,a:Seq<A>,b:Seq<A>,x:A)
    requires indexes(ids,a,b)
    ensures indexes(ids.push(b.len()),a.push(x),b.push(x))
{
    assert forall|j:int| 0<=j<ids.push(b.len()).len() implies #[trigger] ids.push(b.len())[j]<b.push(x).len()
        && b.push(x)[ids.push(b.len())[j] as int]==a.push(x)[j] by {
        if j<ids.len() { assert(ids[j]<b.len()); }
    }
}

pub open spec fn relocated_indices(m: Indices, t: St, l: Line) -> Indices {
    match l {
        Line::TyVar(..) | Line::TyApp(..) => Indices { tys: m.tys.push(t.tys.len()), ..m },
        Line::Var(..) | Line::Const(..) | Line::Comb(..) | Line::Abs(..) =>
            Indices { tms: m.tms.push(t.tms.len()), ..m },
        _ => m,
    }
}

pub proof fn adjust(s:St,t:St,m:Indices,l:Line) -> (out:Indices)
    requires represents(s,t,m), !(l is Claim), step(s,l) is Some
    ensures out == relocated_indices(m,t,l), step(t,relocate(m,l)) is Some, represents(step(s,l)->Some_0,step(t,relocate(m,l))->Some_0,out),
        encode_v1::writable(l) ==> encode_v1::writable(relocate(m,l))
{
    let k=relocate(m,l);
    match l {
        Line::TyVar(n) => {
            indexes_push(m.tys,s.tys,t.tys,Ty::Var(n));
            Indices{tys:m.tys.push(t.tys.len()),..m}
        }
        Line::TyApp(n,ids) => {
            adjusted_types(m.tys,s.tys,t.tys,ids);
            indexes_push(m.tys,s.tys,t.tys,Ty::App(n,ids.map_values(|i:nat| s.tys[i as int])));
            Indices{tys:m.tys.push(t.tys.len()),..m}
        }
        Line::Const(..) | Line::Var(..) | Line::Comb(..) | Line::Abs(..) => {
            let a=step(s,l)->Some_0;
            indexes_push(m.tms,s.tms,t.tms,a.tms.last());
            Indices{tms:m.tms.push(t.tms.len()),..m}
        }
        Line::TyDef(..) | Line::TyDef2(..) | Line::Axiom(..) | Line::Def(..) | Line::Name(..) => m,
        Line::Claim(..) => m,
        _ => {
            let r=choose|r:Thm| #[trigger] inference_result(s,l,r);
            assert(inference_result(s,l,r));
            adjusted_inference(s,t,m,l,r);
            let other=choose|r:Thm| #[trigger] inference_result(t,k,r);
            unique_result(t,k,r,other);
            m
        }
    }
}


pub proof fn indexes_grow<A>(ids:Seq<nat>,a:Seq<A>,b:Seq<A>,c:Seq<A>)
    requires indexes(ids,a,b), b.is_prefix_of(c)
    ensures indexes(ids,a,c)
{
    assert forall|i:int| 0<=i<ids.len() implies #[trigger] ids[i]<c.len() && c[ids[i] as int]==a[i] by {
        assert(ids[i]<b.len());
    }
}
}
