use holtrace_spec::trace::state::St;
use holtrace_spec::{trace,v1::write};
use crate::kernel::replay::*;
use crate::kernel::subst::clone_bytes;
use holtrace_spec::conversion::relocate::*;
use vstd::prelude::*;
verus! {

fn ids(rows:&Vec<u32>,src:&Vec<u32>)->(out:Vec<u32>)
    requires write::bounded(nats(src@),rows.len() as nat)
    ensures nats(out@)==mapped(nats(rows@),nats(src@))
{
    let mut v=Vec::new();
    while v.len()<src.len()
        invariant write::bounded(nats(src@),rows.len() as nat),v.len()<=src.len(),forall|j:int| 0<=j<v.len() ==> (#[trigger] v@[j])==rows@[src@[j] as int] && src@[j]<rows.len()
        decreases src.len()-v.len()
    {
        let x=src[v.len()]; assert(nats(src@)[v.len() as int]<rows.len());
        v.push(rows[x as usize]);
    }
    assert(nats(v@) =~= mapped(nats(rows@),nats(src@)));
    v
}
fn pairs(rows:&Vec<u32>,src:&Vec<(u32,u32)>)->(out:Vec<(u32,u32)>)
    requires write::bounded_pairs(nat2(src@),rows.len() as nat)
    ensures nat2(out@)==mapped_pairs(nats(rows@),nat2(src@))
{
    let mut v=Vec::new();
    while v.len()<src.len()
        invariant write::bounded_pairs(nat2(src@),rows.len() as nat),v.len()<=src.len(),forall|j:int| 0<=j<v.len() ==> (#[trigger] v@[j])==(rows@[src@[j].0 as int],rows@[src@[j].1 as int]) && src@[j].0<rows.len() && src@[j].1<rows.len()
        decreases src.len()-v.len()
    {
        let (a,b)=src[v.len()];
        assert(nat2(src@)[v.len() as int].0<rows.len() && nat2(src@)[v.len() as int].1<rows.len());
        v.push((rows[a as usize],rows[b as usize]));
    }
    assert(nat2(v@) =~= mapped_pairs(nats(rows@),nat2(src@)));
    v
}

fn copy_names(ns:&Vec<Vec<u8>>)->(v:Vec<Vec<u8>>) ensures names_of(v@)==names_of(ns@)
{
    let mut v=Vec::new();
    for i in 0..ns.len() invariant v.len()==i,forall|j:int| 0<=j<i ==> (#[trigger] v@[j])@==ns@[j]@
    {v.push(clone_bytes(&ns[i]));}
    assert(names_of(v@) =~= names_of(ns@)); v
}

pub(super) fn line(src:&LineX,tys:&Vec<u32>,tms:&Vec<u32>,Ghost(s):Ghost<St>)->(out:LineX)
    requires !(src is Claim), trace::step(s,src.v()) is Some, tys.len()==s.tys.len(),tms.len()==s.tms.len()
    ensures out.v()==relocate(Indices{tys:nats(tys@),tms:nats(tms@)},src.v())
{
    proof {write::checked_bounds(s,src.v());}
    match src {
        LineX::TyVar(n)=>LineX::TyVar(clone_bytes(n)),
        LineX::TyApp(n,xs)=>LineX::TyApp(clone_bytes(n),ids(tys,xs)),
        LineX::Const(n,y)=>LineX::Const(clone_bytes(n),tys[*y as usize]),
        LineX::Var(n,y)=>LineX::Var(clone_bytes(n),tys[*y as usize]),
        LineX::Comb(y,f,x)=>LineX::Comb(tys[*y as usize],
            tms[*f as usize],tms[*x as usize]),
        LineX::Abs(y,f,x)=>LineX::Abs(tys[*y as usize],
            tms[*f as usize],tms[*x as usize]),
        LineX::Refl(x)=>LineX::Refl(tms[*x as usize]),
        LineX::Assume(x)=>LineX::Assume(tms[*x as usize]),
        LineX::Beta(x)=>LineX::Beta(tms[*x as usize]),
        LineX::Axiom(x)=>LineX::Axiom(tms[*x as usize]),
        LineX::Def(n,x)=>LineX::Def(clone_bytes(n),tms[*x as usize]),
        LineX::MkComb(h,j)=>LineX::MkComb(*h,*j),LineX::Trans(h,j)=>LineX::Trans(*h,*j),
        LineX::EqMp(h,j)=>LineX::EqMp(*h,*j),LineX::Deduct(h,j)=>LineX::Deduct(*h,*j),
        LineX::AbsR(x,h)=>LineX::AbsR(tms[*x as usize],*h),
        LineX::Inst(h,ps)=>LineX::Inst(*h,pairs(tms,ps)), LineX::InstType(h,ps)=>LineX::InstType(*h,pairs(tys,ps)),
        LineX::Name(n,h)=>LineX::Name(clone_bytes(n),*h), LineX::TyDef2(i)=>LineX::TyDef2(*i),
        LineX::TyDef(y,p,h,n,a,r,vs)=>LineX::TyDef(tys[*y as usize],
            tms[*p as usize],*h,clone_bytes(n),clone_bytes(a),clone_bytes(r),copy_names(vs)),
        LineX::Claim(_)=>unreachable!(),
    }
}
}
