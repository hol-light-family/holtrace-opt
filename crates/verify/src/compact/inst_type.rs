use super::kernel::*;
use crate::kernel::arena::*;
use holtrace_spec::compact::{derived,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn pairs<A>(table:Seq<A>, ids:Seq<(u32,u32)>)->Seq<(A,A)> {
    ids.map_values(|p:(u32,u32)| (table[p.0 as int],table[p.1 as int]))
}
pub(crate) open spec fn typed(a:&Arena,ps:Seq<(u32,u32)>,th:Theory)->bool {
    forall|i:int| 0<=i<ps.len() ==> {
        let (l,r)=#[trigger] ps[i];
        l<a.tv@.len() && r<a.tv@.len() && is_type(th,a.tv@[l as int]) && is_type(th,a.tv@[r as int])
    }
}

/// Append one pair to the left-to-right evaluation of saved indices.
proof fn more<A>(s:machine::State,ps:Seq<(A,A)>,save:spec_fn(machine::State,A)->machine::Out<nat>,
    mid:machine::State,ids:Seq<(nat,nat)>,v:A,t:A,a:machine::State,x:nat,b:machine::State,y:nat)
    requires derived::indices(s,ps,save)==Some((mid,ids)),save(mid,v)==Some((a,x)),save(a,t)==Some((b,y))
    ensures derived::indices(s,ps.push((v,t)),save)==Some((b,ids.push((x,y))))
    decreases ps.len()
{
    reveal_with_fuel(derived::indices,2);
    if ps.len()>0 {
        let (v0,t0)=ps[0];
        let (s1,x0)=save(s,v0)->Some_0;
        let (s2,y0)=save(s1,t0)->Some_0;
        let (s3,rest)=derived::indices(s2,ps.skip(1),save)->Some_0;
        more(s2,ps.skip(1),save,mid,rest,v,t,a,x,b,y);
        assert(ps.push((v,t)).skip(1) =~= ps.skip(1).push((v,t)));
        assert(ids.push((x,y)) =~= seq![(x0,y0)]+rest.push((x,y)));
    }else {
        assert(ps =~= Seq::<(A,A)>::empty());assert(ps.push((v,t)) =~= seq![(v,t)]);
        assert(ps.push((v,t)).skip(1) =~= Seq::<(A,A)>::empty());
        assert(ids.push((x,y)) =~= seq![(x,y)]);
    }
}

spec fn positions(ps:Seq<(SavedType,SavedType)>)->Seq<(nat,nat)> {
    ps.map_values(|p:(SavedType,SavedType)|(p.0.compact@,p.1.compact@))
}

pub(crate) fn inst_type(k:&mut Kernel,h:u32,ps:&Vec<(u32,u32)>)->(out:Option<u32>)
    requires old(k).wf(),typed(&old(k).e.ar,ps@,theory_of(old(k).tab.decls@))
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        out is None && !final(k).limited() ==> derived::inst_type(old(k).state(),h as nat,pairs(old(k).e.ar.tv@,ps@)) is None,
        out matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len()
            && final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()})
            && derived::inst_type(old(k).state(),h as nat,pairs(old(k).e.ar.tv@,ps@))==Some((final(k).state(),id as nat))
{
    hide(machine::kernel);hide(machine::save_type);hide(machine::infer);hide(derived::inst_type);
    let mut saved:Vec<(SavedType,SavedType)>=Vec::new();
    let ghost src=k.state();let ghost table=k.e.ar.tv@;let ghost vals=pairs(table,ps@);
    let ghost mut seen=Set::<Ty>::empty();
    let ghost mut kept=Seq::<(Ty,Ty)>::empty();
    let ghost save=|s:machine::State,t:Ty| machine::save_type(s,t);
    assert(vals.skip(0) =~= vals);
    for i in 0..ps.len()
        invariant
            k.recording()==old(k).recording(),vals==pairs(table,ps@),src==old(k).state(),k.tab.ths.len()==old(k).tab.ths.len(),k.wf(),save==(|s:machine::State,t:Ty|machine::save_type(s,t)),k.e==old(k).e,k.tab.decls@==old(k).tab.decls@,k.state()==(machine::State{history:k.state().history,..src}),
            typed(&k.e.ar,ps@,theory_of(k.tab.decls@)), table==k.e.ar.tv@,
            forall|t:Ty| #[trigger] seen.contains(t) <==> exists|j:int| 0<=j<i && #[trigger] vals[j].0==t,
            kept+derived::distinct(vals.skip(i as int),seen)==derived::distinct(vals,Set::empty()),
            derived::indices(src,kept,save)==Some((k.state(),positions(saved@))),
            forall|j:int| 0<=j<saved.len() ==> {let p=#[trigger] saved@[j];
                p.0.in_states(k.tab.st@,machine::kernel(k.state())) && p.1.in_states(k.tab.st@,machine::kernel(k.state()))}
    {
        let (v,t)=ps[i];
        let mut j=0;let mut duplicate=false;
        while j<i
            invariant_except_break !duplicate
            invariant vals==pairs(table,ps@),v==ps@[i as int].0,j<=i,i<ps.len(),k.wf(),table==k.e.ar.tv@,typed(&k.e.ar,ps@,theory_of(k.tab.decls@)),
                forall|z:int| 0<=z<j ==> (#[trigger] vals[z]).0!=vals[i as int].0
            ensures duplicate ==> j<i && vals[j as int].0==vals[i as int].0, !duplicate ==> j==i
            decreases i-j
        {
            let prev=ps[j].0;
            proof{assert(ps@[j as int].0<k.e.ar.tv@.len());assert(ps@[i as int].0<k.e.ar.tv@.len());k.e.ar.inj_ty(prev as int,v as int);}
            if prev==v {duplicate=true;assert(vals[j as int].0==vals[i as int].0);break;}
            j+=1;
        }
        let ghost tail=vals.skip(i as int);
        assert(tail.skip(1) =~= vals.skip(i+1));
        if duplicate {
            assert(vals[j as int].0==vals[i as int].0);
            assert(seen.contains(vals[i as int].0));
        }else{
            assert(!seen.contains(vals[i as int].0));
            let ghost mid=k.state();
            let a=k.save_type(v)?;
            let ghost s1=k.state();
            assert(save(mid,table[v as int])==Some((s1,a.compact@)));
            let b=k.save_type(t)?;
            assert(save(s1,table[t as int])==Some((k.state(),b.compact@)));
            let ghost prev=saved@;
            saved.push((a,b));
            proof{
                assert forall|q:int|0<=q<saved.len() implies {
                    let p=#[trigger] saved@[q];p.0.in_states(k.tab.st@,machine::kernel(k.state())) && p.1.in_states(k.tab.st@,machine::kernel(k.state()))
                } by {if q<prev.len(){assert(saved@[q]==prev[q]);}}
                more(src,kept,save,mid,positions(prev),table[v as int],table[t as int],s1,a.compact@,k.state(),b.compact@);
                assert(positions(saved@) =~= positions(prev).push((a.compact@,b.compact@)));
                kept=kept.push(vals[i as int]);
                seen=seen.insert(vals[i as int].0);
            }
        }
        assert forall|t:Ty| #[trigger] seen.contains(t) <==> exists|j:int| 0<=j<i+1 && #[trigger] vals[j].0==t by {}
        assert(kept+derived::distinct(vals.skip(i+1),seen) =~= derived::distinct(vals,Set::empty()));
    }
    assert(vals.skip(ps.len() as int) =~= Seq::<(Ty,Ty)>::empty());
    assert(kept =~= derived::distinct(vals,Set::empty()));
    let r=k.infer(Inference::InstType(h,saved));
    proof{reveal(derived::inst_type);}
    r
}

}
