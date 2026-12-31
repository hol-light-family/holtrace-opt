//! Execute the primitive inferences used by compact theorem applications.
use crate::compact::{derive, kernel::*, expression::conclusion};
use crate::kernel::{arena::*,ops::*,rules::*,replay::*};
use holtrace_spec::compact::{derived,machine};
use holtrace_spec::conversion::encode::*;
use holtrace_spec::hol::*;
use holtrace_spec::trace::{refine::*,syntax::*};

use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub(crate) struct Mp {pub(crate) thm:u32,pub(crate) p:u32,pub(crate) q:u32,pub(crate) implies:u32}

impl Mp {
    pub(crate) open spec fn value(self,a:&Arena)->machine::Mp {
        machine::Mp{thm:self.thm as nat,p:a.mv@[self.p as int],q:a.mv@[self.q as int],implies:a.mv@[self.implies as int]}
    }
    pub(crate) open spec fn valid(self,a:&Arena)->bool {
        self.p<a.mv@.len() && self.q<a.mv@.len() && self.implies<a.mv@.len()
    }

    pub(crate) open spec fn fine(self,k:&Kernel)->bool {
        let th=theory_of(k.tab.decls@);
        let ts=k.e.ar.mv@;
        fine(th,ts[self.p as int]) && fine(th,ts[self.q as int]) && fine(th,ts[self.implies as int])
    }

    pub(crate) fn declare(k:&Kernel,h:u32)->(r:Option<Mp>)
        requires k.wf()
        ensures match r {
            Some(m)=>m.thm==h && h<k.tab.ths.len() && m.valid(&k.e.ar) && m.fine(k) && machine::declare_mp(k.state(),h as nat)==Some(m.value(&k.e.ar)),
            None=>machine::declare_mp(k.state(),h as nat) is None,
        }
    {
        if h as usize>=k.tab.ths.len(){return None;}
        let th=&k.tab.ths[h as usize];
        let a=&k.e.ar;
        let c=conclusion(k,h);
        let (l,q,_)=a.dest_eq(c)?;
        let (f,z)=match a.node(l){TmNode::Comb(f,z)=>(f,z),_=>return None};
        let (op,p)=match a.node(f){TmNode::Comb(op,p)=>(op,p),_=>return None};
        if !matches!(a.node(op),TmNode::Const(..))||!matches!(a.node(p),TmNode::Var(..))||!matches!(a.node(q),TmNode::Var(..)){return None;}
        proof { a.inj(p as int,q as int);a.inj(z as int,q as int); }
        if p==q || z!=q || th.hyps.len()!=1{return None;}
        proof {
            a.inj(th.hyps@[0] as int,p as int);
            assert(hv(a.mv@,th.hyps@) =~= seq![a.mv@[th.hyps@[0] as int]]);
        }
        if th.hyps[0]!=p{
            assert(hv(a.mv@,th.hyps@)[0]!=a.mv@[p as int]);
            assert(hv(a.mv@,th.hyps@)!=seq![a.mv@[p as int]]);
            return None;
        }
        proof {
            let theory=theory_of(k.tab.decls@);
            holtrace_spec::trace::sound::legal_sane(k.tab.decls@);
            eq_shape(theory,a.mv@[c as int]);
            assert(fine(theory,a.mv@[l as int]));
            application_operands_typed(theory,a.mv@[l as int]);
            application_operands_typed(theory,a.mv@[f as int]);
        }
        Some(Mp{thm:h,p,q,implies:op})
    }
}


pub(crate) open spec fn well_typed_pairs(a:&Arena,ps:Seq<(u32,u32)>,theory:Theory)->bool {
    ids_ok(ps,a.mv@.len() as int) && forall|i:int| 0<=i<ps.len() ==> {
        let p=#[trigger] ps[i];
        fine(theory,a.mv@[p.0 as int]) && fine(theory,a.mv@[p.1 as int])
    }
}

fn checked_pairs(a:&Arena,ps:&Vec<(u32,u32)>,i:usize,seen:&mut Vec<u32>,out:&mut Vec<(u32,u32)>)->(ok:bool)
    requires a.wf(),i<=ps.len(),ids_ok(ps@,a.mv@.len() as int),super::valid_ids(a,old(seen)@),ids_ok(old(out)@,a.mv@.len() as int)
    ensures super::valid_ids(a,final(seen)@),ids_ok(final(out)@,a.mv@.len() as int),
        !ok ==> exists|j:int| i<=j<ps.len() && (!((#[trigger] sv(a.mv@,ps@)[j]).0 is Var) ||
            type_of(sv(a.mv@,ps@)[j].0)!=type_of(sv(a.mv@,ps@)[j].1)),
        ok ==> {
            &&& old(out)@.is_prefix_of(final(out)@)
            &&& forall|j:int| i<=j<ps.len() ==> (#[trigger] sv(a.mv@,ps@)[j]).0 is Var &&
                type_of(sv(a.mv@,ps@)[j].0)==type_of(sv(a.mv@,ps@)[j].1)
            &&& sv(a.mv@,final(out)@)==sv(a.mv@,old(out)@)+derived::distinct(sv(a.mv@,ps@).skip(i as int),super::terms(a,old(seen)@).to_set())
            &&& forall|j:int| old(out).len()<=j<final(out).len() ==> ps@.contains(#[trigger] final(out)@[j])
        }
    decreases ps.len()-i
{
    if i==ps.len(){
        assert(sv(a.mv@,ps@).skip(i as int) =~= Seq::<(Tm,Tm)>::empty());
        return true;
    }
    let (v,t)=ps[i];
    assert(sv(a.mv@,ps@)[i as int]==(a.mv@[v as int],a.mv@[t as int]));
    if !matches!(a.node(v),TmNode::Var(..)){return false;}
    let vy=a.ty_of(v);let ty=a.ty_of(t);
    proof {a.inj_ty(vy as int,ty as int);}
    if vy!=ty{return false;}
    let seen_before=super::contains(a,seen,v);
    proof {super::terms(a,seen@).to_set_ensures();}
    if !seen_before {
        out.push((v,t));seen.push(v);
        proof {
            super::pushed(a,old(seen)@,v);
            assert(sv(a.mv@,out@) =~= sv(a.mv@,old(out)@).push((a.mv@[v as int],a.mv@[t as int])));
        }
    }
    assert(sv(a.mv@,ps@).skip(i as int).skip(1) =~= sv(a.mv@,ps@).skip(i+1));
    let ghost prefix=out@;
    let result=checked_pairs(a,ps,i+1,seen,out);
    if result {
        assert(old(out)@.is_prefix_of(out@)) by { assert(old(out)@.is_prefix_of(prefix)); }
        assert forall|j:int| old(out).len()<=j<out.len() implies ps@.contains(#[trigger] out@[j]) by {
            if j<prefix.len() {assert(j==old(out).len());assert(out@[j]==prefix[j]);assert(prefix[j]==ps@[i as int]);}
        }
        assert forall|j:int| i<=j<ps.len() implies (#[trigger] sv(a.mv@,ps@)[j]).0 is Var &&
                type_of(sv(a.mv@,ps@)[j].0)==type_of(sv(a.mv@,ps@)[j].1) by {
            if j==i {assert(sv(a.mv@,ps@)[j]==(a.mv@[v as int],a.mv@[t as int]));}
        }
        assert(sv(a.mv@,out@) =~= sv(a.mv@,old(out)@)+derived::distinct(sv(a.mv@,ps@).skip(i as int),super::terms(a,old(seen)@).to_set()));
    }
    result
}

spec fn positions(ps: Seq<(Saved,Saved)>)->Seq<(nat,nat)> {
    ps.map_values(|p:(Saved,Saved)|(p.0.compact@,p.1.compact@))
}

fn save_pairs(k:&mut Kernel,ps:&Vec<(u32,u32)>,i:usize,out:&mut Vec<(Saved,Saved)>)->(ok:bool)
    requires old(k).wf(),i<=ps.len(),
        well_typed_pairs(&old(k).e.ar,ps@,theory_of(old(k).tab.decls@)),
        forall|j:int| 0<=j<old(out).len() ==> {
            let p=#[trigger] old(out)@[j];
            p.0.in_states(old(k).tab.st@,machine::kernel(old(k).state())) && p.1.in_states(old(k).tab.st@,machine::kernel(old(k).state()))
        }
    ensures final(k).recording() == old(k).recording(),
        !ok ==> final(k).limited(),final(k).wf(),final(k).e==old(k).e,final(k).tab.decls@==old(k).tab.decls@,
        ok ==> {
            &&& forall|j:int| 0<=j<final(out).len() ==> {
                let p=#[trigger] final(out)@[j];
                p.0.in_states(final(k).tab.st@,machine::kernel(final(k).state())) && p.1.in_states(final(k).tab.st@,machine::kernel(final(k).state()))
            }
            &&& final(k).tab.ths.len()==old(k).tab.ths.len()
            &&& final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()})
            &&& derived::indices(old(k).state(),sv(old(k).e.ar.mv@,ps@).skip(i as int),|s:machine::State,t:Tm|machine::save_term(s,t))
                ==Some((final(k).state(),positions(final(out)@).skip(old(out).len() as int)))
            &&& old(out)@.is_prefix_of(final(out)@)
        }
    decreases ps.len()-i
{
    hide(machine::save_term);hide(machine::kernel);hide(derived::indices);
    if i==ps.len(){
        assert(sv(k.e.ar.mv@,ps@).skip(i as int) =~= Seq::<(Tm,Tm)>::empty());
        assert(positions(out@).skip(out.len() as int) =~= Seq::<(nat,nat)>::empty());
        reveal(derived::indices);
        return true;
    }
    let (v,t)=ps[i];
    let x=match k.save_term(v){Some(x)=>x,None=>return false};
    let ghost middle=*k;
    let y=match k.save_term(t){Some(x)=>x,None=>return false};
    proof {
        save_term_total(old(k).state(),k.e.ar.mv@[v as int],theory_of(k.tab.decls@));
        save_term_total(middle.state(),k.e.ar.mv@[t as int],theory_of(k.tab.decls@));
    }
    out.push((x,y));
    proof {
        assert forall|j:int| 0<=j<out.len() implies {
            let p=#[trigger] out@[j];
            p.0.in_states(k.tab.st@,machine::kernel(k.state())) && p.1.in_states(k.tab.st@,machine::kernel(k.state()))
        } by {
            if j<old(out).len() {assert(out@[j]==old(out)@[j]);}
        }
        assert(sv(k.e.ar.mv@,ps@).skip(i as int).skip(1) =~= sv(k.e.ar.mv@,ps@).skip(i+1));
    }
    let ghost prefix=out@;
    let ok=save_pairs(k,ps,i+1,out);
    if ok {
        proof {
            assert(out@[old(out).len() as int]==prefix[old(out).len() as int]);
            assert(prefix[old(out).len() as int]==(x,y));
            assert(positions(out@).skip(old(out).len() as int) =~=
                seq![(x.compact@,y.compact@)]+positions(out@).skip(prefix.len() as int));
            reveal(derived::indices);
        }
    }
    ok
}

#[verifier::spinoff_prover]
pub(crate) fn ordered_inst(k:&mut Kernel,h:u32,pairs:&Vec<(u32,u32)>)->(r:Option<u32>)
    requires old(k).wf(),well_typed_pairs(&old(k).e.ar,pairs@,theory_of(old(k).tab.decls@))
    ensures final(k).recording()==old(k).recording(),
        r is None ==> final(k).limited() || derived::ordered_inst(old(k).state(),h as nat,sv(old(k).e.ar.mv@,pairs@)) is None,
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::ordered_inst(old(k).state(),h as nat,sv(old(k).e.ar.mv@,pairs@))==Some((final(k).state(),id as nat))
{
    hide(machine::infer);hide(machine::kernel);hide(derived::indices);hide(derived::ordered_inst);
    let mut out=Vec::new();
    if !save_pairs(k,pairs,0,&mut out){return None;}
    assert(positions(out@).skip(0) =~= positions(out@));
    assert(sv(k.e.ar.mv@,pairs@).skip(0) =~= sv(k.e.ar.mv@,pairs@));
    let r=k.infer(Inference::Inst(h,out));
    proof {reveal(derived::ordered_inst);}
    r
}

#[verifier::spinoff_prover]
pub(crate) fn inst(k:&mut Kernel,h:u32,pairs:&Vec<(u32,u32)>)->(r:Option<u32>)
    requires old(k).wf(),ids_ok(pairs@,old(k).e.ar.mv@.len() as int),forall|i:int| 0<=i<pairs.len() ==>
        fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[(#[trigger] pairs@[i]).1 as int])
    ensures final(k).recording() == old(k).recording(),
        r is None ==> final(k).limited() || derived::inst(old(k).state(),h as nat,sv(old(k).e.ar.mv@,pairs@)) is None,
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::inst(old(k).state(),h as nat,sv(old(k).e.ar.mv@,pairs@))==Some((final(k).state(),id as nat))
{
    hide(derived::inst);hide(derived::indices);hide(derived::distinct);hide(machine::infer);hide(machine::kernel);
    let mut unique=Vec::new();let mut seen=Vec::new();
    let ghost ps=sv(k.e.ar.mv@,pairs@);
    assert(super::terms(&k.e.ar,seen@).to_set() =~= Set::<Tm>::empty()) by { super::terms(&k.e.ar,seen@).to_set_ensures(); }
    if !checked_pairs(&k.e.ar,pairs,0,&mut seen,&mut unique){reveal(derived::inst);return None;}
    assert(ps.skip(0) =~= ps);
    assert(sv(k.e.ar.mv@,unique@) =~= derived::distinct(ps,Set::empty()));
    assert forall|j:int| 0<=j<unique.len() implies
        fine(theory_of(k.tab.decls@),k.e.ar.mv@[(#[trigger] unique@[j]).0 as int]) &&
        fine(theory_of(k.tab.decls@),k.e.ar.mv@[unique@[j].1 as int]) by {
        let i=choose|i:int|0<=i<pairs.len() && pairs@[i]==unique@[j];
        let (v,t)=ps[i];let th=theory_of(k.tab.decls@);
        assert(v is Var && type_of(v)==type_of(t));
        holtrace_spec::trace::sound::legal_sane(k.tab.decls@);
        type_same(th,t);holtrace_spec::trace::hol_facts::typing_ok(th,seq![],nameless(t));
    }
    let mut out=Vec::new();
    if !save_pairs(k,&unique,0,&mut out){return None;}
    assert(positions(out@).skip(0) =~= positions(out@));
    assert(sv(k.e.ar.mv@,unique@).skip(0) =~= sv(k.e.ar.mv@,unique@));
    let r=k.infer(Inference::Inst(h,out));
    proof {
        reveal(derived::inst);
    }
    r
}


pub(super) proof fn application_operands_typed(theory:Theory,t:Tm)
    requires fine(theory,t),t is Comb
    ensures fine(theory,*t->Comb_0),fine(theory,*t->Comb_1)
{}

pub(crate) fn mp(k:&mut Kernel,m:Mp,i:u32,h:u32)->(r:Option<u32>)
    requires old(k).wf(),m.valid(&old(k).e.ar),old(k).state().mp==Some(m.value(&old(k).e.ar))
    ensures final(k).recording() == old(k).recording(),
        r is None ==> final(k).limited() || (i<old(k).tab.ths.len() ==> derived::mp(old(k).state(),i as nat,h as nat) is None),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::mp(old(k).state(),i as nat,h as nat)==Some((final(k).state(),id as nat))
{
    hide(derived::mp);hide(derived::inst);hide(derived::cut);hide(machine::infer);hide(machine::kernel);
    if i as usize>=k.tab.ths.len(){return None;}
    let c=conclusion(k,i);
    let (a,b)=match super::plan::implication(&k.e.ar,Some(m.implies),c){Some(ab)=>ab,None=>{reveal(derived::mp);return None;}};
    assert(derived::split_imp(old(k).state(),machine::concl(old(k).state(),i as nat))==
        Some((old(k).state(),(k.e.ar.mv@[a as int],k.e.ar.mv@[b as int]))));
    let mut ps=Vec::new();ps.push((m.p,a));ps.push((m.q,b));
    assert(sv(k.e.ar.mv@,ps@) =~= seq![(k.e.ar.mv@[m.p as int],k.e.ar.mv@[a as int]),
        (k.e.ar.mv@[m.q as int],k.e.ar.mv@[b as int])]);
    assert forall|j:int| 0<=j<ps.len() implies fine(theory_of(k.tab.decls@),k.e.ar.mv@[(#[trigger] ps@[j]).1 as int]) by {
        if j!=0 {assert(j==1);}
    }
    let e=match inst(k,m.thm,&ps){Some(id)=>id,None=>{reveal(derived::mp);return None;}};
    let ghost a1=k.e.ar;
    let e=derive::cut(k,h,e);
    proof {k.e.ar.ext_trans(&a1,&old(k).e.ar);}
    let e=match e{Some(id)=>id,None=>{reveal(derived::mp);return None;}};
    let ghost a2=k.e.ar;
    let r=k.infer(Inference::EqMp(e,i));
    proof {k.e.ar.ext_trans(&a2,&old(k).e.ar);reveal(derived::mp);}
    r
}
}
