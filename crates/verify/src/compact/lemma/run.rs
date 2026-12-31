use super::*;
use super::{arguments,apply,discharge,plan,read,registry::Rule,typing};
use crate::compact::{goals::Goal,input::Input,kernel::Kernel,expression::{self,Proofs}};
use crate::kernel::ops::*;
use crate::proof::lemma::*;
use holtrace_spec::compact::{derived,lemma as model,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{hol_facts::*,refine::*,sound::*,syntax::*};
use vstd::prelude::*;

verus! {

proof fn hypotheses_typed(th:Theory,t:Thm)
    requires sane(th),proved(th,t)
    ensures typing::pending_typed(th,model::premises(t.hyps))
{
    provable_is_typed(th,hyps(t),nameless(t.c));
    assert forall|i:int|0<=i<model::premises(t.hyps).len() implies fine(th,(#[trigger] model::premises(t.hyps)[i]).term) by {
        hs_in(t.hyps,nameless(t.hyps[i]));
        assert(hyps(t).contains(nameless(t.hyps[i])));
    }
}

proof fn premise_indices(a:&Arena,ps:Seq<plan::Pending>,s:machine::State,c:Tm,hs:Seq<Tm>,ants:nat,eq:bool,n:nat)
    requires model::strip(s,c,model::premises(hs),ants,eq) matches Some((_,qs)) && qs==plan::pending(a,ps),ps.len()==n
    ensures forall|i:int|0<=i<ps.len() ==> (#[trigger] ps[i]).index<n
{
    typing::strip_indexed(s,c,model::premises(hs),ants,eq);
    assert forall|i:int|0<=i<ps.len() implies (#[trigger] ps[i]).index<n by {
        assert(plan::pending(a,ps)[i]==ps[i].value(a));
    }
}

struct Plan {vars:Vec<u32>,ps:Vec<plan::Pending>,vs:Values,ants:u32,first:bool,eq:bool}

#[verifier::spinoff_prover]
#[verifier::rlimit(32)]
fn prepare(k:&mut Kernel,p:&mut Proofs,c:&Input,op:u8,count:u32,h:u32,g:Goal,enter:bool)->(out:Option<Plan>)
    requires old(k).wf(),old(p).valid(old(k),c),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e==old(k).e,final(k).tab==old(k).tab,final(p).mp==old(p).mp,final(p).types==old(p).types,
        final(p).macros==old(p).macros,final(p).tables==old(p).tables,
        out is None ==> forall|f:nat,from:holtrace_spec::compact::eval::RunFrom|
            #[trigger] model::use_lemma(old(k).state(),op,count as nat,h as nat,g.value(&old(k).e.ar),enter,from,f) is None,
        out matches Some(r) ==> {
            let s=old(k).state();let a=&old(k).e.ar;let th=theory_of(old(k).tab.decls@);
            let theorem=machine::kernel(s).ths[h as int];let hs=if model::with_hyps(op){theorem.hyps}else{seq![]};
            let st=model::strip(s,theorem.c,model::premises(hs),r.ants as nat,r.eq);
            let pat=st->Some_0.0;let goal=g.value(a);
            &&& final(p).valid(final(k),c) && h<old(k).tab.ths.len() && h<machine::kernel(s).ths.len()
            &&& r.first==model::terms_first(op) && r.eq==model::with_equation(op)
            &&& hs.len()+(if r.eq{1nat}else{0nat})+r.ants==count && st is Some
            &&& (forall|i:int|0<=i<r.ps.len() ==> (#[trigger] r.ps@[i]).index<count)
            &&& r.ps.len()==count && plan::valid_pending(a,r.ps@) && typing::pending_typed(th,plan::pending(a,r.ps@)) && plan::pending(a,r.ps@)==st->Some_0.1
            &&& final(k).state()==(if enter{model::entry(s,op,count as nat,h as nat,pat,goal)}else{s})
            &&& r.vs.valid(a) && typing::typed(th,r.vs.view(a))
            &&& (match model::parts(pat,goal) {
                Some((t,u))=>model::capture(nameless(t),model::Subject{term:u,form:false},Set::empty(),Map::empty()),
                None=>Some(Map::empty())})==Some(r.vs.view(a))
            &&& path::variables_only(a,r.vars@) && terms(a,r.vars@)==model::variables_of(theorem.hyps,model::variables(nameless(theorem.c),seq![]))
        }
{
    hide(model::use_lemma);hide(machine::records);hide(model::strip);hide(model::capture);
    let ghost a0=k.e.ar;let ghost s=k.state();let ghost th=theory_of(k.tab.decls@);
    let ghost g0=g.value(&a0);
    if h as usize >= k.tab.ths.len() {
        proof { refused_header(s, op, count as nat, h as nat, g0, enter); }
        return None;
    }
    let eq=matches!(op,b'{'|b'}'|b'['|b']');
    let retain=matches!(op,b'i'|b'k'|b'{'|b'[');
    let first=matches!(op,b'k'|b'l'|b'['|b']');
    let conclusion=expression::conclusion(k,h);
    let ghost theorem=machine::kernel(s).ths[h as int];
    let hs=&k.tab.ths[h as usize].hyps;
    let mut ps=if retain{plan::hypotheses(&k.e.ar,hs)}else{Vec::new()};
    let ghost hyps=if retain{theorem.hyps}else{seq![]};
    proof {
        assert(k.tab.ths@[h as int].v(&k.e.ar) == theorem);
        assert(ps.len() == hyps.len());
    }
    let n=count as usize;
    if ps.len()>n || (eq && ps.len()==n) {
        proof { refused_header(s, op, count as nat, h as nat, g0, enter); }
        return None;
    }
    let ants=(n-ps.len()-if eq{1}else{0}) as u32;
    let ghost before=plan::pending(&k.e.ar,ps@);
    proof {
        legal_sane(k.tab.decls@);
        hypotheses_typed(th,theorem);
        assert(before =~= model::premises(hyps));
    }
    let head=match p.mp{Some(m)=>Some(m.implies),None=>None};
    let pattern = match plan::strip(&k.e.ar,head,conclusion,&mut ps,ants,eq,Ghost(s)) {
        Some(id) => id,
        None => {
            proof { refused_header(s, op, count as nat, h as nat, g0, enter); }
            return None;
        },
    };
    let ghost pat=k.e.ar.mv@[pattern as int];let ghost pending=plan::pending(&k.e.ar,ps@);
    proof {
        typing::strip_typed(th,s,theorem.c,before,ants as nat,eq);
        premise_indices(&k.e.ar,ps@,s,theorem.c,hyps,ants as nat,eq,count as nat);
    }
    if enter{
        p.rules.enter(&k.e.ar,Rule{op,count,lemma:h},pattern,g);
        proof{k.model=Ghost(machine::State{rules:p.rules.view(&k.e.ar),..s});}
    }
    let ghost entered=k.state();
    let mut vs=Values::new();
    if let Some((pt,subject))=plan::parts(&k.e.ar,pattern,g) {
        assert(fine(th,k.e.ar.mv@[subject as int])) by {match g { _=>{} } }
        if !read::initial_capture(&k.e.ar,pt,capture::Subject{term:subject,form:false},&mut vs,Ghost(th)) {
            proof { refused_header(s, op, count as nat, h as nat, g0, enter); }
            return None;
        }
    }
    let ghost initial=vs.view(&k.e.ar);
    let vars=arguments::variables(k,h);
    Some(Plan{vars,ps,vs,ants,first,eq})
}

#[verifier::spinoff_prover]
fn finish(k:&mut Kernel,h:u32,m:Option<apply::Mp>,vars:&Vec<u32>,vs:&Values,ants:u32,done:&discharge::Done,eq:bool)->(out:Option<u32>)
    requires old(k).wf(),h<old(k).tab.ths.len(),path::variables_only(&old(k).e.ar,vars@),
        vs.valid(&old(k).e.ar),typing::typed(theory_of(old(k).tab.decls@),vs.view(&old(k).e.ar)),
        match m {Some(m)=>m.valid(&old(k).e.ar) && old(k).state().mp==Some(m.value(&old(k).e.ar)),None=>old(k).state().mp is None}
    ensures final(k).recording() == old(k).recording(),
        out is None ==> final(k).limited() || ({
            let s=old(k).state();let a=&old(k).e.ar;let v=terms(a,vars@);let vals=vs.view(a);
            let opened=model::open_antecedents(s,h as nat,ants as nat);let sub=derived::inst(opened->Some_0.0,opened->Some_0.1,model::pairs(v,vals));
            opened is None || sub is None || model::discharge(sub->Some_0.0,sub->Some_0.1,discharge::proofs(done@),0,done.len() as nat,eq) is None
        }),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        out matches Some(id) ==> {
            let s=old(k).state();let a=&old(k).e.ar;let v=terms(a,vars@);let vals=vs.view(a);
            let opened=model::open_antecedents(s,h as nat,ants as nat);let sub=derived::inst(opened->Some_0.0,opened->Some_0.1,model::pairs(v,vals));
            &&& old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len()
            &&& final(k).state()==(machine::State{history:final(k).state().history,..s})
            &&& opened is Some && sub is Some
            &&& model::discharge(sub->Some_0.0,sub->Some_0.1,discharge::proofs(done@),0,done.len() as nat,eq)==Some((final(k).state(),id as nat))
        }
{
    hide(derived::inst);hide(model::open_antecedents);hide(model::discharge);hide(machine::records);hide(machine::kernel);
    let ghost stage3=*k;let ghost a0=k.e.ar;let ghost th=theory_of(k.tab.decls@);
    let ghost v=terms(&k.e.ar,vars@);let ghost vals=vs.view(&k.e.ar);
    let mut replacements=Vec::new();
    arguments::pairs(&k.e.ar,vars,vs,0,&mut replacements);
    let ghost source=sv(k.e.ar.mv@,replacements@);
    proof {
        assert(terms(&k.e.ar,vars@) =~= v);
        assert(terms(&k.e.ar,vars@).skip(0) =~= v);
        assert(source =~= model::pairs(v,vals));
        typing::typed_pairs(th,v,vals);
    }
    let h1=discharge::open(k,m,h,ants);
    proof{k.e.ar.ext_trans(&stage3.e.ar,&a0);}
    let h1=match h1{Some(id)=>id,None=>return None};
    let ghost stage4=*k;
    assert(apply::well_typed_pairs(&k.e.ar,replacements@,th)) by {
        assert forall|i:int|0<=i<replacements.len() implies {
            let u=#[trigger] replacements@[i];fine(th,k.e.ar.mv@[u.0 as int]) && fine(th,k.e.ar.mv@[u.1 as int])
        } by {assert(sv(stage3.e.ar.mv@,replacements@)[i]==model::pairs(v,vals)[i]);}
    }
    assert(sv(k.e.ar.mv@,replacements@) =~= source);
    let h2=apply::inst(k,h1,&replacements);
    proof{k.e.ar.ext_trans(&stage4.e.ar,&a0);}
    let h2=match h2{Some(id)=>id,None=>return None};
    let ghost stage5=*k;
    let h3=discharge::discharge(k,h2,done,0,eq);
    proof{k.e.ar.ext_trans(&stage5.e.ar,&a0);}
    let h3=match h3{Some(id)=>id,None=>return None};
    Some(h3)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(32)]
pub(crate) fn use_lemma(k:&mut Kernel,p:&mut Proofs,c:&mut Input,op:u8,count:u32,h:u32,g:Goal,enter:bool)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        out.0 is None ==> final(k).limited() || forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] model::use_lemma(old(k).state(),op,count as nat,h as nat,g.value(&old(k).e.ar),enter,expression::from_child(q),f) is None,
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] model::use_lemma(old(k).state(),op,count as nat,h as nat,g.value(&old(k).e.ar),enter,expression::from_child(q),f)
                ==Some((final(k).state(),id as nat))
    decreases old(c).remaining(&old(p).macros.rows), 5nat
{
    hide(model::use_lemma);hide(model::explicit);hide(model::read_premises);hide(model::open_antecedents);hide(model::discharge);
    hide(derived::inst);hide(machine::records);hide(model::strip);hide(model::capture);
    hide(Kernel::wf);hide(Proofs::tables_valid);hide(theory_of);hide(machine::kernel);
    let ghost a0=k.e.ar;let ghost s=k.state();
    let Plan{vars,mut ps,mut vs,ants,first,eq}=match prepare(k,p,c,op,count,h,g,enter){Some(plan)=>plan,None=>return(None,Ghost(0nat))};
    let ghost entered=k.state();let ghost initial=vs.view(&k.e.ar);let ghost pending=plan::pending(&k.e.ar,ps@);
    let ghost g0=g.value(&a0);let ghost v=terms(&k.e.ar,vars@);assert(v.skip(0) =~= v);
    let ghost mut one=0nat;
    if first{
        let (ok,Ghost(w))=arguments::explicit(k,p,c,&vars,0,&mut vs);
        if !ok{proof {if !k.limited(){
        assert forall|f:nat,q:nat| w<=f && w<=q implies
            #[trigger] model::use_lemma(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f) is None by {
            assert(model::explicit(entered,v,initial,f) is None);
            refused(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f,ants as nat,first,eq,v,initial,entered,pending,
                entered,initial,entered,initial,Map::empty(),entered,initial,0);
        }
    }}
        return(None,Ghost(w));}
        proof{one=w;}
    }
    let ghost stage1=*k;let ghost v1=vs.view(&k.e.ar);
    let mut done=discharge::done(ps.len());
    proof{read::extend_pending(&a0,&k.e.ar,ps@);}
    let (ok,Ghost(two))=read::premises(k,p,c,&mut ps,&mut vs,&mut done);
    proof{k.e.ar.ext_trans(&stage1.e.ar,&a0);}
    if !ok{proof {if !k.limited(){
        assert forall|f:nat,q:nat| one+two<=f && one+two<=q implies
            #[trigger] model::use_lemma(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f) is None by {
            if first{assert(model::explicit(entered,v,initial,f)==Some((stage1.state(),v1)));}
            assert(model::read_premises(stage1.state(),pending,v1,Map::empty(),expression::from_child(q),f) is None);
            refused(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f,ants as nat,first,eq,v,initial,entered,pending,
                stage1.state(),v1,entered,initial,Map::empty(),entered,initial,1);
        }
    }}
        return(None,Ghost(one+two));}
    let ghost stage2=*k;let ghost v2=vs.view(&k.e.ar);let ghost measures=discharge::proofs(done@);
    assert(terms(&k.e.ar,vars@) =~= v);
    let (ok,Ghost(three))=arguments::explicit(k,p,c,&vars,0,&mut vs);
    proof{k.e.ar.ext_trans(&stage2.e.ar,&a0);}
    if !ok{proof {if !k.limited(){
        assert forall|f:nat,q:nat| one+two+three<=f && one+two+three<=q implies
            #[trigger] model::use_lemma(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f) is None by {
            if first{assert(model::explicit(entered,v,initial,f)==Some((stage1.state(),v1)));}
            assert(model::read_premises(stage1.state(),pending,v1,Map::empty(),expression::from_child(q),f)==Some((stage2.state(),(v2,measures))));
            assert(model::explicit(stage2.state(),v,v2,f) is None);
            refused(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f,ants as nat,first,eq,v,initial,entered,pending,
                stage1.state(),v1,stage2.state(),v2,measures,entered,initial,2);
        }
    }}
        return(None,Ghost(one+two+three));}
    let ghost stage3=*k;let ghost vals=vs.view(&k.e.ar);
    assert(match p.mp {Some(m)=>m.valid(&k.e.ar) && k.state().mp==Some(m.value(&k.e.ar)),None=>k.state().mp is None}) by {
        reveal(Proofs::tables_valid);
    }
    assert(terms(&stage3.e.ar,vars@) =~= v);
    assert(done.len()==count);
    let h3=finish(k,h,p.mp,&vars,&vs,ants,&done,eq);
    proof{k.e.ar.ext_trans(&stage3.e.ar,&a0);}
    let h3=match h3{Some(id)=>id,None=>{proof {if !k.limited(){
        assert forall|f:nat,q:nat| one+two+three<=f && one+two+three<=q implies
            #[trigger] model::use_lemma(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f) is None by {
            if first{assert(model::explicit(entered,v,initial,f)==Some((stage1.state(),v1)));}
            assert(model::read_premises(stage1.state(),pending,v1,Map::empty(),expression::from_child(q),f)==Some((stage2.state(),(v2,measures))));
            assert(model::explicit(stage2.state(),v,v2,f)==Some((stage3.state(),vals)));
            refused(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f,ants as nat,first,eq,v,initial,entered,pending,
                stage1.state(),v1,stage2.state(),v2,measures,stage3.state(),vals,3);
        }
    }}
        return(None,Ghost(one+two+three));}};
    proof{read::history_frame(p,k,c,&stage3);}
    assert forall|f:nat,q:nat| one+two+three<=f && one+two+three<=q implies
        #[trigger] model::use_lemma(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f)==Some((k.state(),h3 as nat)) by {
        if first{assert(model::explicit(entered,v,initial,f)==Some((stage1.state(),v1)));}
        assert(model::read_premises(stage1.state(),pending,v1,Map::empty(),expression::from_child(q),f)
            ==Some((stage2.state(),(v2,measures))));
        assert(model::explicit(stage2.state(),v,v2,f)==Some((stage3.state(),vals)));
        result(s,op,count as nat,h as nat,g0,enter,expression::from_child(q),f,ants as nat,first,eq,v,initial,entered,pending,
            stage1.state(),v1,stage2.state(),v2,measures,stage3.state(),vals,k.state(),h3 as nat);
    }
    (Some(h3),Ghost(one+two+three))
}

}
