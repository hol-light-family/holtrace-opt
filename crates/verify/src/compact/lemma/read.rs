use super::*;
use super::{capture::*,discharge::*,plan::*,typing::*};
use crate::compact::{goals::Goal,input::Input,kernel::Kernel,expression::{self,Proofs}};
use holtrace_spec::compact::{lemma as model,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{refine::*,sound::*,hol_facts::*};
use vstd::prelude::*;

verus! {

pub(super) proof fn arena_frame(p:&Proofs,k:&Kernel,c:&Input,b:&Kernel)
    requires p.valid(b,c),k.tab==b.tab,k.state()==b.state(),k.e.ar.ext(&b.e.ar)
    ensures p.valid(k,c)
{
    p.rules.extend(&b.e.ar,&k.e.ar);
    crate::compact::terms::extends(&k.e.ar,&b.e.ar,&p.tables,b.state());
}

pub(super) proof fn history_frame(p:&Proofs,k:&Kernel,c:&Input,b:&Kernel)
    requires p.valid(b,c),k.tab.decls@==b.tab.decls@,b.tab.ths.len()<=k.tab.ths.len(),
        k.state()==(machine::State{history:k.state().history,..b.state()}),k.e.ar.ext(&b.e.ar)
    ensures p.valid(k,c)
{
    p.rules.extend(&b.e.ar,&k.e.ar);
    crate::compact::terms::extends(&k.e.ar,&b.e.ar,&p.tables,b.state());
}

pub(super) proof fn extend_pending(a:&Arena,b:&Arena,ps:Seq<Pending>)
    requires b.ext(a),valid_pending(a,ps)
    ensures valid_pending(b,ps),pending(a,ps)==pending(b,ps)
{
    assert(pending(a,ps) =~= pending(b,ps)) by {
        assert forall|i:int| 0<=i<ps.len() implies (#[trigger] ps[i]).value(a)==ps[i].value(b) by {}
    }
}

pub(super) fn initial_capture(a:&Arena,pat:u32,t:Subject,vs:&mut Values,Ghost(th):Ghost<Theory>)->(ok:bool)
    requires a.wf(),pat<a.mv@.len(),t.term<a.mv@.len(),old(vs).valid(a),sane(th),fine(th,t.value(a).term),typed(th,old(vs).view(a))
    ensures !ok ==> model::capture(nameless(a.mv@[pat as int]),t.value(a),Set::empty(),old(vs).view(a)) is None,
        final(vs).valid(a),ok ==> typed(th,final(vs).view(a)) &&
        model::capture(nameless(a.mv@[pat as int]),t.value(a),Set::empty(),old(vs).view(a))==Some(final(vs).view(a))
{
    let mut env=Vec::new();let mut bound=Vec::new();
    assert(terms(a,env@) =~= Seq::<Tm>::empty());assert(terms(a,bound@) =~= Seq::<Tm>::empty());
    assert(terms(a,bound@).to_set() =~= Set::<Tm>::empty()) by {terms(a,bound@).to_set_ensures();}
    let ok=capture(a,pat,t,&mut env,&mut bound,vs);
    proof{capture_typed(th,nameless(a.mv@[pat as int]),t.value(a),Set::empty(),old(vs).view(a));}
    ok
}

#[verifier::spinoff_prover]
pub(super) fn premises(k:&mut Kernel,p:&mut Proofs,c:&mut Input,ps:&mut Vec<Pending>,vs:&mut Values,ds:&mut Done)->(out:(bool,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),old(vs).valid(&old(k).e.ar),
        (forall|i:int|0<=i<old(ps).len() ==> (#[trigger] old(ps)@[i]).index<old(ds).len()),
        valid_pending(&old(k).e.ar,old(ps)@),pending_typed(theory_of(old(k).tab.decls@),pending(&old(k).e.ar,old(ps)@)),
        typed(theory_of(old(k).tab.decls@),old(vs).view(&old(k).e.ar))
    ensures out.0 ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        !out.0 ==> final(k).limited() || forall|f:nat,q:nat|out.1@<=f && out.1@<=q ==>
            #[trigger] model::read_premises(old(k).state(),pending(&old(k).e.ar,old(ps)@),old(vs).view(&old(k).e.ar),proofs(old(ds)@),expression::from_child(q),f) is None,
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,final(ds).len()==old(ds).len(),
        out.0 ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).valid(final(k),final(c)) && final(p).tables.scope@==old(p).tables.scope@ &&
            final(vs).valid(&final(k).e.ar) && typed(theory_of(final(k).tab.decls@),final(vs).view(&final(k).e.ar)) &&
            forall|f:nat,q:nat|out.1@<=f && out.1@<=q ==>
            #[trigger] model::read_premises(old(k).state(),pending(&old(k).e.ar,old(ps)@),old(vs).view(&old(k).e.ar),proofs(old(ds)@),expression::from_child(q),f)
                ==Some((final(k).state(),(final(vs).view(&final(k).e.ar),proofs(final(ds)@))))
    decreases old(c).remaining(&old(p).macros.rows), 4nat
{
    hide(model::read_premises);hide(model::premise);hide(machine::kernel);hide(machine::records);
    if ps.len()==0{reveal(model::read_premises);return(true,Ghost(0nat));}
    let ghost start=*k;let ghost rows=pending(&k.e.ar,ps@);let ghost vals=vs.view(&k.e.ar);
    let ghost th=theory_of(k.tab.decls@);let ghost initial=proofs(ds@);
    let i=next(&k.e.ar,ps,vs);
    if i>=ps.len(){reveal(model::read_premises);return(false,Ghost(0nat));}
    let x=ps[i];
    let ghost ax=x.value(&k.e.ar);
    assert(rows[i as int]==ax);assert(fine(th,ax.term));
    let g=goal(&mut k.e,x,vs);
    proof{k.tables_ext(&start.e.ar);arena_frame(p,k,c,&start);vs.extend(&start.e.ar,&k.e.ar);}
    let g=match g{Some(g)=>g,None=>return(false,Ghost(0nat))};
    proof {
        legal_sane(k.tab.decls@);goal_typed(th,ax,vals);
        assert(g.fine(&k.e.ar,th)) by {match g { _=>{} } }
    }
    let ghost before=k.e.ar;
    let (sub,Ghost(w1))=expression::read_lemma::premise(k,p,c,g,x.hypothesis);
    proof{k.e.ar.ext_trans(&before,&start.e.ar);}
    let (t,form,h)=match sub{Some(z)=>z,None=>{
        proof{if !k.limited(){
            assert forall|f:nat,q:nat|w1<=f && w1<=q implies #[trigger] model::read_premises(start.state(),rows,vals,initial,expression::from_child(q),f) is None by {
                assert(model::premise(start.state(),model::premise_goal(ax,vals),x.hypothesis,expression::from_child(q),f) is None);
                reveal(model::read_premises);
            }
        }}
        return(false,Ghost(w1));
    }};
    let ghost mid=*k;
    proof{vs.extend(&start.e.ar,&k.e.ar);extend_pending(&start.e.ar,&k.e.ar,ps@);}
    let subject=Subject{term:t,form};
    if !initial_capture(&k.e.ar,x.term,subject,vs,Ghost(th)){
        assert forall|f:nat,q:nat|w1<=f && w1<=q implies #[trigger] model::read_premises(start.state(),rows,vals,initial,expression::from_child(q),f) is None by {
            assert(model::premise(start.state(),model::premise_goal(ax,vals),x.hypothesis,expression::from_child(q),f)==Some((mid.state(),(subject.value(&mid.e.ar),match h{Some(id)=>Some(id as nat),None=>None}))));
            reveal(model::read_premises);
        }
        return(false,Ghost(w1));
    }
    let ghost captured=vs.view(&k.e.ar);
    record(ds,x.index,h);let ghost done=proofs(ds@);
    ps.remove(i);
    assert(pending(&k.e.ar,ps@) =~= rows.remove(i as int));
    assert(pending_typed(th,pending(&k.e.ar,ps@))) by {
        assert forall|j:int|0<=j<ps.len() implies fine(th,(#[trigger] pending(&k.e.ar,ps@)[j]).term) by {
            if j<i{assert(pending(&k.e.ar,ps@)[j]==rows[j]);}else{assert(pending(&k.e.ar,ps@)[j]==rows[j+1]);}
        }
    }
    assert forall|j:int|0<=j<ps.len() implies (#[trigger] ps@[j]).index<ds.len() by {
        if j<i{assert(ps@[j]==old(ps)@[j]);}else{assert(ps@[j]==old(ps)@[j+1]);}
    }
    let (ok,Ghost(w2))=premises(k,p,c,ps,vs,ds);
    proof{k.e.ar.ext_trans(&mid.e.ar,&start.e.ar);}
    if ok {
        assert forall|f:nat,q:nat| w1+w2<=f && w1+w2<=q implies
            #[trigger] model::read_premises(start.state(),rows,vals,initial,expression::from_child(q),f)==Some((k.state(),(vs.view(&k.e.ar),proofs(ds@)))) by {
            assert(model::premise(start.state(),model::premise_goal(ax,vals),x.hypothesis,expression::from_child(q),f)==
                Some((mid.state(),(subject.value(&mid.e.ar),match h{Some(id)=>Some(id as nat),None=>None}))));
            assert(model::read_premises(mid.state(),rows.remove(i as int),captured,done,expression::from_child(q),f)
                ==Some((k.state(),(vs.view(&k.e.ar),proofs(ds@)))));
            reveal(model::read_premises);
        }
    }
    proof{if !ok && !k.limited() {
        assert forall|f:nat,q:nat|w1+w2<=f && w1+w2<=q implies #[trigger] model::read_premises(start.state(),rows,vals,initial,expression::from_child(q),f) is None by {
            assert(model::premise(start.state(),model::premise_goal(ax,vals),x.hypothesis,expression::from_child(q),f)==
                Some((mid.state(),(subject.value(&mid.e.ar),match h{Some(id)=>Some(id as nat),None=>None}))));
            assert(model::read_premises(mid.state(),rows.remove(i as int),captured,done,expression::from_child(q),f) is None);
            reveal(model::read_premises);
        }
    }}
    (ok,Ghost(w1+w2))
}
}
