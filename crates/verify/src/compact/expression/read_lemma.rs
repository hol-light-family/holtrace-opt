use super::*;
use vstd::prelude::*;

verus! {
#[verifier::spinoff_prover]
pub(crate) fn read_lemma(k:&mut Kernel,p:&mut Proofs,c:&mut Input)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==> #[trigger]
            family_model::read_lemma(old(k).state(),from_child(q),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] family_model::read_lemma(old(k).state(),from_child(q),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 0nat
{
    hide(family_model::read_lemma);hide(eval::expression);hide(eval::from_symbol);hide(family_model::family);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let ghost a0=k.e.ar;
    let (x,Ghost(w))=c.next(&mut p.macros);
    let x=match x{Some(x)=>x,None=>{
        assert forall|f:nat,q:nat| !k.limited() && 0<=f && 0<=q implies #[trigger] family_model::read_lemma(s,from_child(q),f) is None by {
            assert(machine::read(s,f) is None);
            reveal(family_model::read_lemma);
        }
        return(None,Ghost(0));
    }};
    change_cursor(k,c);let ghost mid=k.state();
    assert forall|f:nat| w<=f implies #[trigger] machine::read(s,f)==Some((mid,x.value())) by{cursor::next_stable(s.macros,s.input,w,f);}
    if x.op==b'?'{
        let frame=match c.leave(&p.macros.rows){Some(b)=>b,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+1<=f && w+1<=q implies #[trigger] family_model::read_lemma(s,from_child(q),f) is None by {
            assert(machine::read(s,f)==Some((mid,x.value())));
            reveal(family_model::read_lemma);
        }
        return(None,Ghost(w+1));
    }};
        change_cursor(k,c);let ghost caller=k.state();
        let (r,Ghost(w2))=read_lemma(k,p,c);
        let r=match r{Some(i)=>i,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+w2+1<=f && w+w2+1<=q implies #[trigger] family_model::read_lemma(s,from_child(q),f) is None by {
            assert(family_model::read_lemma(caller,from_child(q),(f-1) as nat) is None);
            reveal(family_model::read_lemma);
        }
        return(None,Ghost(w+w2+1));
    }};
        let ghost child=k.state();
        c.restore(&p.macros.rows,frame);
        change_cursor(k,c);
        assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
            family_model::read_lemma(s,from_child(q),f)==Some((k.state(),r as nat)) by {
            cursor::next_stable(s.macros,s.input,w,f);
            assert(machine::read(s,f)==Some((mid,x.value())));
            assert(family_model::read_lemma(caller,from_child(q),(f-1) as nat)==Some((child,r as nat)));
            reveal(family_model::read_lemma);
        }
        return (Some(r),Ghost(w+w2+1));
    }
    let (r,Ghost(w2))=from_symbol(k,p,c,x,Goal::Any);
    let r=match r{Some(i)=>i,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+w2+1<=f && w+w2+1<=q implies #[trigger] family_model::read_lemma(s,from_child(q),f) is None by {
            assert(eval::from_symbol(mid,x.value(),model::Goal::Any,family(),find_rule(),q) is None);
            reveal(family_model::read_lemma);
        }
        return(None,Ghost(w+w2+1));
    }};
    assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
        family_model::read_lemma(s,from_child(q),f)==Some((k.state(),r as nat)) by {
        cursor::next_stable(s.macros,s.input,w,f);
        assert(machine::read(s,f)==Some((mid,x.value())));
        assert(eval::from_symbol(mid,x.value(),model::Goal::Any,family(),find_rule(),q)==Some((k.state(),r as nat)));
        reveal(family_model::read_lemma);
    }
    (Some(r),Ghost(w+w2+1))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(36)]
pub(crate) fn premise(k:&mut Kernel,p:&mut Proofs,c:&mut Input,g:Goal,hyp:bool)->(out:(Option<(u32,bool,Option<u32>)>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==> #[trigger]
            family_model::premise(old(k).state(),g.value(&old(k).e.ar),hyp,from_child(q),f) is None,
        out.0 matches Some((t,form,h)) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && (h matches Some(id) ==> id<final(k).tab.ths.len())
            && t<final(k).e.ar.mv@.len() && fine(theory_of(final(k).tab.decls@),final(k).e.ar.mv@[t as int]) && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] family_model::premise(old(k).state(),g.value(&old(k).e.ar),hyp,from_child(q),f)==Some((final(k).state(),
                (family_model::Subject{term:final(k).e.ar.mv@[t as int],form},(match h{Some(i)=>Some(i as nat),None=>None}))))
    decreases old(c).remaining(&old(p).macros.rows), 0nat
{
    hide(family_model::premise);hide(eval::from_symbol);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let ghost a0=k.e.ar;
    let (x,Ghost(w))=c.next(&mut p.macros);
    let x=match x{Some(x)=>x,None=>{
        assert forall|f:nat,q:nat| !k.limited() && 0<=f && 0<=q implies #[trigger] family_model::premise(s,g.value(&a0),hyp,from_child(q),f) is None by {
            assert(machine::read(s,f) is None);
            reveal(family_model::premise);
        }
        return(None,Ghost(0));
    }};
    change_cursor(k,c);let ghost mid=k.state();
    assert forall|f:nat| w<=f implies #[trigger] machine::read(s,f)==Some((mid,x.value())) by{cursor::next_stable(s.macros,s.input,w,f);}
    if x.op==b'?'{
        let frame=match c.leave(&p.macros.rows){Some(b)=>b,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+1<=f && w+1<=q implies #[trigger] family_model::premise(s,g.value(&a0),hyp,from_child(q),f) is None by {
            assert(machine::read(s,f)==Some((mid,x.value())));
            reveal(family_model::premise);
        }
        return(None,Ghost(w+1));
    }};
        change_cursor(k,c);let ghost caller=k.state();
        let (v,Ghost(w2))=premise(k,p,c,g,hyp);
        let (t,form,h)=match v{Some(v)=>v,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+w2+1<=f && w+w2+1<=q implies #[trigger] family_model::premise(s,g.value(&a0),hyp,from_child(q),f) is None by {
            assert(family_model::premise(caller,g.value(&a0),hyp,from_child(q),(f-1) as nat) is None);
            reveal(family_model::premise);
        }
        return(None,Ghost(w+w2+1));
    }};
        let ghost child=k.state();
        c.restore(&p.macros.rows,frame);
        change_cursor(k,c);
        assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
            family_model::premise(s,g.value(&a0),hyp,from_child(q),f)==Some((k.state(),(family_model::Subject{term:k.e.ar.mv@[t as int],form},(match h{Some(i)=>Some(i as nat),None=>None})))) by {
            cursor::next_stable(s.macros,s.input,w,f);
            assert(machine::read(s,f)==Some((mid,x.value())));
            assert(family_model::premise(caller,g.value(&a0),hyp,from_child(q),(f-1) as nat)==Some((child,(family_model::Subject{term:k.e.ar.mv@[t as int],form},(match h{Some(i)=>Some(i as nat),None=>None})))));
            reveal(family_model::premise);
        }
        return (Some((t,form,h)),Ghost(w+w2+1));
    }
    premise_symbol(k,p,c,x,g,hyp,Ghost(s),Ghost(w))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(16)]
fn premise_symbol(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal,hyp:bool,Ghost(s):Ghost<machine::State>,Ghost(w):Ghost<nat>)->(out:(Option<(u32,bool,Option<u32>)>,Ghost<nat>))
    requires x.op!=b'?',cursor::next(s.macros,s.input,w)==Some((x.value(),old(k).state().input)),
        old(k).state()==(machine::State{input:old(k).state().input,..s}),old(k).wf(),old(p).valid(old(k),old(c)),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==> #[trigger]
            family_model::premise(s,g.value(&old(k).e.ar),hyp,from_child(q),f) is None,
        out.0 matches Some((t,form,h)) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && (h matches Some(id) ==> id<final(k).tab.ths.len())
            && t<final(k).e.ar.mv@.len() && fine(theory_of(final(k).tab.decls@),final(k).e.ar.mv@[t as int]) && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] family_model::premise(s,g.value(&old(k).e.ar),hyp,from_child(q),f)==Some((final(k).state(),
                (family_model::Subject{term:final(k).e.ar.mv@[t as int],form},(match h{Some(i)=>Some(i as nat),None=>None}))))
    decreases old(c).remaining(&old(p).macros.rows), 13nat
{
    hide(family_model::premise);hide(eval::from_symbol);hide(machine::kernel);hide(machine::records);
    let ghost a0=k.e.ar;let ghost mid=k.state();
    assert forall|f:nat| w<=f implies #[trigger] machine::read(s,f)==Some((mid,x.value())) by{cursor::next_stable(s.macros,s.input,w,f);}
    if hyp && x.op==b'u'{
        let (t,Ghost(w2))=match g{
            Goal::Form(i)|Goal::Whole(i)=>(Some(i),Ghost(0nat)),
            _=>super::operands::one(k,p,c,false),
        };
        let t=match t{Some(t)=>t,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+w2+1<=f && w+w2+1<=q implies #[trigger] family_model::premise(s,g.value(&old(k).e.ar),hyp,from_child(q),f) is None by {
            assert(holtrace_spec::compact::terms::term(mid,f) is None);
            reveal(family_model::premise);
        }
        return(None,Ghost(w+w2+1));
    }};
        let form=matches!(g,Goal::Form(_));
        assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
            family_model::premise(s,g.value(&old(k).e.ar),hyp,from_child(q),f)==Some((k.state(),(family_model::Subject{term:k.e.ar.mv@[t as int],form},None))) by{
            cursor::next_stable(s.macros,s.input,w,f);
            assert(machine::read(s,f)==Some((mid,x.value())));
            match g { Goal::Form(_)|Goal::Whole(_)=>{},_=>{
                assert(holtrace_spec::compact::terms::term(mid,f)==Some((k.state(),k.e.ar.mv@[t as int])));
            } }
            reveal(family_model::premise);
        }
        return (Some((t,form,None)),Ghost(w+w2+1));
    }
    let (r,Ghost(w2))=from_symbol(k,p,c,x,g);
    let r=match r{Some(i)=>i,None=>{
        assert forall|f:nat,q:nat| !k.limited() && w+w2+1<=f && w+w2+1<=q implies #[trigger] family_model::premise(s,g.value(&old(k).e.ar),hyp,from_child(q),f) is None by {
            assert(eval::from_symbol(mid,x.value(),g.value(&a0),family(),find_rule(),q) is None);
            reveal(family_model::premise);
        }
        return(None,Ghost(w+w2+1));
    }};
    let t=conclusion(k,r);
    assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
        family_model::premise(s,g.value(&old(k).e.ar),hyp,from_child(q),f)==Some((k.state(),(family_model::Subject{term:k.e.ar.mv@[t as int],form:false},Some(r as nat)))) by{
        cursor::next_stable(s.macros,s.input,w,f);
        assert(machine::read(s,f)==Some((mid,x.value())));
        assert(eval::from_symbol(mid,x.value(),g.value(&a0),family(),find_rule(),q)==Some((k.state(),r as nat)));
        reveal(family_model::premise);
    }
    (Some((t,false,Some(r))),Ghost(w+w2+1))
}

}
