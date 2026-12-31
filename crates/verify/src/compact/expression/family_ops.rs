use super::*;
use super::read_lemma::read_lemma;

verus! {

pub(super) fn is_family(op:u8)->(r:bool)
    ensures r==eval::family_op(op)
{ matches!(op,b'i'|b'j'|b'k'|b'l'|b'{'|b'}'|b'['|b']') }

#[verifier::spinoff_prover]
fn call(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal,register:bool)
    ->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),eval::family_op(x.op),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        out.0 is None ==> final(k).limited() || forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] family_model::family(old(k).state(),x.op,x.number as nat,g.value(&old(k).e.ar),register,run_child(q),from_child(q),f) is None,
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] family_model::family(old(k).state(),x.op,x.number as nat,g.value(&old(k).e.ar),register,run_child(q),from_child(q),f)
                ==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 7nat
{
    hide(family_model::family);hide(family_model::use_lemma);hide(family_model::read_lemma);hide(eval::from_symbol);
    let ghost s=k.state();let ghost a0=k.e.ar;
    let (h,Ghost(w1))=read_lemma(k,p,c);
    let h=match h{Some(i)=>i,None=>{
        proof { if !k.limited() {
            assert forall|f:nat,q:nat| w1<=f && w1<=q implies
                #[trigger] family_model::family(s,x.op,x.number as nat,g.value(&a0),register,run_child(q),from_child(q),f) is None by {
                assert(family_model::read_lemma(s,from_child(q),f) is None);reveal(family_model::family);
            }
        }}
        return(None,Ghost(w1));
    }};
    let ghost mid=k.state();let ghost a1=k.e.ar;
    let (r,Ghost(w2))=super::super::lemma::run::use_lemma(k,p,c,x.op,x.number,h,g,register);
    proof{k.e.ar.ext_trans(&a1,&a0);}
    let r=match r{Some(i)=>i,None=>{
        proof { if !k.limited() {
            assert forall|f:nat,q:nat| w1+w2<=f && w1+w2<=q implies
                #[trigger] family_model::family(s,x.op,x.number as nat,g.value(&a0),register,run_child(q),from_child(q),f) is None by {
                assert(family_model::read_lemma(s,from_child(q),f)==Some((mid,h as nat)));
                assert(family_model::use_lemma(mid,x.op,x.number as nat,h as nat,g.value(&a1),register,from_child(q),f) is None);reveal(family_model::family);
            }
        }}
        return(None,Ghost(w1+w2));
    }};
    assert forall|f:nat,q:nat| w1+w2<=f && w1+w2<=q implies
        #[trigger] family_model::family(s,x.op,x.number as nat,g.value(&a0),register,run_child(q),from_child(q),f)==Some((k.state(),r as nat)) by {
        assert(family_model::read_lemma(s,from_child(q),f)==Some((mid,h as nat)));
        assert(family_model::use_lemma(mid,x.op,x.number as nat,h as nat,g.value(&a1),register,from_child(q),f)==Some((k.state(),r as nat)));
        reveal(family_model::family);
    }
    (Some(r),Ghost(w1+w2))
}

#[verifier::spinoff_prover]
fn enter(k:&mut Kernel,p:&mut Proofs,c:&mut Input,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        out.0 is None ==> final(k).limited() || forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] eval::enter(old(k).state(),g.value(&old(k).e.ar),run_child(q),from_child(q),family(),f) is None,
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat,q:nat| out.1@<=f && out.1@<=q ==>
            #[trigger] eval::enter(old(k).state(),g.value(&old(k).e.ar),run_child(q),from_child(q),family(),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 7nat
{
    hide(eval::enter);hide(eval::expression);hide(eval::from_symbol);hide(family_model::family);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let ghost a0=k.e.ar;
    let (x,Ghost(w))=c.next(&mut p.macros);
    let x=match x{Some(x)=>x,None=>{
        proof {
            assert forall|f:nat,q:nat| 0nat<=f && 0nat<=q implies
                #[trigger] eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f) is None by {
                assert(machine::read(s,f) is None);reveal(eval::enter);
            }
        }
        return(None,Ghost(0nat));
    }};
    change_cursor(k,c);let ghost mid=k.state();
    if x.op==b'?'{
        let frame=match c.leave(&p.macros.rows){Some(b)=>b,None=>{
        proof {
            assert forall|f:nat,q:nat| w+1<=f && w+1<=q implies
                #[trigger] eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f) is None by {
                cursor::next_stable(s.macros,s.input,w,f);assert(machine::read(s,f)==Some((mid,x.value())));reveal(eval::enter);
            }
        }
        return(None,Ghost(w+1));
    }};
        change_cursor(k,c);let ghost caller=k.state();
        let (r,Ghost(w2))=enter(k,p,c,g);
        let r=match r{Some(i)=>i,None=>{
        proof { if !k.limited() {
            assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies
                #[trigger] eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f) is None by {
                cursor::next_stable(s.macros,s.input,w,f);assert(machine::read(s,f)==Some((mid,x.value())));assert(eval::enter(caller,g.value(&a0),run_child(q),from_child(q),family(),(f-1) as nat) is None);reveal(eval::enter);
            }
        }}
        return(None,Ghost(w+w2+1));
    }};
        let ghost child=k.state();
        c.restore(&p.macros.rows,frame);
        change_cursor(k,c);
        assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
            eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f)==Some((k.state(),r as nat)) by {
            cursor::next_stable(s.macros,s.input,w,f);
            assert(machine::read(s,f)==Some((mid,x.value())));
            assert(eval::enter(caller,g.value(&a0),run_child(q),from_child(q),family(),(f-1) as nat)==Some((child,r as nat)));
            reveal(eval::enter);
        }
        return (Some(r),Ghost(w+w2+1));
    }
    if !is_family(x.op){
        proof {
            assert forall|f:nat,q:nat| w+1<=f && w+1<=q implies
                #[trigger] eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f) is None by {
                cursor::next_stable(s.macros,s.input,w,f);assert(machine::read(s,f)==Some((mid,x.value())));reveal(eval::enter);
            }
        }
        return(None,Ghost(w+1));
    }
    let (r,Ghost(w2))=call(k,p,c,x,g,true);
    let r=match r{Some(i)=>i,None=>{
        proof { if !k.limited() {
            assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies
                #[trigger] eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f) is None by {
                cursor::next_stable(s.macros,s.input,w,f);assert(machine::read(s,f)==Some((mid,x.value())));assert(family_model::family(mid,x.op,x.number as nat,g.value(&a0),true,run_child(q),from_child(q),f) is None);reveal(eval::enter);
            }
        }}
        return(None,Ghost(w+w2+1));
    }};
    assert forall|f:nat,q:nat| w+w2+1<=f && w+w2+1<=q implies #[trigger]
        eval::enter(s,g.value(&a0),run_child(q),from_child(q),family(),f)==Some((k.state(),r as nat)) by {
        cursor::next_stable(s.macros,s.input,w,f);
        assert(machine::read(s,f)==Some((mid,x.value())));
        assert(family_model::family(mid,x.op,x.number as nat,g.value(&a0),true,run_child(q),from_child(q),f)==Some((k.state(),r as nat)));
        reveal(eval::enter);
    }
    (Some(r),Ghost(w+w2+1))
}

proof fn noted(s:machine::State,x:Symbol,g:model::Goal,res:machine::Out<nat>,f:nat)
    requires f>0,eval::family_op(x.op)||x.op==b';'||x.op==b',',
        ({
            let q=(f-1) as nat;
            let exact=model::exact(g);
            if x.op==b';'{eval::enter(s,exact,run_child(q),from_child(q),family(),f)}
            else if x.op==b','{family_model::find(s,exact,run_child(q),from_child(q),f)}
            else {family_model::family(s,x.op,x.number as nat,exact,false,run_child(q),from_child(q),f)}
        })==res
    ensures eval::from_symbol(s,x.value(),g,family(),find_rule(),f)==(match res {Some((mid,h))=>Some((machine::note(mid,h),h)),None=>None})
{
    hide(family_model::find);hide(family_model::family);hide(eval::enter);hide(machine::note);hide(eval::ordinary);
    let q=(f-1) as nat;
    let exact=model::exact(g);
    let run=run_child(q);let from=from_child(q);
    assert(eval::noted(x.op));
    assert forall|a:eval::Run,b:eval::RunFrom|
        #[trigger] eval::enter(s,exact,a,b,family(),f)!=eval::enter(s,exact,run,from,family(),f)
        || #[trigger] family_model::find(s,exact,a,b,f)!=family_model::find(s,exact,run,from,f)
        || #[trigger] family_model::family(s,x.op,x.number as nat,exact,false,a,b,f)!=family_model::family(s,x.op,x.number as nat,exact,false,run,from,f)
        implies (exists|s0:machine::State,g0:model::Goal| #[trigger] a(s0,g0)!=run(s0,g0)) ||
            (exists|s0:machine::State,x0:wire::Symbol,g0:model::Goal| #[trigger] b(s0,x0,g0)!=from(s0,x0,g0)) by {
        if !(exists|s0:machine::State,g0:model::Goal| #[trigger] a(s0,g0)!=run(s0,g0)){assert(a =~= run);}
        if !(exists|s0:machine::State,x0:wire::Symbol,g0:model::Goal| #[trigger] b(s0,x0,g0)!=from(s0,x0,g0)){assert(b =~= from);}
    }
    reveal_with_fuel(eval::from_symbol,4);reveal_with_fuel(eval::expression,4);
}

proof fn found(s:machine::State,g:model::Goal,op:u8,n:nat,h:nat,f:nat,q:nat,res:machine::Out<nat>)
    requires ({
        let key=model::key(model::exact(g));
        let match_=match key {Some((s0,t,_))=>family_model::net::select(s.rules,s0,t),None=>None};
        match_ matches Some(e) && e.op==op && e.count==n && e.lemma==h
    }),family_model::use_lemma(s,op,n,h,g,false,from_child(q),f)==res
    ensures family_model::find(s,g,run_child(q),from_child(q),f)==res
{}

#[verifier::spinoff_prover]
pub(super) fn apply(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@)),
        eval::family_op(x.op)||x.op==b';'||x.op==b','
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        out.0 is None ==> final(k).limited() || forall|f:nat| out.1@<=f ==>
            #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None,
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && final(p).tables.scope@==old(p).tables.scope@ && forall|f:nat| out.1@<=f ==>
            #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 8nat
{
    hide(eval::enter);hide(eval::expression);hide(eval::from_symbol);hide(family_model::family);hide(family_model::find);
    hide(family_model::use_lemma);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let ghost a0=k.e.ar;let exact=g.exact(&k.e.ar);
    let mut op=0u8;let mut n=0;let mut lemma=0;
    let (r,Ghost(w))=match x.op{
        b';'=>enter(k,p,c,exact),
        b','=>{
            let rule=match p.rules.select(&k.e.ar,exact){Some(v)=>v,None=>{
                assert forall|f:nat|1<=f implies #[trigger] eval::from_symbol(s,x.value(),g.value(&a0),family(),find_rule(),f) is None by {
                    let q=(f-1) as nat;
                    assert(family_model::find(s,exact.value(&a0),run_child(q),from_child(q),f) is None) by {reveal(family_model::find);}
                    noted(s,x,g.value(&a0),None,f);
                }
                return(None,Ghost(1nat));
            }};
            op=rule.op;n=rule.count;lemma=rule.lemma;
            super::super::lemma::run::use_lemma(k,p,c,op,n,lemma,exact,false)
        }
        _=>call(k,p,c,x,exact,false),
    };
    let r=match r{Some(i)=>i,None=>{
        proof { if !k.limited() {
            assert forall|f:nat|w+1<=f implies #[trigger] eval::from_symbol(s,x.value(),g.value(&a0),family(),find_rule(),f) is None by {
                let q=(f-1) as nat;
                match x.op{
                    b';'=>{assert(eval::enter(s,exact.value(&a0),run_child(q),from_child(q),family(),f) is None);}
                    b','=>{
                        assert(family_model::use_lemma(s,op,n as nat,lemma as nat,exact.value(&a0),false,from_child(q),f) is None);
                        found(s,exact.value(&a0),op,n as nat,lemma as nat,f,q,None);
                    }
                    _=>{assert(family_model::family(s,x.op,x.number as nat,exact.value(&a0),false,run_child(q),from_child(q),f) is None);}
                }
                noted(s,x,g.value(&a0),None,f);
            }
        }}
        return(None,Ghost(w+1));
    }};
    let ghost mid=k.state();
    k.note(r);
    assert forall|f:nat| w+1<=f implies #[trigger]
        eval::from_symbol(s,x.value(),g.value(&a0),family(),find_rule(),f)==Some((k.state(),r as nat)) by {
        let q=(f-1) as nat;
        match x.op{
            b';'=>{assert(eval::enter(s,exact.value(&a0),run_child(q),from_child(q),family(),f)==Some((mid,r as nat)));}
            b','=>{
                assert(family_model::use_lemma(s,op,n as nat,lemma as nat,exact.value(&a0),false,from_child(q),f)==Some((mid,r as nat)));
                found(s,exact.value(&a0),op,n as nat,lemma as nat,f,q,Some((mid,r as nat)));
            }
            _=>{assert(family_model::family(s,x.op,x.number as nat,exact.value(&a0),false,run_child(q),from_child(q),f)==Some((mid,r as nat)));}
        }
        noted(s,x,g.value(&a0),Some((mid,r as nat)),f);
    }
    (Some(r),Ghost(w+1))
}

}
