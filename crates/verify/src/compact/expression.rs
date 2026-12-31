//! Execute compact proof expressions and track their finite mathematical
//! evaluations. Recent and numbered references use actual ordinary theorem IDs.
mod derived_rules;
pub(crate) mod operands;
mod mp;
mod family_ops;
pub(crate) mod read_lemma;
use super::goals::*;
use holtrace_spec::compact::lemma as family_model;
use super::input::*;
use super::kernel::*;
use super::lemma::{apply::Mp,registry::Rules};
use super::{leaf,parts};
use super::macros::*;
use super::terms::*;
use crate::proof::compact_typing::*;
use crate::kernel::arena::*;
use crate::kernel::replay::*;
use crate::kernel::rules::*;
use holtrace_spec::compact::{cursor,eval,file,goals as model,machine,wire};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{hol_facts::*,refine::*,sound::*,syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn family()->eval::UseRule {
    |s:machine::State,op:u8,n:nat,g:model::Goal,e:bool,r:eval::Run,from:eval::RunFrom,f:nat|
        family_model::family(s,op,n,g,e,r,from,f)
}

pub(crate) open spec fn find_rule()->eval::FindRule {
    |s:machine::State,g:model::Goal,r:eval::Run,from:eval::RunFrom,f:nat| family_model::find(s,g,r,from,f)
}

pub(crate) open spec fn run_child(f:nat)->eval::Run {
    |z:machine::State,g:model::Goal| eval::expression(z,g,family(),find_rule(),f)
}
pub(crate) open spec fn from_child(f:nat)->eval::RunFrom {
    |z:machine::State,x:wire::Symbol,g:model::Goal| eval::from_symbol(z,x,g,family(),find_rule(),f)
}

spec fn ordinary(s:machine::State,x:Symbol,g:model::Goal,f:nat)->machine::Out<nat> {
    eval::ordinary(s,x.value(),g,|z:machine::State,q:model::Goal| eval::expression(z,q,family(),find_rule(),(f-1) as nat),f)
}

proof fn note_result(s:machine::State,x:Symbol,g:model::Goal,f:nat,child:machine::State,h:nat)
    requires f>0,eval::noted(x.op),!eval::family_op(x.op),x.op!=b';',x.op!=b',',x.op!=b'?',x.op!=b'.',x.op!=b'*',
        ordinary(s,x,model::exact(g),f)==Some((child,h))
    ensures eval::from_symbol(s,x.value(),g,family(),find_rule(),f)==Some((machine::note(child,h),h))
{
    hide(eval::ordinary);hide(eval::expression);hide(machine::note);hide(machine::records);hide(machine::kernel);
    let run=|z:machine::State,q:model::Goal| eval::expression(z,q,family(),find_rule(),(f-1) as nat);
    let res=eval::ordinary(s,x.value(),model::exact(g),run,f);
    assert forall|other:eval::Run|
        #[trigger] eval::ordinary(s,x.value(),model::exact(g),other,f)!=res implies
        exists|z:machine::State,q:model::Goal| #[trigger] other(z,q)!=run(z,q) by {
        if !(exists|z:machine::State,q:model::Goal| #[trigger] other(z,q)!=run(z,q)) { assert(other =~= run); }
    }
    reveal_with_fuel(eval::from_symbol,4);
    reveal_with_fuel(eval::expression,4);

}
proof fn no_result(s:machine::State,x:Symbol,g:model::Goal,f:nat)
    requires f>0,eval::noted(x.op),!eval::family_op(x.op),x.op!=b';',x.op!=b',',x.op!=b'?',x.op!=b'.',x.op!=b'*',
        ordinary(s,x,model::exact(g),f) is None
    ensures eval::from_symbol(s,x.value(),g,family(),find_rule(),f) is None
{
    hide(eval::ordinary);hide(eval::expression);hide(machine::note);hide(machine::records);hide(machine::kernel);
    let run=|z:machine::State,q:model::Goal| eval::expression(z,q,family(),find_rule(),(f-1) as nat);
    let res=eval::ordinary(s,x.value(),model::exact(g),run,f);
    assert forall|other:eval::Run|
        #[trigger] eval::ordinary(s,x.value(),model::exact(g),other,f)!=res implies
        exists|z:machine::State,q:model::Goal| #[trigger] other(z,q)!=run(z,q) by {
        if !(exists|z:machine::State,q:model::Goal| #[trigger] other(z,q)!=run(z,q)) { assert(other =~= run); }
    }
    reveal_with_fuel(eval::from_symbol,4);
    reveal_with_fuel(eval::expression,4);

}

pub(crate) struct Proofs {
    pub(crate) tables:Tables,pub(crate) macros:Macros,pub(crate) types:Vec<u32>,
    pub(crate) mp:Option<Mp>,pub(crate) rules:Rules,
}

impl Proofs {
    pub(crate) open spec fn tables_valid(&self,k:&Kernel)->bool {
        &&& self.tables.valid(&k.e.ar) && self.macros.valid()
        &&& is_tys(self.types@,&k.e.ar,k.state().types)
        &&& forall|j:int| 0<=j<k.state().types.len() ==> is_type(theory_of(k.tab.decls@),#[trigger] k.state().types[j])
        &&& sound(k.state(),theory_of(k.tab.decls@))
        &&& self.rules.valid(&k.e.ar) && self.rules.view(&k.e.ar)==k.state().rules
        &&& match self.mp {
            Some(m)=>m.valid(&k.e.ar) && m.fine(k) && k.state().mp==Some(m.value(&k.e.ar)),
            None=>k.state().mp is None,
        }
        &&& k.state()==super::line::model(k.state(),&k.e.ar,&self.tables,&self.macros)
    }
    pub(crate) open spec fn valid(&self,k:&Kernel,c:&Input)->bool {
        self.tables_valid(k) && c.valid(&self.macros.rows) && k.state().input==c.value()
    }

    pub(crate) fn new()->(r:Self)
        ensures r.tables.terms@==seq![],r.tables.scope@==seq![],r.tables.digits is None,r.macros.valid(),r.macros.rows@==seq![],
            r.types@==seq![],r.mp is None,
            forall|a:&Arena| #[trigger] r.rules.valid(a) && r.rules.view(a)==seq![]
    {
        Proofs {tables:Tables{terms:Vec::new(),scope:Vec::new(),digits:None},macros:Macros::new(),
            types:Vec::new(),mp:None,rules:Rules::new()}
    }


}

pub(crate) fn change_cursor(k:&mut Kernel,c:&Input)
    requires old(k).wf()
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e==old(k).e,final(k).tab==old(k).tab,
        final(k).state()==(machine::State{input:c.value(),..old(k).state()})
{ proof { k.model=Ghost(machine::State{input:c.value(),..k.state()}); } }

pub(crate) fn conclusion(k:&Kernel,h:u32)->(out:u32)
    requires k.wf(),h<k.tab.ths.len()
    ensures out<k.e.ar.mv@.len(),fine(theory_of(k.tab.decls@),k.e.ar.mv@[out as int]),
        k.e.ar.mv@[out as int]==machine::concl(k.state(),h as nat)
{
    let ghost th=k.tab.st@.ths[h as int];
    proof {
        assert(k.tab.ths@[h as int].ok(&k.e.ar) && k.tab.ths@[h as int].v(&k.e.ar)==th);
        assert(proved(theory_of(k.tab.decls@),th));
        legal_sane(k.tab.decls@);
        provable_is_typed(theory_of(k.tab.decls@),hyps(th),nameless(th.c));
    }
    k.tab.ths[h as usize].c
}

proof fn table_goal(k:&Kernel,g:Goal,a:&Arena)
    requires k.e.ar.ext(a),g.valid(a)
    ensures g.valid(&k.e.ar),g.value(a)==g.value(&k.e.ar),
        forall|th:Theory| #[trigger] g.fine(a,th)==g.fine(&k.e.ar,th)
{}

proof fn symbol_read(s:machine::State,x:Symbol,e:machine::State,g:model::Goal,f:nat)
    requires machine::read(s,f)==Some((e,x.value()))
    ensures eval::expression(s,g,family(),find_rule(),f)==eval::from_symbol(e,x.value(),g,family(),find_rule(),f)
{}

proof fn no_symbol(s:machine::State,g:model::Goal,f:nat)
    requires machine::read(s,f) is None
    ensures eval::expression(s,g,family(),find_rule(),f) is None
{ hide(eval::from_symbol); }

proof fn no_argument(s:machine::State,g:model::Goal,x:Symbol,f:nat)
    requires x.op==b'?',cursor::leave(s.input) is None
    ensures eval::from_symbol(s,x.value(),g,family(),find_rule(),f) is None
{hide(eval::expression);hide(eval::ordinary);hide(family_model::family);hide(family_model::find);}

proof fn rejected_argument(s:machine::State,g:model::Goal,x:Symbol,f:nat,caller:machine::State,frame:Frame)
    requires x.op==b'?',f>0,cursor::leave(s.input)==Some((frame.value(),caller.input)),caller==(machine::State{input:caller.input,..s}),
        eval::expression(caller,g,family(),find_rule(),(f-1) as nat) is None
    ensures eval::from_symbol(s,x.value(),g,family(),find_rule(),f) is None
{}

proof fn macro_result(s:machine::State,caller:machine::State,child:machine::State,ended:machine::State,call:Frame,
    g:model::Goal,x:Symbol,h:nat,f:nat)
    requires f>0,x.op==b'?',cursor::leave(s.input)==Some((call.value(),caller.input)),
        caller==(machine::State{input:caller.input,..s}),
        eval::expression(caller,g,family(),find_rule(),(f-1) as nat)==Some((child,h)),
        ended==(machine::State{input:cursor::restore(child.macros,child.input,call.value()),..child})
    ensures eval::from_symbol(s,x.value(),g,family(),find_rule(),f)==Some((ended,h))
{}

/// Each expression reads an opcode before dispatch. Calls that handle
/// that opcode without reading another decrease the second component.
#[verifier::spinoff_prover]
pub(crate) fn expression(k:&mut Kernel,p:&mut Proofs,c:&mut Input,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] eval::expression(old(k).state(),g.value(&old(k).e.ar),family(),find_rule(),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] eval::expression(old(k).state(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 0nat
{
    hide(eval::from_symbol);hide(eval::expression);hide(machine::kernel);hide(machine::records);
    hide(same_declarations);hide(crate::kernel::replay::Tab::tables);hide(crate::kernel::replay::Tab::sound);
    hide(holtrace_spec::trace::refine::fine);hide(holtrace_spec::hol::typing);
    hide(holtrace_spec::trace::sound::good);hide(holtrace_spec::hol::theory_of);
    let ghost s=k.state();
    let (x,Ghost(n))=c.next(&mut p.macros);
    let x=match x {
        Some(x) => x,
        None => {
            assert forall|f:nat| !k.limited() && 0<=f implies
                #[trigger] eval::expression(s,g.value(&old(k).e.ar),family(),find_rule(),f) is None by {
                assert(machine::read(s,f) is None);
                no_symbol(s,g.value(&old(k).e.ar),f);
            }
            return(None,Ghost(0));
        }
    };
    change_cursor(k,c);
    let ghost start=k.state();
    assert(p.valid(k,c));
    let (h,Ghost(need))=from_symbol(k,p,c,x,g);
    let h=match h {
        Some(h) => h,
        None => {
            assert forall|f:nat| !k.limited() && n+need<=f implies
                #[trigger] eval::expression(s,g.value(&old(k).e.ar),family(),find_rule(),f) is None by {
                cursor::next_stable(s.macros,s.input,n,f);
                assert(machine::read(s,f)==Some((start,x.value())));
                assert(eval::from_symbol(start,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None);
                symbol_read(s,x,start,g.value(&old(k).e.ar),f);
            }
            return(None,Ghost(n+need));
        }
    };
    assert forall|f:nat| n+need<=f implies
        #[trigger] eval::expression(s,g.value(&old(k).e.ar),family(),find_rule(),f)==Some((k.state(),h as nat)) by {
        cursor::next_stable(s.macros,s.input,n,f);
        assert(machine::read(s,f)==Some((start,x.value())));
        symbol_read(s,x,start,g.value(&old(k).e.ar),f);
    }
    (Some(h),Ghost(n+need))
}

#[verifier::spinoff_prover]
pub(crate) fn from_symbol(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 12nat
{
    hide(eval::from_symbol);hide(eval::ordinary);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();
    if leaf::accepts(x.op){
        let result=leaf::from_symbol(k,&mut p.tables,&mut p.macros,c,x,g);
        proof{p.rules.extend(&old(k).e.ar,&k.e.ar);}
        return result;
    }
    if matches!(x.op,b'*'|b'_') {
        let q=if x.op==b'*'{g}else{Goal::Any};
        let (h,Ghost(n))=expression(k,p,c,q);
        let h=match h {
            Some(h) => h,
            None => {
                assert forall|f:nat| !k.limited() && n+1<=f implies
                    #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None by {
                    assert(eval::expression(s,q.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat) is None);
                    reveal(eval::from_symbol);
                    reveal(eval::ordinary);
                }
                return(None,Ghost(n+1));
            }
        };
        let ghost child=k.state();
        if x.op==b'*'{k.number(h);}
        assert forall|f:nat| n+1<=f implies
            #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((k.state(),h as nat)) by {
            assert(eval::expression(s,q.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,h as nat)));
            reveal(eval::from_symbol);
            reveal(eval::ordinary);
        }
        return (Some(h),Ghost(n+1));
    }
    if x.op==b'?' {return argument(k,p,c,x,g);}
    if family_ops::is_family(x.op)||x.op==b';'||x.op==b','{return family_ops::apply(k,p,c,x,g);}
    if matches!(x.op,b'e'|b'f'|b'v'|b'w'|b'p'|b'q'|b'z'|b'h'|b'g'|b'y'|b'x'|b's'|b'o'|b't'|b'a'|b'm'|b'n') { return congruence(k,p,c,x,g); }
    proof{reveal(eval::from_symbol);reveal(eval::ordinary);}
    (None,Ghost(0nat))
}


#[verifier::spinoff_prover]
fn argument(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'?', old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::from_symbol);hide(eval::expression);hide(machine::kernel);hide(machine::records);
    hide(holtrace_spec::hol::typing);hide(crate::kernel::replay::Tab::tables);hide(crate::kernel::replay::Tab::sound);
    let ghost s=k.state();
        let call=match c.leave(&p.macros.rows) {
            Some(f) => f,
            None => {
                assert forall|f:nat| !k.limited() && 1<=f implies
                    #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None by {
                    no_argument(s,g.value(&old(k).e.ar),x,f);
                }
                return(None,Ghost(1));
            }
        };
        let ghost rows=p.macros.rows;
        change_cursor(k,c);
        let ghost caller=k.state();
        let (h,Ghost(n))=expression(k,p,c,g);
        let h=match h {
            Some(h) => h,
            None => {
                assert forall|f:nat| !k.limited() && n+1<=f implies
                    #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None by {
                    assert(eval::expression(caller,g.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat) is None);
                    rejected_argument(s,g.value(&old(k).e.ar),x,f,caller,call);
                }
                return(None,Ghost(n+1));
            }
        };
        let ghost child=k.state();
        c.restore(&p.macros.rows,call);
        change_cursor(k,c);
        assert forall|f:nat| n+1<=f implies
            #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((k.state(),h as nat)) by {
            macro_result(s,caller,child,k.state(),call,g.value(&old(k).e.ar),x,h as nat,f);
        }
        return (Some(h),Ghost(n+1));
}

#[verifier::spinoff_prover]
fn congruence(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires matches!(x.op,b'e'|b'f'|b'v'|b'w'|b'p'|b'q'|b'z'|b'h'|b'g'|b'y'|b'x'|b's'|b'o'|b't'|b'a'|b'm'|b'n'),old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 9nat
{
    hide(eval::from_symbol);hide(eval::ordinary);hide(eval::expression);hide(machine::kernel);hide(machine::records);
    hide(machine::infer);hide(machine::save_term);hide(holtrace_spec::compact::terms::term);
    let ghost s=k.state();
        let exact=g.exact(&k.e.ar);
        let ghost th=theory_of(k.tab.decls@);
        proof { legal_sane(k.tab.decls@); }
        let (h,Ghost(n))=match x.op{
            b'e'=>comb(k,p,c,x,g),b'f'=>abs(k,p,c,x,g),b'v'|b'w'=>trans(k,p,c,x,g),b'p'|b'q'=>eq_mp(k,p,c,x,g),b'z'=>deduct(k,p,c,x,g),
            b'h'|b'g'=>derived_rules::cut(k,p,c,x,g),b'y'=>derived_rules::sym(k,p,c,x,g),b'x'=>derived_rules::conversion(k,p,c,x,g),b's'|b'o'|b't'=>operands::substitute(k,p,c,x,g),_=>mp::prove(k,p,c,x,g),
        };
        let h=match h {
            Some(h) => h,
            None => {
                assert forall|f:nat| !k.limited() && n+1<=f implies
                    #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f) is None by {
                    assert(ordinary(s,x,exact.value(&old(k).e.ar),f) is None);
                    no_result(s,x,g.value(&old(k).e.ar),f);
                }
                return(None,Ghost(n+1));
            }
        };
        let ghost result=k.state();
        k.note(h);
        assert(p.valid(k,c));
        assert forall|f:nat| n<=f implies
            #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),family(),find_rule(),f)==Some((k.state(),h as nat)) by {
            let run=|z:machine::State,g:model::Goal| eval::expression(z,g,family(),find_rule(),(f-1) as nat);
            assert(ordinary(s,x,exact.value(&old(k).e.ar),f)==Some((result,h as nat)));
            note_result(s,x,g.value(&old(k).e.ar),f,result,h as nat);
        }
        return (Some(h),Ghost(n));
}

#[verifier::spinoff_prover]
fn comb(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'e',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::from_symbol);hide(eval::ordinary);hide(eval::expression);hide(machine::kernel);hide(machine::records);
    hide(machine::infer);hide(machine::save_term);hide(holtrace_spec::compact::terms::term); hide(holtrace_spec::hol::typing);
    let ghost s=k.state();
    let ghost th=theory_of(k.tab.decls@);
    proof { legal_sane(k.tab.decls@); }
    let exact=g.exact(&k.e.ar);
            let gs=parts::parts(&mut k.e.ar,exact,Ghost(s),Ghost(th));
            proof {
                k.tables_ext(&old(k).e.ar);
                super::terms::extends(&k.e.ar,&old(k).e.ar,&p.tables,s);p.rules.extend(&old(k).e.ar,&k.e.ar);
            }
            let (g1,g2)=match gs{Some(gs)=>gs,None=>{
            assert forall|f:nat| !k.limited() && 1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                reveal(eval::ordinary);
            }
            return(None,Ghost(1));
        }};
            let ghost at1=k.e.ar;
            let (a,Ghost(n1))=expression(k,p,c,g1);
            proof{k.e.ar.ext_trans(&at1,&old(k).e.ar);table_goal(k,g2,&at1);}
            let a=match a{Some(a)=>a,None=>{
            assert forall|f:nat| !k.limited() && n1+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,g1.value(&at1),family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(n1+1));
        }};
            let ghost m1=k.state();
            let ghost at2=k.e.ar;
            let (b,Ghost(n2))=expression(k,p,c,g2);
            proof{k.e.ar.ext_trans(&at2,&old(k).e.ar);}
            let b=match b{Some(b)=>b,None=>{
            assert forall|f:nat| !k.limited() && n1+n2+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,g1.value(&at1),family(),find_rule(),(f-1) as nat)==Some((m1,a as nat)));
                assert(eval::expression(m1,g2.value(&at2),family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(n1+n2+1));
        }};
            let ghost m2=k.state();
            let ghost at3=k.e.ar;
            let h=k.infer(Inference::MkComb(a,b));
            proof{k.e.ar.ext_trans(&at3,&old(k).e.ar);super::terms::extends(&k.e.ar,&at3,&p.tables,m2);p.rules.extend(&at3,&k.e.ar);}
            let h=match h{Some(h)=>h,None=>{
            assert forall|f:nat| !k.limited() && n1+n2+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,g1.value(&at1),family(),find_rule(),(f-1) as nat)==Some((m1,a as nat)));
                assert(eval::expression(m1,g2.value(&at2),family(),find_rule(),(f-1) as nat)==Some((m2,b as nat)));
                reveal(eval::ordinary);
            }
            return(None,Ghost(n1+n2+1));
        }};
            assert forall|f:nat| n1+n2+1<=f implies ({
                #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f)==Some((k.state(),h as nat))
            }) by {
                assert(eval::expression(s,g1.value(&at1),family(),find_rule(),(f-1) as nat)==Some((m1,a as nat)));
                assert(eval::expression(m1,g2.value(&at2),family(),find_rule(),(f-1) as nat)==Some((m2,b as nat)));
                reveal(eval::ordinary);
            }
            (Some(h),Ghost(n1+n2+1))
}

#[verifier::spinoff_prover]
fn abs(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'f',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::from_symbol);hide(eval::ordinary);hide(eval::expression);hide(machine::kernel);hide(machine::records);
    hide(machine::infer);hide(machine::save_term);hide(holtrace_spec::compact::terms::term); hide(holtrace_spec::hol::typing);
    let ghost s=k.state();
    let ghost th=theory_of(k.tab.decls@);
    proof { legal_sane(k.tab.decls@); }
    let exact=g.exact(&k.e.ar);
            let (args,Ghost(na))=parts::abstraction(&mut k.e.ar,&mut p.tables,&mut p.macros,c,
                exact,Ghost(s),Ghost(th));
            proof {
                k.tables_ext(&old(k).e.ar);p.rules.extend(&old(k).e.ar,&k.e.ar);
                k.model=Ghost(state(s,&k.e.ar,&p.tables,&p.macros,c));
                leaf::same_history(k.state(),s);
            }
            let (v,body)=match args{Some(p)=>p,None=>{
            assert forall|f:nat| !k.limited() && na+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::abs_goal(s,exact.value(&old(k).e.ar),f) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(na+1));
        }};
            let ghost m1=k.state();
            let ghost at1=k.e.ar;
            let (b,Ghost(nb))=expression(k,p,c,body);
            proof{k.e.ar.ext_trans(&at1,&old(k).e.ar);}
            let b=match b{Some(b)=>b,None=>{
            assert forall|f:nat| !k.limited() && na+nb+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::abs_goal(s,exact.value(&old(k).e.ar),f)==Some((m1,(at1.mv@[v as int],body.value(&at1)))));
                assert(eval::expression(m1,body.value(&at1),family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(na+nb+1));
        }};
            let ghost m2=k.state();
            let ghost at2=k.e.ar;
            let saved=match k.save_term(v){Some(o)=>o,None=>{
            assert forall|f:nat| !k.limited() && na+nb+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::abs_goal(s,exact.value(&old(k).e.ar),f)==Some((m1,(at1.mv@[v as int],body.value(&at1)))));
                assert(eval::expression(m1,body.value(&at1),family(),find_rule(),(f-1) as nat)==Some((m2,b as nat)));
                reveal(eval::ordinary);
            }
            return(None,Ghost(na+nb+1));
        }};
            let h=k.infer(Inference::Abs(saved,b));
            proof{k.e.ar.ext_trans(&at2,&old(k).e.ar);super::terms::extends(&k.e.ar,&at2,&p.tables,m2);p.rules.extend(&at2,&k.e.ar);}
            let h=match h{Some(h)=>h,None=>{
            assert forall|f:nat| !k.limited() && na+nb+1<=f implies #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f) is None by{
                assert(eval::abs_goal(s,exact.value(&old(k).e.ar),f)==Some((m1,(at1.mv@[v as int],body.value(&at1)))));
                assert(eval::expression(m1,body.value(&at1),family(),find_rule(),(f-1) as nat)==Some((m2,b as nat)));
                reveal(eval::ordinary);
            }
            return(None,Ghost(na+nb+1));
        }};
            assert forall|f:nat| na+nb+1<=f implies ({
                #[trigger] ordinary(s,x,exact.value(&old(k).e.ar),f)==Some((k.state(),h as nat))
            }) by {
                assert(eval::abs_goal(s,exact.value(&old(k).e.ar),f)==Some((m1,(at1.mv@[v as int],body.value(&at1)))));
                assert(eval::expression(m1,body.value(&at1),family(),find_rule(),(f-1) as nat)==Some((m2,b as nat)));
                reveal(eval::ordinary);
            }
            (Some(h),Ghost(na+nb+1))
}


spec fn trans_first(g:model::Goal,reverse:bool)->Option<model::Goal> {
    match g {
        model::Goal::Whole(t) => if !is_eq(t) {None}
            else if reverse { Some(model::Goal::Right(eq_r(t))) }
            else { Some(model::Goal::Left(eq_l(t))) },
        _ => Some(if reverse {model::Goal::Any} else {g}),
    }
}

spec fn trans_second(s:machine::State,g:model::Goal,reverse:bool,t:Tm)->Option<model::Goal> {
    if !is_eq(t) {
        None
    } else {
        let right=reverse || g is Right;
        match g {
            model::Goal::Whole(target) => {
                let result=if right {machine::equation(s,eq_l(target),eq_l(t))}
                    else {machine::equation(s,eq_r(t),eq_r(target))};
                match result {Some((_,q))=>Some(model::Goal::Whole(q)),None=>None}
            },
            _ => Some(if right {model::Goal::Right(eq_l(t))} else {model::Goal::Left(eq_r(t))}),
        }
    }
}

proof fn trans_steps(s:machine::State,x:Symbol,g:model::Goal,f:nat)
    requires x.op==b'v' || x.op==b'w'
    ensures ordinary(s,x,g,f)==match trans_first(g,x.op==b'w') {
        None=>None,
        Some(first)=>match eval::expression(s,first,family(),find_rule(),(f-1) as nat) {
            None=>None,
            Some((mid,a))=>match trans_second(mid,g,x.op==b'w',machine::concl(mid,a)) {
                None=>None,
                Some(second)=>match eval::expression(mid,second,family(),find_rule(),(f-1) as nat) {
                    None=>None,
                    Some((end,b))=>machine::infer(end,if x.op==b'w'||g is Right {
                        holtrace_spec::compact::Proof::Trans(b,a)
                    }else{holtrace_spec::compact::Proof::Trans(a,b)}),
                },
            },
        },
    }
{
    hide(eval::expression);hide(eval::from_symbol);hide(machine::infer);
    hide(machine::kernel);hide(machine::records);hide(machine::concl);
}

fn first_trans_goal(k:&Kernel,g:Goal,reverse:bool)->(out:Option<Goal>)
    requires k.wf(), g.valid(&k.e.ar),g.fine(&k.e.ar,theory_of(k.tab.decls@)),
    ensures out is None ==> trans_first(g.value(&k.e.ar),reverse) is None,
        out matches Some(q) ==> q.valid(&k.e.ar) && q.fine(&k.e.ar,theory_of(k.tab.decls@))
            && trans_first(g.value(&k.e.ar),reverse)==Some(q.value(&k.e.ar))
{
    match g {
        Goal::Whole(t)=>{
            let (l,r,_)=k.e.ar.dest_eq(t)?;
            proof{legal_sane(k.tab.decls@);eq_shape(theory_of(k.tab.decls@),k.e.ar.mv@[t as int]);}
            Some(if reverse {Goal::Right(r)} else {Goal::Left(l)})
        },
        _=>Some(if reverse {Goal::Any} else {g}),
    }
}

fn second_trans_goal(k:&mut Kernel,g:Goal,reverse:bool,h:u32)->(out:Option<Goal>)
    requires old(k).wf(),h<old(k).tab.ths.len(),g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@)),
        trans_first(g.value(&old(k).e.ar),reverse) is Some
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).state()==old(k).state(),final(k).tab==old(k).tab,final(k).e.ar.ext(&old(k).e.ar),
        out is None && !final(k).limited() ==> trans_second(old(k).state(),g.value(&old(k).e.ar),reverse,machine::concl(old(k).state(),h as nat)) is None,
        out matches Some(q) ==> q.valid(&final(k).e.ar) && q.fine(&final(k).e.ar,theory_of(old(k).tab.decls@))
            && trans_second(old(k).state(),g.value(&old(k).e.ar),reverse,machine::concl(old(k).state(),h as nat))==Some(q.value(&final(k).e.ar))
{
    let ghost th=theory_of(k.tab.decls@);
    proof {legal_sane(k.tab.decls@);}
    let t=conclusion(k,h);
    let (l,r,_)=k.e.ar.dest_eq(t)?;
    proof {eq_shape(th,k.e.ar.mv@[t as int]);}
    let right=reverse || matches!(g,Goal::Right(_));
    match g {
        Goal::Whole(target)=>{
            let (gl,gr,_)=k.e.ar.dest_eq(target)?;
            proof {eq_shape(th,k.e.ar.mv@[target as int]);}
            let built=if right {parts::equation(&mut k.e.ar,gl,l,Ghost(th))}
                else {parts::equation(&mut k.e.ar,r,gr,Ghost(th))};
            proof {k.tables_ext(&old(k).e.ar);}
            match built {Some(id)=>Some(Goal::Whole(id)),None=>None}
        },
        _=>Some(if right {Goal::Right(l)} else {Goal::Left(r)}),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(28)]
fn trans(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'v'||x.op==b'w',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::from_symbol);hide(eval::ordinary);hide(eval::expression);hide(eval::trans);hide(machine::kernel);hide(machine::records);
    hide(machine::infer);hide(machine::save_term);hide(holtrace_spec::compact::terms::term); hide(holtrace_spec::hol::typing);
    hide(machine::and_then);hide(eval::eq_goal);hide(trans_first);hide(trans_second);
    let g=g.exact(&k.e.ar);
    let ghost s=k.state();
    let reverse=x.op==b'w';
    let last_first=reverse || matches!(g,Goal::Right(_));
    let goal=match first_trans_goal(k,g,reverse) {
        Some(q)=>q,
        None=>{
            assert forall|f:nat| 1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                trans_steps(s,x,g.value(&old(k).e.ar),f);
            }
            return (None,Ghost(1));
        }
    };
    let (a,Ghost(n1))=expression(k,p,c,goal);
    let a=match a{Some(a)=>a,None=>{
            assert forall|f:nat| !k.limited() && n1+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat) is None);
                trans_steps(s,x,g.value(&old(k).e.ar),f);
            }
            return(None,Ghost(n1+1));
        }};
    let ghost child=k.state();
    let ghost before=k.e.ar;
    let selected=second_trans_goal(k,g,reverse,a);
    proof {
        super::terms::extends(&k.e.ar,&before,&p.tables,child);
        p.rules.extend(&before,&k.e.ar);
        k.e.ar.ext_trans(&before,&old(k).e.ar);
    }
    let second=match selected {
        Some(goal)=>goal,
        None=>{
            assert forall|f:nat| !k.limited() && n1+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
                trans_steps(s,x,g.value(&old(k).e.ar),f);
            }
            return (None,Ghost(n1+1));
        }
    };
    let ghost at1=k.e.ar;
    let (b,Ghost(n2))=expression(k,p,c,second);
    proof{k.e.ar.ext_trans(&at1,&old(k).e.ar);}
    let b=match b{Some(b)=>b,None=>{
            assert forall|f:nat| !k.limited() && n1+n2+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
                assert(eval::expression(child,second.value(&at1),family(),find_rule(),(f-1) as nat) is None);
                trans_steps(s,x,g.value(&old(k).e.ar),f);
            }
            return(None,Ghost(n1+n2+1));
        }};
    let ghost at2=k.e.ar;
    let ghost end=k.state();
    let h=k.infer(if last_first{Inference::Trans(b,a)}else{Inference::Trans(a,b)});
    proof{k.e.ar.ext_trans(&at2,&old(k).e.ar);super::terms::extends(&k.e.ar,&at2,&p.tables,end);p.rules.extend(&at2,&k.e.ar);}
    let h=match h{Some(h)=>h,None=>{
            assert forall|f:nat| !k.limited() && n1+n2+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
                assert(eval::expression(child,second.value(&at1),family(),find_rule(),(f-1) as nat)==Some((end,b as nat)));
                trans_steps(s,x,g.value(&old(k).e.ar),f);
            }
            return(None,Ghost(n1+n2+1));
        }};
    assert forall|f:nat| n1+n2+1<=f implies
        #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==Some((k.state(),h as nat)) by {
        assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
        assert(eval::expression(child,second.value(&at1),family(),find_rule(),(f-1) as nat)==Some((end,b as nat)));
        trans_steps(s,x,g.value(&old(k).e.ar),f);
    }
    (Some(h),Ghost(n1+n2+1))
}

#[verifier::spinoff_prover]
fn eq_mp(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'p'||x.op==b'q',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::from_symbol);hide(eval::ordinary);hide(eval::expression);hide(eval::eq_mp);hide(machine::kernel);hide(machine::records);
    hide(machine::infer);hide(machine::save_term);hide(holtrace_spec::compact::terms::term); hide(holtrace_spec::hol::typing);
    let g=g.exact(&k.e.ar);
    let ghost s=k.state();
    let ghost th=theory_of(k.tab.decls@);
    proof { legal_sane(k.tab.decls@); }
    let eq_first=matches!(g,Goal::Whole(_))==(x.op==b'p');
    let first=match g{Goal::Whole(v) if eq_first=>Goal::Right(v),_=>Goal::Any};
    let (a,Ghost(n1))=expression(k,p,c,first);
    let a=match a{Some(a)=>a,None=>{
            assert forall|f:nat| !k.limited() && n1+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
                reveal(eval::eq_mp);
            }
            return(None,Ghost(n1+1));
        }};
    let ghost mid=k.state();
    let t=conclusion(k,a);
    let ghost before=k.e.ar;
    let second=if eq_first{
        let (l,_,_)=match k.e.ar.dest_eq(t){Some(v)=>v,None=>{
            assert forall|f:nat| !k.limited() && n1+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((mid,a as nat)));
                reveal(eval::ordinary);
                reveal(eval::eq_mp);
            }
            return(None,Ghost(n1+1));
        }};
        proof{eq_shape(th,k.e.ar.mv@[t as int]);}
        Goal::Whole(l)
    }else if let Goal::Whole(v)=g{
        let q=parts::equation(&mut k.e.ar,t,v,Ghost(th));
        proof{k.tables_ext(&before);super::terms::extends(&k.e.ar,&before,&p.tables,mid);p.rules.extend(&before,&k.e.ar);k.e.ar.ext_trans(&before,&old(k).e.ar);}
        match q{Some(q)=>Goal::Whole(q),None=>{
            assert forall|f:nat| !k.limited() && n1+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((mid,a as nat)));
                reveal(eval::ordinary);
                reveal(eval::eq_mp);
            }
            return(None,Ghost(n1+1));
        }}
    }else{Goal::Left(t)};
    let ghost at1=k.e.ar;
    let (b,Ghost(n2))=expression(k,p,c,second);
    proof{k.e.ar.ext_trans(&at1,&old(k).e.ar);}
    let b=match b{Some(b)=>b,None=>{
            assert forall|f:nat| !k.limited() && n1+n2+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((mid,a as nat)));
                assert(eval::expression(mid,second.value(&at1),family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
                reveal(eval::eq_mp);
            }
            return(None,Ghost(n1+n2+1));
        }};
    let ghost at2=k.e.ar;
    let ghost end=k.state();
    let r=k.infer(if eq_first{Inference::EqMp(a,b)}else{Inference::EqMp(b,a)});
    proof{k.e.ar.ext_trans(&at2,&old(k).e.ar);super::terms::extends(&k.e.ar,&at2,&p.tables,end);p.rules.extend(&at2,&k.e.ar);}
    let h=match r{Some(h)=>h,None=>{
            assert forall|f:nat| !k.limited() && n1+n2+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((mid,a as nat)));
                assert(eval::expression(mid,second.value(&at1),family(),find_rule(),(f-1) as nat)==Some((end,b as nat)));
                reveal(eval::ordinary);
                reveal(eval::eq_mp);
            }
            return(None,Ghost(n1+n2+1));
        }};
    assert forall|f:nat| n1+n2+1<=f implies
        #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==Some((k.state(),h as nat)) by{
        assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((mid,a as nat)));
        assert(eval::expression(mid,second.value(&at1),family(),find_rule(),(f-1) as nat)==Some((end,b as nat)));
        reveal(eval::ordinary);
        reveal(eval::eq_mp);
    }
    (Some(h),Ghost(n1+n2+1))
}

#[verifier::spinoff_prover]
fn under(k:&mut Kernel,p:&mut Proofs,c:&mut Input,t:u32,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),t<old(k).e.ar.mv@.len(),
        fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[t as int]),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] scoped(old(k).state(),old(k).e.ar.mv@[t as int],g.value(&old(k).e.ar),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
        && forall|f:nat| out.1@<=f ==> #[trigger]
            scoped(old(k).state(),old(k).e.ar.mv@[t as int],g.value(&old(k).e.ar),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 5nat
{
    hide(eval::expression);hide(machine::kernel);hide(machine::records);hide(holtrace_spec::hol::typing);
    let ghost s=k.state();
    let ghost old_scope=p.tables.scope@;
    p.tables.scope.push(t);
    proof {
        assert(values(&k.e.ar,p.tables.scope@) =~= s.scope.push(k.e.ar.mv@[t as int]));
        let q=machine::State{scope:s.scope.push(k.e.ar.mv@[t as int]),..s};
        k.model=Ghost(q);
        leaf::same_history(q,s);
        assert(sound(q,theory_of(k.tab.decls@)));
    }
    let ghost start=k.state();
    let (h,Ghost(w))=expression(k,p,c,g);
    let h=match h {
        Some(h) => h,
        None => {
            assert forall|f:nat| !k.limited() && w<=f implies
                #[trigger] scoped(s,old(k).e.ar.mv@[t as int],g.value(&old(k).e.ar),f) is None by {
                assert(eval::expression(start,g.value(&old(k).e.ar),family(),find_rule(),f) is None);
            }
            return(None,Ghost(w));
        }
    };
    let ghost child=k.state();
    assert(p.tables.scope@==old_scope.push(t));
    p.tables.scope.pop();
    assert(p.tables.scope@ =~= old_scope);
    proof {
        assert(values(&k.e.ar,old_scope) =~= s.scope);
        k.model=Ghost(machine::State{scope:s.scope,..child});
        leaf::same_history(k.state(),child);
        assert(p.valid(k,c));
    }
    assert forall|f:nat| w<=f implies #[trigger]
        scoped(s,old(k).e.ar.mv@[t as int],g.value(&old(k).e.ar),f)==Some((k.state(),h as nat)) by {
        assert(eval::expression(start,g.value(&old(k).e.ar),family(),find_rule(),f)==Some((child,h as nat)));
    }
    (Some(h),Ghost(w))
}

spec fn scoped(s:machine::State,t:Tm,g:model::Goal,f:nat)->machine::Out<nat> {
    eval::under(s,t,g,|s:machine::State,g:model::Goal|eval::expression(s,g,family(),find_rule(),f))
}
#[verifier::spinoff_prover]
fn deduct(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'z',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::expression);hide(eval::ordinary);hide(eval::deduct);hide(machine::infer);hide(machine::records);hide(machine::kernel);
    let g=g.exact(&k.e.ar);
    let ghost s=k.state();let ghost th=theory_of(k.tab.decls@);
    proof{legal_sane(k.tab.decls@);}
    let mut second=Goal::Any;
    let (a,Ghost(wa))=match g{
        Goal::Whole(t)=>{
            let (l,r,_)=match k.e.ar.dest_eq(t){Some(v)=>v,None=>{
            assert forall|f:nat| !k.limited() && 1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                reveal(eval::ordinary);
                reveal(eval::deduct);
            }
            return(None,Ghost(1));
        }};
            proof{eq_shape(th,k.e.ar.mv@[t as int]);}
            second=Goal::Whole(r);
            under(k,p,c,r,Goal::Whole(l))
        }
        Goal::Left(l)=>expression(k,p,c,Goal::Whole(l)),
        _=>expression(k,p,c,Goal::Any),
    };
    let a=match a{Some(a)=>a,None=>{
            assert forall|f:nat| !k.limited() && wa+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                        match g {
            Goal::Whole(q)=>{
                let term=old(k).e.ar.mv@[q as int];
                assert(scoped(s,eq_r(term),model::Goal::Whole(eq_l(term)),(f-1) as nat) is None);
            }
            Goal::Left(q)=>{
                assert(eval::expression(s,model::Goal::Whole(old(k).e.ar.mv@[q as int]),family(),find_rule(),(f-1) as nat) is None);
            }
            _=>{
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat) is None);
            }
        }
reveal(eval::ordinary);
reveal(eval::deduct);
            }
            return(None,Ghost(wa+1));
        }};
    let ghost child=k.state();let ghost at1=k.e.ar;
    let t=conclusion(k,a);
    let (b,Ghost(wb))=under(k,p,c,t,second);
    proof{k.e.ar.ext_trans(&at1,&old(k).e.ar);}
    let b=match b{Some(b)=>b,None=>{
            assert forall|f:nat| !k.limited() && wa+wb+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                        match g {
            Goal::Whole(q)=>{
                let term=old(k).e.ar.mv@[q as int];
                assert(scoped(s,eq_r(term),model::Goal::Whole(eq_l(term)),(f-1) as nat)==Some((child,a as nat)));
            }
            Goal::Left(q)=>{
                assert(eval::expression(s,model::Goal::Whole(old(k).e.ar.mv@[q as int]),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            }
            _=>{
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            }
        }
assert(scoped(child,at1.mv@[t as int],second.value(&at1),(f-1) as nat) is None);
reveal(eval::ordinary);
reveal(eval::deduct);
            }
            return(None,Ghost(wa+wb+1));
        }};
    let ghost end=k.state();let ghost at2=k.e.ar;
    let h=k.infer(Inference::Deduct(a,b));
    proof{k.e.ar.ext_trans(&at2,&old(k).e.ar);super::terms::extends(&k.e.ar,&at2,&p.tables,end);p.rules.extend(&at2,&k.e.ar);}
    let h=match h{Some(h)=>h,None=>{
            assert forall|f:nat| !k.limited() && wa+wb+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{
                        match g {
            Goal::Whole(q)=>{
                let term=old(k).e.ar.mv@[q as int];
                assert(scoped(s,eq_r(term),model::Goal::Whole(eq_l(term)),(f-1) as nat)==Some((child,a as nat)));
            }
            Goal::Left(q)=>{
                assert(eval::expression(s,model::Goal::Whole(old(k).e.ar.mv@[q as int]),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            }
            _=>{
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            }
        }
assert(scoped(child,at1.mv@[t as int],second.value(&at1),(f-1) as nat)==Some((end,b as nat)));
reveal(eval::ordinary);
reveal(eval::deduct);
            }
            return(None,Ghost(wa+wb+1));
        }};
    assert forall|f:nat| wa+wb+1<=f implies
        #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==Some((k.state(),h as nat)) by {
        match g {
            Goal::Whole(q)=>{
                let term=old(k).e.ar.mv@[q as int];
                assert(scoped(s,eq_r(term),model::Goal::Whole(eq_l(term)),(f-1) as nat)==Some((child,a as nat)));
            }
            Goal::Left(q)=>{
                assert(eval::expression(s,model::Goal::Whole(old(k).e.ar.mv@[q as int]),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            }
            _=>{
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            }
        }
        assert(scoped(child,at1.mv@[t as int],second.value(&at1),(f-1) as nat)==Some((end,b as nat)));
        reveal(eval::ordinary);
        reveal(eval::deduct);
    }
    (Some(h),Ghost(wa+wb+1))
}

/// Consume and save the theorem proved by a complete expression line.
#[verifier::spinoff_prover]
pub(crate) fn proof_line(k:&mut Kernel,p:&mut Proofs,line:&[Symbol])->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).tables_valid(old(k))
    ensures final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar), final(k).tab.decls@==old(k).tab.decls@,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] proof_command(old(k).state(),symbols(line@),family(),find_rule(),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(k).state().types==old(k).state().types && final(p).tables_valid(final(k)) && h<final(k).tab.ths.len() && final(k).state().thms.last()==h as nat &&
            forall|f:nat| out.1@<=f ==>
                #[trigger] proof_command(old(k).state(),symbols(line@),family(),find_rule(),f)==Some(final(k).state())
{
    hide(eval::expression);hide(file::line);hide(machine::kernel);hide(machine::records);
    let mut c=Input::new(line);
    change_cursor(k,&c);
    let ghost start=k.state();
    let (id,Ghost(n))=expression(k,p,&mut c,Goal::Any);
    let id=match id {
        Some(id) => id,
        None => {
            assert forall|f:nat| !k.limited() && n<=f implies
                #[trigger] proof_command(old(k).state(),symbols(line@),family(),find_rule(),f) is None by {
                assert(eval::expression(start,model::Goal::Any,family(),find_rule(),f) is None);
                reveal(file::line);
            }
            return(None,Ghost(n));
        }
    };
    let ghost child=k.state();
    if !c.finished(&p.macros.rows) {
        assert forall|f:nat| n<=f implies
            #[trigger] proof_command(old(k).state(),symbols(line@),family(),find_rule(),f) is None by {
            assert(eval::expression(start,model::Goal::Any,family(),find_rule(),f)==Some((child,id as nat)));
            reveal(file::line);
        }
        return (None,Ghost(n));
    }
    assert(k.state().types =~= old(k).state().types) by {
        assert forall|j:int|0<=j<k.state().types.len() implies #[trigger] k.state().types[j]==old(k).state().types[j] by {
            let t=p.types@[j];assert(t==old(p).types@[j]);
            assert(k.e.ar.tv@[t as int]==k.state().types[j]);
            assert(old(k).e.ar.tv@[t as int]==old(k).state().types[j]);
        }
    }
    k.number(id);
    assert(p.tables_valid(k));
    assert forall|f:nat| n<=f implies
        #[trigger] proof_command(old(k).state(),symbols(line@),family(),find_rule(),f)==Some(k.state()) by {
        assert(eval::expression(start,model::Goal::Any,family(),find_rule(),f)==Some((child,id as nat)));
        reveal(file::line);
    }
    (Some(id),Ghost(n))
}

pub(crate) open spec fn proof_command(s:machine::State,xs:wire::Symbols,u:eval::UseRule,d:eval::FindRule,f:nat)
    ->Option<machine::State>
{
    file::line(s,wire::Command::Proof(xs),|s:machine::State,g:model::Goal| eval::expression(s,g,u,d,f),f)
}

}
