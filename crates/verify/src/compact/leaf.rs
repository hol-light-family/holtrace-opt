//! Execute compact REFL, ASSUME and BETA in the ordinary kernel. Compact
//! BETA specializes the primitive self-application rule when its argument
//! differs from the bound variable.
use super::goals::*;
use super::input::*;
use super::kernel::*;
use super::macros::*;
use super::{numeral,operand};
use super::terms::*;
use crate::proof::compact_typing::*;
use crate::kernel::arena::*;
use holtrace_spec::compact::{derived,eval,machine};
use holtrace_spec::conversion::encode::*;
use holtrace_spec::hol::*;
use holtrace_spec::trace::{refine::*, syntax::*};
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
fn beta(k:&mut Kernel,t:u32)->(r:Option<u32>)
    requires old(k).wf(),t<old(k).e.ar.mv@.len(),fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[t as int])
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r is None && !final(k).limited() ==> derived::beta(old(k).state(),old(k).e.ar.mv@[t as int]) is None,
        r matches Some(i) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && i<final(k).tab.ths.len() && final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) && derived::beta(old(k).state(),old(k).e.ar.mv@[t as int])==Some((final(k).state(),i as nat))
{
    hide(derived::inst); hide(machine::save_term); hide(machine::infer);
    hide(machine::records); hide(machine::kernel);
    let (f,x)=match k.e.ar.node(t){TmNode::Comb(f,x)=>(f,x),_=>return None};
    let var=match k.e.ar.node(f){TmNode::Abs(v,_)=>v,_=>return None};
    let ghost theory=theory_of(k.tab.decls@);
    let ghost value=k.e.ar.mv@[t as int];
    let ghost fun=k.e.ar.mv@[f as int];
    let ghost variable=k.e.ar.mv@[var as int];
    let ghost argument=k.e.ar.mv@[x as int];
    proof {
        reveal_with_fuel(nameless,2);
        reveal_with_fuel(typing,2);
        abs_fine(theory,fun->Abs_0,fun->Abs_1,*fun->Abs_2);
        k.e.ar.inj(var as int,x as int);
    }
    let redex=numeral::apply(&mut k.e.ar,f,var);
    proof { k.tables_ext(&old(k).e.ar); }
    let redex=redex?;
    proof {
        let s=old(k).state();
        assert(machine::apply(s,fun,variable)==Some((s,k.e.ar.mv@[redex as int])));
        type_same(theory,fun);
        type_same(theory,variable);
        let ft=type_of(fun);
        if is_fun(ft){assert(ft->App_1 =~= seq![dom(ft),cod(ft)]);}
        assert(fine(theory,k.e.ar.mv@[redex as int]));
    }
    let ghost old1=k.e.ar;
    let r=k.save_term(redex)?;
    let h=k.infer(Inference::Beta(r));
    proof {k.e.ar.ext_trans(&old1,&old(k).e.ar);}
    let h=match h{Some(h)=>h,None=>{proof{reveal(derived::beta);}return None;}};
    if var==x{proof{reveal(derived::beta);} return Some(h); }
    let ghost old2=k.e.ar;
    let ps=vec![(var,x)];
    proof{assert(crate::kernel::ops::sv(k.e.ar.mv@,ps@) =~= seq![(variable,argument)]);}
    let r=super::lemma::apply::inst(k,h,&ps);
    proof {k.e.ar.ext_trans(&old2,&old(k).e.ar);reveal(derived::beta);}
    r
}

pub(crate) proof fn same_history(a:machine::State,b:machine::State)
    requires a.history==b.history
    ensures machine::kernel(a)==machine::kernel(b)
{}

#[verifier::spinoff_prover]
pub(crate) fn primitive(k:&mut Kernel,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,g:Goal)
    ->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(t).valid(&old(k).e.ar),old(ms).valid(),old(c).valid(&old(ms).rows),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@)),
        old(k).state()==state(old(k).state(),&old(k).e.ar,old(t),old(ms),old(c)),
        sound(old(k).state(),theory_of(old(k).tab.decls@)),
        x.op==b'r'||x.op==b'u'||x.op==b'b'
    ensures out.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(t).valid(&final(k).e.ar),final(ms).valid(),final(ms).rows==old(ms).rows,final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        out.0 is None && !final(k).limited() ==> forall|u:eval::UseRule,d:eval::FindRule,f:nat| out.1@<=f ==> #[trigger]
            eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),u,d,f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() && final(k).state()==state(final(k).state(),&final(k).e.ar,final(t),final(ms),final(c))
            && sound(final(k).state(),theory_of(final(k).tab.decls@))
            && final(k).state().size==old(k).state().size && final(k).state().recent==old(k).state().recent
            && final(k).state().mp==old(k).state().mp && final(k).state().rules==old(k).state().rules
            && final(k).state().thms==old(k).state().thms && final(k).state().types==old(k).state().types
            && forall|u:eval::UseRule,d:eval::FindRule,f:nat| out.1@<=f ==>
            #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),u,d,f)==Some((final(k).state(),h as nat))
{
    hide(eval::from_symbol); hide(eval::ordinary); hide(derived::refl); hide(derived::assume);
    hide(derived::beta); hide(machine::save_term); hide(machine::infer); hide(machine::records);
    hide(machine::kernel);
    let ghost s=k.state();
    let exact=g.exact(&k.e.ar);
    let (v,Ghost(w))=operand::argument(&mut k.e.ar,t,ms,c,x,exact,Ghost(s));
    proof {
        k.tables_ext(&old(k).e.ar);
        k.model=Ghost(state(s,&k.e.ar,t,ms,c));
        same_history(k.state(),s);
        assert(k.wf());
    }
    let v=match v{Some(v)=>v,None=>{
        assert forall|u:eval::UseRule,d:eval::FindRule,f:nat| !k.limited() && w+1<=f implies #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),u,d,f) is None by{
            let run=|z:machine::State,g:holtrace_spec::compact::goals::Goal|eval::expression(z,g,u,d,(f-1) as nat);
            assert(eval::ordinary(s,x.value(),exact.value(&old(k).e.ar),run,f) is None);reveal(eval::from_symbol);reveal(eval::ordinary);
        }
        return(None,Ghost(w+1));
    }};
    let ghost mid=*k;
    let r=if x.op==b'b'{beta(k,v)}else{
        let saved=match k.save_term(v){Some(o)=>o,None=>return(None,Ghost(w+1))};
        k.infer(if x.op==b'r'{Inference::Refl(saved)}else{Inference::Assume(saved)})
    };
    proof {
        k.e.ar.ext_trans(&mid.e.ar,&old(k).e.ar);
        super::terms::extends(&k.e.ar,&mid.e.ar,t,mid.state());
        assert(t.valid(&k.e.ar));
        if r is Some {
            assert(k.state()==(machine::State{history:k.state().history,..mid.state()}));
            assert(state(k.state(),&k.e.ar,t,ms,c)==k.state());
            assert(sound(k.state(),theory_of(k.tab.decls@)));
        }
        if let Some(h)=r {
            assert forall|u:eval::UseRule,d:eval::FindRule,f:nat| w+1<=f implies
                #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),u,d,f)==Some((k.state(),h as nat)) by {
                let run=|s:machine::State,g:holtrace_spec::compact::goals::Goal|eval::expression(s,g,u,d,(f-1) as nat);
                reveal(derived::refl); reveal(derived::assume); reveal(eval::from_symbol);
                assert(eval::ordinary(s,x.value(),exact.value(&old(k).e.ar),run,f)==Some((k.state(),h as nat)));
            }
        }
    }
    proof { if r is None {
        assert forall|u:eval::UseRule,d:eval::FindRule,f:nat| !k.limited() && w+1<=f implies #[trigger] eval::from_symbol(s,x.value(),g.value(&old(k).e.ar),u,d,f) is None by{
            let run=|z:machine::State,g:holtrace_spec::compact::goals::Goal|eval::expression(z,g,u,d,(f-1) as nat);
            assert(eval::ordinary(s,x.value(),exact.value(&old(k).e.ar),run,f) is None) by{if x.op==b'r'{reveal(derived::refl);}else if x.op==b'u'{reveal(derived::assume);}}
            reveal(eval::from_symbol);reveal(eval::ordinary);
        }
    }}
    (r,Ghost(w+1))
}

}

verus! {

/// The read-only leaves and the three goal-directed term inferences share
/// the ordinary kernel's theorem and syntax tables.
pub(crate) fn accepts(op:u8)->(r:bool)
    ensures r==matches!(op,b'#'|b'-'|b'.'|b'r'|b'u'|b'b')
{ matches!(op,b'#'|b'-'|b'.'|b'r'|b'u'|b'b') }

pub(crate) fn from_symbol(k:&mut Kernel,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(t).valid(&old(k).e.ar),old(ms).valid(),old(c).valid(&old(ms).rows),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@)),
        old(k).state()==state(old(k).state(),&old(k).e.ar,old(t),old(ms),old(c)),
        sound(old(k).state(),theory_of(old(k).tab.decls@)),
        matches!(x.op,b'#'|b'-'|b'.'|b'r'|b'u'|b'b')
    ensures out.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(t).valid(&final(k).e.ar),final(ms).valid(),final(ms).rows==old(ms).rows,final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        out.0 is None && !final(k).limited() ==> forall|u:eval::UseRule,d:eval::FindRule,f:nat| out.1@<=f ==> #[trigger]
            eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),u,d,f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() && final(k).state()==state(final(k).state(),&final(k).e.ar,final(t),final(ms),final(c))
            && sound(final(k).state(),theory_of(final(k).tab.decls@))
            && final(k).state().size==old(k).state().size && final(k).state().recent==old(k).state().recent
            && final(k).state().mp==old(k).state().mp && final(k).state().rules==old(k).state().rules
            && final(k).state().thms==old(k).state().thms && final(k).state().types==old(k).state().types
            && forall|u:eval::UseRule,d:eval::FindRule,f:nat| out.1@<=f ==>
            #[trigger] eval::from_symbol(old(k).state(),x.value(),g.value(&old(k).e.ar),u,d,f)==Some((final(k).state(),h as nat))
{
    if matches!(x.op,b'#'|b'-'|b'.') {
        assert(statements(&k.e.ar,&k.tab.ths) =~= k.tab.st@.ths);
        proof { reveal(Kernel::histories); }
        let result=operand::select(&k.e.ar,&k.tab.ths,&k.recent,&k.numbered,x,g,Ghost(k.state()));
        match result {Some(h) if (h as usize)>=k.tab.ths.len()=>(None,Ghost(0nat)),_=>(result,Ghost(1nat))}
    } else {primitive(k,t,ms,c,x,g)}
}

}
