//! Goal-directed leaves of the proof expression grammar.
use super::history::History;
use super::goals::*;
use super::input::*;
use super::macros::*;
use super::terms::*;
use crate::proof::compact_typing::*;
use holtrace_spec::hol::*;
use holtrace_spec::trace::refine::*;
use crate::kernel::arena::*;
use holtrace_spec::compact::{derived,eval,machine};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

/// The optional term expression is consumed only when this proof rule
/// cannot determine its operand from the goal.
pub fn argument(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,g:Goal,
    Ghost(base):Ghost<machine::State>)->(out:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),g.valid(old(a)),
        x.op==b'r'||x.op==b'u'||x.op==b'b'
    ensures out.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)), final(ms).valid(), final(ms).rows==old(ms).rows,
        final(t).valid(final(a)),final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        out.0 is None && !final(a).full() ==> forall|f:nat,run:eval::Run| out.1@<=f ==> #[trigger]
            eval::ordinary(state(base,old(a),old(t),old(ms),old(c)),x.value(),g.value(old(a)),run,f) is None,
        out.0 matches Some(i) ==> i<final(a).mv@.len() &&
            forall|f:nat,run:eval::Run| out.1@<=f ==> ({
                let step=#[trigger] eval::ordinary(state(base,old(a),old(t),old(ms),old(c)),x.value(),g.value(old(a)),run,f);
                let k=state(base,final(a),final(t),final(ms),final(c));
                let term=final(a).mv@[i as int];
                step == match x.op { b'r'=>derived::refl(k,term), b'b'=>derived::beta(k,term), _=>derived::assume(k,term) }
            }),
        out.0 matches Some(i) ==> forall|theory:Theory|
            #[trigger] sound(state(base,old(a),old(t),old(ms),old(c)),theory) && g.fine(old(a),theory) ==>
            fine(theory,final(a).mv@[i as int]) && sound(state(base,final(a),final(t),final(ms),final(c)),theory)
{
    let selected=match g {
        Goal::Left(i) if x.op!=b'u'=>Some(i),
        Goal::Right(i) if x.op==b'r'=>Some(i),
        Goal::Whole(i) if x.op==b'u'=>Some(i),
        Goal::Whole(i)=>match a.dest_eq(i) {Some((l,_,_))=>Some(l),None=>return(None,Ghost(0nat))},
        _=>None,
    };
    if let Some(i)=selected {
        assert forall|theory:Theory| #[trigger] sound(state(base,a,t,ms,c),theory) && g.fine(a,theory)
            implies fine(theory,a.mv@[i as int]) by {
            if let Goal::Whole(h)=g {
                if x.op!=b'u'{
                    reveal_with_fuel(typing,3);
                    reveal_with_fuel(nameless,3);
                }
            }
        }
        (Some(i),Ghost(0nat))
    } else {
        let ghost start=state(base,a,t,ms,c);
        let (r,Ghost(w))=term(a,t,ms,c,Ghost(base));
        if let Some(i)=r {
            assert(holtrace_spec::compact::terms::term(start,w)==Some((state(base,a,t,ms,c),a.mv@[i as int])));
            assert forall|theory:Theory| #[trigger] sound(start,theory) implies
                fine(theory,a.mv@[i as int]) && sound(state(base,a,t,ms,c),theory) by {
                term_fine(theory,start,w);
            }
        }
        (r,Ghost(w))
    }
}

/// Absolute indices start at zero. Backreferences start at one.
pub(crate) fn reference(ids:&History,x:Symbol,Ghost(s):Ghost<machine::State>)->(r:Option<u32>)
    requires x.op==b'#'||x.op==b'-',s.thms==indices(ids)
    ensures r matches Some(i) ==> ids.ids().contains(i), forall|g:holtrace_spec::compact::goals::Goal,run:eval::Run,f:nat|
        #[trigger] eval::ordinary(s,x.value(),g,run,f)==match r{Some(i)=>Some((s,i as nat)),None=>None}
{
    let n=x.number as usize;
    let i=if x.op==b'#'{n}else{
        if n>ids.len(){return None;}
        ids.len()-n
    };
    if i<ids.len() {assert(s.thms[i as int]==ids.ids()[i as int] as nat);Some(ids.at(i))}else{None}
}

}

verus! {

/// Read-only proof leaves consult the theorem numbers or search by goal.
/// This branch is complete for both forms of theorem reference and recall.
pub(crate) fn select(a:&Arena,ths:&Vec<crate::kernel::rules::XThm>,recent:&History,numbered:&History,
    x:Symbol,g:Goal,Ghost(s):Ghost<machine::State>)->(out:Option<u32>)
    requires a.wf(),a.shapes_view() is Some,g.valid(a),valid_thms(a,ths),x.op==b'#'||x.op==b'-'||x.op==b'.',
        s.thms==indices(numbered),s.recent==indices(recent),machine::kernel(s).ths==statements(a,ths),
        recent.represents(a,statements(a,ths),indices(recent)), numbered.represents(a,statements(a,ths),indices(numbered))
    ensures out matches Some(i) ==> i<ths.len() || (x.op!=b'.' && numbered.ids().contains(i)),
        forall|u:eval::UseRule,d:eval::FindRule,f:nat| f>0 ==>
        #[trigger] eval::from_symbol(s,x.value(),g.value(a),u,d,f)
            ==match out{Some(h)=>Some((s,h as nat)),None=>None}
{
    let r=if x.op==b'.' {recall(a,ths,recent,numbered,g)} else {reference(numbered,x,Ghost(s))};
    assert forall|u:eval::UseRule,d:eval::FindRule,f:nat| f>0 implies
        #[trigger] eval::from_symbol(s,x.value(),g.value(a),u,d,f)
            ==match r{Some(h)=>Some((s,h as nat)),None=>None} by {
        let run=|s:machine::State,g:holtrace_spec::compact::goals::Goal| eval::expression(s,g,u,d,(f-1) as nat);
        if x.op!=b'.'{
            assert(eval::ordinary(s,x.value(),holtrace_spec::compact::goals::exact(g.value(a)),run,f)
                ==match r{Some(h)=>Some((s,h as nat)),None=>None});
        }
    }
    r
}

}

verus! {

pub fn read_number(c:&mut Input,ms:&mut Macros,op:u8,Ghost(s):Ghost<machine::State>)
    ->(out:(Option<u32>,Ghost<nat>))
    requires old(ms).valid(),old(c).valid(&old(ms).rows),
        op==b'&'||op==b'$',s.input==old(c).value(),s.macros==bodies(&old(ms).rows)
    ensures out.0 is Some ==> final(c).remaining(&final(ms).rows)<old(c).remaining(&old(ms).rows),
        final(ms).valid(),final(ms).rows==old(ms).rows,final(c).valid(&final(ms).rows),
        out.0 is None ==> forall|f:nat| out.1@<=f ==> #[trigger] operand_number(s,op,f) is None,
        out.0 matches Some(i) ==> forall|f:nat| out.1@<=f ==> operand_number(s,op,f)
              ==Some((machine::State{input:final(c).value(),..s},i as nat))
    decreases old(c).remaining(&old(ms).rows), 0nat
{
    let (x,Ghost(k))=c.next(ms);
    let x=match x{Some(x)=>x,None=>return(None,Ghost(0nat))};
    let ghost cursor1=c.value();
    if x.op==op {
        assert forall|f:nat| k+1<=f implies operand_number(s,op,f)==Some((machine::State{input:c.value(),..s},x.number as nat)) by{
            holtrace_spec::compact::cursor::next_stable(s.macros,s.input,k,f);
        }
        return (Some(x.number),Ghost(k+1));
    }
    assert forall|f:nat| k<=f implies #[trigger] machine::read(s,f)==Some((machine::State{input:cursor1,..s},x.value())) by {
        holtrace_spec::compact::cursor::next_stable(s.macros,s.input,k,f);
    }
    if x.op!=b'?' {return(None,Ghost(k+1));}
    let call=match c.leave(&ms.rows){Some(call)=>call,None=>return(None,Ghost(k+1))};
    let ghost caller=machine::State{input:c.value(),..s};
    let (x,Ghost(k2))=read_number(c,ms,op,Ghost(caller));
    let x=match x{Some(x)=>x,None=>{
        assert forall|f:nat| k+k2+1<=f implies #[trigger] operand_number(s,op,f) is None by {
            assert(operand_number(caller,op,(f-1) as nat) is None);
        }
        return(None,Ghost(k+k2+1));
    }};
    let ghost child=machine::State{input:c.value(),..s};
    c.restore(&ms.rows,call);
    assert forall|f:nat| k+k2+1<=f implies operand_number(s,op,f)==Some((machine::State{input:c.value(),..s},x as nat)) by{
        holtrace_spec::compact::cursor::next_stable(s.macros,s.input,k,f);
        assert(operand_number(caller,op,(f-1) as nat)==Some((child,x as nat)));
    }
    (Some(x),Ghost(k+k2+1))
}

pub open spec fn operand_number(s:machine::State,op:u8,f:nat)->machine::Out<nat>
    decreases f
{
    if f==0{None}else{
        machine::and_then(machine::read(s,f),|k:machine::State,x:holtrace_spec::compact::wire::Symbol|
            if x.op==op{Some((k,x.number))}else if x.op==b'?'{
                machine::argument(k,|k:machine::State|operand_number(k,op,(f-1) as nat))
            }else{None})
    }
}

pub proof fn operand_type(s:machine::State,f:nat)
    ensures holtrace_spec::compact::terms::ty(s,f)==machine::and_then(operand_number(s,b'&',f),
        |k:machine::State,i:nat| machine::get(k,k.types,i as int)),
        operand_number(s,b'$',f)==holtrace_spec::compact::terms::hyp_number(s,f),
        forall|op:u8| (op==b'&'||op==b'$') ==> match #[trigger] operand_number(s,op,f){
            Some((k,_))=>k==(machine::State{input:k.input,..s}),None=>true,
        }
    decreases f
{
    if f>0 {
        if let Some((k,x))=machine::read(s,f) {
            if x.op==b'?' {
                if let Some((_,c))=holtrace_spec::compact::cursor::leave(k.input){
                    operand_type(machine::State{input:c,..k},(f-1) as nat);
                }
            }
        }
    }
}

}
