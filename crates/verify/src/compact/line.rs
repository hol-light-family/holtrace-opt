//! Run a complete compact term or digits declaration and require the
//! expression to consume the line, including pending macro bodies.
use super::input::*;
use super::macros::*;
use super::terms::*;
use crate::kernel::arena::*;
use holtrace_spec::compact::{cursor,eval,file,machine,wire};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn model(base:machine::State,a:&Arena,t:&Tables,ms:&Macros)->machine::State {
    machine::State{macros:bodies(&ms.rows),..t.apply(a,base)}
}

/// The public line methods reset the cursor at the following command. A
/// line's final cursor can still have completed frames when it returns.
pub open spec fn same_after_line(model:machine::State, result:machine::State)->bool {
    model == machine::State{input:model.input,..result}
    && cursor::finished(result.macros,result.input)
}

#[verifier::spinoff_prover]
proof fn term_command(s:machine::State,xs:wire::Symbols,child:machine::State,v:Tm,f:nat,run:eval::Run)
    requires holtrace_spec::compact::terms::term(machine::State{input:cursor::start(xs),..s},f)==Some((child,v)),
        cursor::finished(child.macros,child.input)
    ensures file::line(s,wire::Command::Term(xs),run,f)==Some(machine::State{terms:child.terms.push(v),..child})
{}

#[verifier::spinoff_prover]
proof fn digits_command(s:machine::State,xs:wire::Symbols,s1:machine::State,s2:machine::State,child:machine::State,
    z:Tm,o:Tm,e:Tm,f:nat,run:eval::Run)
    requires s.digits is None,
        holtrace_spec::compact::terms::term(machine::State{input:cursor::start(xs),..s},f)==Some((s1,z)),
        holtrace_spec::compact::terms::term(s1,f)==Some((s2,o)),
        holtrace_spec::compact::terms::term(s2,f)==Some((child,e)),
        cursor::finished(child.macros,child.input)
    ensures file::line(s,wire::Command::Digits(xs),run,f)==Some(machine::State{digits:Some((z,o,e)),..child})
{}

#[verifier::spinoff_prover]
pub fn term_line(a:&mut Arena,t:&mut Tables,ms:&mut Macros,line:&[Symbol],Ghost(base):Ghost<machine::State>)
    ->(out:(Option<u32>,Ghost<nat>,Ghost<cursor::Cursor>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid()
    ensures final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        out.0 is None && !final(a).full() ==> forall|f:nat,run:eval::Run| out.1@<=f ==>
            #[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Term(symbols(line@)),run,f) is None,
        out.0 matches Some(i) ==> i<final(a).mv@.len() && final(t).terms@.last()==i
            && forall|f:nat,run:eval::Run| out.1@<=f ==> ({
                let r=#[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Term(symbols(line@)),run,f);
                r is Some && r->Some_0.input == out.2@ && same_after_line(model(base,final(a),final(t),final(ms)),r->Some_0)
            })
{
    let mut c=Input::new(line);
    let (id,Ghost(w))=term(a,t,ms,&mut c,Ghost(base));
    let id=match id{Some(id)=>id,None=>return (None,Ghost(w),Ghost(base.input))};
    let ghost child=state(base,a,t,ms,&c);
    if !c.finished(&ms.rows){
        assert forall|f:nat,run:eval::Run| w<=f implies #[trigger]
            file::line(model(base,old(a),old(t),old(ms)),wire::Command::Term(symbols(line@)),run,f) is None by{
            let start=machine::State{input:cursor::start(symbols(line@)),..model(base,old(a),old(t),old(ms))};
            assert(holtrace_spec::compact::terms::term(start,f)==Some((child,a.mv@[id as int])));
        }
        return(None,Ghost(w),Ghost(base.input));
    }
    let ghost ts=t.terms@;
    t.terms.push(id);
    assert(values(a,t.terms@) =~= values(a,ts).push(a.mv@[id as int]));
    assert forall|f:nat,run:eval::Run| w<=f implies ({
        let r=#[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Term(symbols(line@)),run,f);
        r is Some && r->Some_0.input == child.input && same_after_line(model(base,a,t,ms),r->Some_0)
    }) by {
        term_command(model(base,old(a),old(t),old(ms)),symbols(line@),child,a.mv@[id as int],f,run);
    }
    (Some(id),Ghost(w),Ghost(child.input))
}

#[verifier::spinoff_prover]
pub fn digits_line(a:&mut Arena,t:&mut Tables,ms:&mut Macros,line:&[Symbol],Ghost(base):Ghost<machine::State>)
    ->(out:(bool,Ghost<nat>,Ghost<cursor::Cursor>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid()
    ensures final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        !out.0 && !final(a).full() ==> forall|f:nat,run:eval::Run| out.1@<=f ==>
            #[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f) is None,
        out.0 ==> forall|f:nat,run:eval::Run| out.1@<=f ==> ({
            let r=#[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f);
            r is Some && r->Some_0.input == out.2@ && same_after_line(model(base,final(a),final(t),final(ms)),r->Some_0)
        })
{
    if t.digits.is_some(){return(false,Ghost(0nat),Ghost(base.input));}
    let mut c=Input::new(line);
    let ghost s0=state(base,a,t,ms,&c);
    let (z,Ghost(w0))=term(a,t,ms,&mut c,Ghost(base));
    let z=match z{Some(z)=>z,None=>{
        assert forall|f:nat,run:eval::Run| !a.full() && w0<=f implies #[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f) is None by{
            assert(holtrace_spec::compact::terms::term(s0,f) is None);
        }
        return(false,Ghost(w0),Ghost(base.input));
    }};
    let ghost a0=*a;
    let ghost s1=state(base,a,t,ms,&c);
    let (o,Ghost(w1))=term(a,t,ms,&mut c,Ghost(base));
    proof {a.ext_trans(&a0,old(a));}
    let o=match o{Some(o)=>o,None=>{
        assert forall|f:nat,run:eval::Run| !a.full() && w0+w1<=f implies #[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f) is None by{
            assert(holtrace_spec::compact::terms::term(s0,f)==Some((s1,a0.mv@[z as int])));assert(holtrace_spec::compact::terms::term(s1,f) is None);
        }
        return(false,Ghost(w0+w1),Ghost(base.input));
    }};
    let ghost a1=*a;
    let ghost s2=state(base,a,t,ms,&c);
    let (e,Ghost(w2))=term(a,t,ms,&mut c,Ghost(base));
    proof {a.ext_trans(&a1,old(a));}
    let e=match e{Some(e)=>e,None=>{
        assert forall|f:nat,run:eval::Run| !a.full() && w0+w1+w2<=f implies #[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f) is None by{
            assert(holtrace_spec::compact::terms::term(s0,f)==Some((s1,a0.mv@[z as int])));assert(holtrace_spec::compact::terms::term(s1,f)==Some((s2,a1.mv@[o as int])));assert(holtrace_spec::compact::terms::term(s2,f) is None);
        }
        return(false,Ghost(w0+w1+w2),Ghost(base.input));
    }};
    let ghost child=state(base,a,t,ms,&c);
    if !c.finished(&ms.rows){
        assert forall|f:nat,run:eval::Run| w0+w1+w2<=f implies #[trigger]
            file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f) is None by {
            assert(holtrace_spec::compact::terms::term(s0,f)==Some((s1,a0.mv@[z as int])));
            assert(holtrace_spec::compact::terms::term(s1,f)==Some((s2,a1.mv@[o as int])));
            assert(holtrace_spec::compact::terms::term(s2,f)==Some((child,a.mv@[e as int])));
        }
        return(false,Ghost(w0+w1+w2),Ghost(base.input));
    }
    t.digits=Some([z,o,e]);
    assert forall|f:nat,run:eval::Run| w0+w1+w2<=f implies ({
        let r=#[trigger] file::line(model(base,old(a),old(t),old(ms)),wire::Command::Digits(symbols(line@)),run,f);
        r is Some && r->Some_0.input == child.input && same_after_line(model(base,a,t,ms),r->Some_0)
    }) by {
        assert(holtrace_spec::compact::terms::term(s0,f)==Some((s1,a0.mv@[z as int])));
        assert(holtrace_spec::compact::terms::term(s1,f)==Some((s2,a1.mv@[o as int])));
        assert(holtrace_spec::compact::terms::term(s2,f)==Some((child,a.mv@[e as int])));
        digits_command(model(base,old(a),old(t),old(ms)),symbols(line@),s1,s2,child,
            a0.mv@[z as int],a1.mv@[o as int],a.mv@[e as int],f,run);
    }
    (true,Ghost(w0+w1+w2),Ghost(child.input))
}

}
