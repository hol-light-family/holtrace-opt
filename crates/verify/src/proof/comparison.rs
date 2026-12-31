//! Why equality of ordinary comparison rows establishes the HOL claims.
use crate::spec::*;
use holtrace_spec::trace::{self,axioms::*,comparison::*,state::St,syntax::Name};
use vstd::prelude::*;

verus! {

proof fn step_names(s:St,l:trace::Line)
    requires trace::step(s,l) is Some
    ensures names_for(trace::step(s,l)->Some_0,seq![]) ==
        match l {trace::Line::Name(n,_)=>names_for(s,seq![]).push(n),_=>names_for(s,seq![])}
{
    if let trace::Line::Name(n,i)=l {
        assert(names_for(trace::step(s,l)->Some_0,seq![]) =~= names_for(s,seq![]).push(n));
    } else {match l {trace::Line::TyDef(..)=>{},_=>{}}}
}

proof fn recorded_names(t:trace::Trace)
    requires trace::replay(t) is Some
    ensures holtrace_spec::v1::names_in(t)==names_for(trace::replay(t)->Some_0,seq![])
    decreases t.len()
{
    if t.len()==0 {assert(names_for(trace::state::init(),seq![]) =~= Seq::<Name>::empty());}
    else {
        recorded_names(t.drop_last());
        step_names(trace::replay(t.drop_last())->Some_0,t.last());
    }
}

/// A positive ordinary comparison establishes the selected input sequents in
/// the output theory with the permitted axioms and definitions.
pub proof fn comparison_supports(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>)
    requires compares(input,output,asked)
    ensures compared_bytes(input,output,asked)
{
    let (s,t)=choose|s:St,t:St|#[trigger] ordinary(input,s) && #[trigger] ordinary(output,t) && #[trigger] accepts(s,t,asked);
    let a=choose|a:Seq<Seq<u8>>|#[trigger] holtrace_spec::v1::validate(a)==Some(s) && a.flatten()==input;
    let b=choose|b:Seq<Seq<u8>>|#[trigger] holtrace_spec::v1::validate(b)==Some(t) && b.flatten()==output;
    let old=holtrace_spec::v1::decode(a)->Some_0.1;
    let new=holtrace_spec::v1::decode(b)->Some_0.1;
    assert(holtrace_spec::v1::decodes_bytes(input,old));
    assert(holtrace_spec::v1::decodes_bytes(output,new));
    let before=trace::soundness::run_good(old);
    let after=trace::soundness::run_good(new);
    recorded_names(old); recorded_names(new);
    let ns=names_for(s,asked);
    agreement_supports(s,t,ns,after);
    let tb=choose|v:trace::Theory| #[trigger] trace::holds(s,ns,v);
    let ta=choose|v:trace::Theory| #[trigger] trace::holds(t,ns,v) && trace::within(v,tb);
    trace::agree::within_same(t,s,after,before,ns,ta,tb);
    assert(trace::establishes(old,ns,tb));
    assert(trace::supports(new,old,ns)) by {
        assert forall|v:trace::Theory| #[trigger] trace::establishes(old,ns,v) implies
            exists|u:trace::Theory| #[trigger] trace::establishes(new,ns,u) && trace::within(u,v) by {
            let u=choose|u:trace::Theory| #[trigger] trace::holds(t,ns,u) && trace::within(u,v);
            assert(trace::establishes(new,ns,u));
        }
    }
    let p=trace::claims::st_claims(s);let q=trace::claims::st_claims(t);
    assert(comparison_result(old,new,ns,p,q,true));
    assert(compared_names(old,asked)==ns);
    assert(compared_bytes(input,output,asked));
}

}
