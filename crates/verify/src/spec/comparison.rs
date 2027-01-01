//! Comparison of ordinary files, including refusal and capacity.
pub use crate::proof::comparison::*;
use holtrace_spec::{trace::{Trace,Theory,claims::*},v1};
use crate::{AxiomReadError,CompareError,CompareBothError,Refusal};
use holtrace_spec::trace::{self,axioms::*,comparison::*,state::St,syntax::Name};
use vstd::prelude::*;

verus! {

pub open spec fn read_failure(data:Seq<u8>,e:AxiomReadError,io:bool)->bool {
    match e {
        AxiomReadError::Io(_) => io,
        AxiomReadError::TooManyLines => data.len()>usize::MAX,
        AxiomReadError::Limit(_,c) | AxiomReadError::SyntaxLimit(_,_,c) => c.reached(),
        AxiomReadError::Memory=>false,
        _=> forall|s:St| !#[trigger] ordinary(data,s),
    }
}

pub open spec fn first_missing(asked:Seq<Name>,present:Seq<Name>,n:Name)->bool {
    exists|i:int| 0<=i<asked.len() && #[trigger] asked[i]==n && !present.contains(n)
        && forall|j:int|0<=j<i ==> present.contains(#[trigger] asked[j])
}

pub open spec fn compared_states(input:Seq<u8>,output:Seq<u8>,s:St,t:St)->bool {
    ordinary(input,s) && ordinary(output,t)
}

pub open spec fn ordinary_comparison_with(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>,r:Result<(),CompareError>,input_io:bool,output_io:bool,alpha:bool)->bool {
    match r {
        Ok(())=>compares_with(input,output,asked,alpha),
        Err(CompareError::Input(e))=>read_failure(input,e,input_io),
        Err(CompareError::Output(e))=>read_failure(output,e,output_io),
        Err(CompareError::DefinitionRows(count))=>count>0xffff_fff0 && exists|s:St,t:St| #[trigger] compared_states(input,output,s,t)
            && (s.defs.len()==count || s.tydefs.len()==count || t.defs.len()==count || t.tydefs.len()==count),
        Err(e)=> !compares_with(input,output,asked,alpha) && exists|s:St,t:St| #[trigger] compared_states(input,output,s,t) &&
            match e {
                CompareError::MissingInput(n)=>first_missing(asked,names_for(s,seq![]),n@),
                CompareError::MissingOutput(n)=>first_missing(names_for(s,asked),names_for(t,seq![]),n@),
                CompareError::ExtraOutput(n)=>asked.len()==0 && first_missing(names_for(t,seq![]),names_for(s,seq![]),n@),
                CompareError::Empty=>names_for(s,asked).len()==0 && names_for(t,asked).len()==0,
                CompareError::Different=>!agrees_with(s,t,names_for(s,asked),alpha),
                _=>false,
            },
    }
}

pub open spec fn ordinary_comparison(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>,r:Result<(),CompareError>,input_io:bool,output_io:bool)->bool {
    ordinary_comparison_with(input,output,asked,r,input_io,output_io,false)
}

pub open spec fn buffered_comparison_with(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>,r:Result<(),Refusal>,alpha:bool)->bool {
    match r {
        Ok(())=>compares_with(input,output,asked,alpha),
        Err(reason)=>exists|e:CompareError| #[trigger] ordinary_comparison_with(input,output,asked,Err(e),true,true,alpha)
            && ((reason is Differs)==crate::io::compare::changed(e)),
    }
}

pub open spec fn buffered_comparison(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>,r:Result<(),Refusal>)->bool {
    buffered_comparison_with(input,output,asked,r,false)
}

pub open spec fn both_comparisons(input:Seq<u8>,output:Seq<u8>,asked:Seq<Name>,r:Result<(),CompareBothError>)->bool {
    match r {
        Ok(())=>compares(input,output,asked)&&compares(output,input,asked),
        Err(CompareBothError::Forward(e))=>ordinary_comparison(input,output,asked,Err(e),false,false),
        Err(CompareBothError::Reverse(e))=>compares(input,output,asked)&&ordinary_comparison(output,input,asked,Err(e),false,false),
    }
}

/// On success the selected sequents agree and the output theory is supported
/// by the input. Both claim sets refer to the decoded traces supplied.
pub open spec fn comparison_result(input: Trace, output: Trace, requested: Seq<Name>,
    before: Claims, after: Claims, success: bool) -> bool
{
    &&& replay_claims(input, before)
    &&& replay_claims(output, after)
    &&& success ==> same_theorems(after, before, requested)
    &&& success ==> trace::supports(output, input, requested)
    &&& success ==> exists|theory: Theory| #[trigger] trace::establishes(input, requested, theory)
}

pub open spec fn compared_names(input:Trace, requested:Seq<Name>)->Seq<Name> {
    if requested.len()==0 {v1::names_in(input)} else {requested}
}

/// The original bytes replay and agree on every requested name. An empty
/// request compares all theorem names, which must occur on both sides.
pub open spec fn compared_bytes(input:Seq<u8>,output:Seq<u8>,requested:Seq<Name>)->bool {
    exists|old:Trace,new:Trace,before:Claims,after:Claims| {
        let a=v1::names_in(old);
        let b=v1::names_in(new);
        let ns=compared_names(old,requested);
        &&& #[trigger] v1::decodes_bytes(input,old)
        &&& #[trigger] v1::decodes_bytes(output,new)
        &&& #[trigger] comparison_result(old,new,compared_names(old,requested),before,after,true)
        &&& ns.len()>0
        &&& requested.len()==0 ==> a.to_set()==b.to_set()
    }
}

pub open spec fn replay_claims(trace: Trace, claims: Claims) -> bool {
    holtrace_spec::trace::replay(trace) matches Some(s) && claims == st_claims(s)
}

}
