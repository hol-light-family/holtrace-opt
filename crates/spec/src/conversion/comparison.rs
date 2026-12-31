//! Proof that a file and its conversion to HOLTrace-c and back pass the comparison of
//! `trace/comparison.rs`, in both directions.
use super::lossless::*;
use super::file::*;
use crate::{compact, trace::{self,comparison::*, state::*, syntax::*}, v1};
use vstd::prelude::*;

verus! {

proof fn names(s:St,t:St)
    requires same_exports(s,t)
    ensures names_for(s,seq![]).to_set().subset_of(names_for(t,seq![]).to_set())
{
    let (a,b)=(names_for(s,seq![]),names_for(t,seq![]));
    assert forall|n:Name|a.to_set().contains(n) implies #[trigger] b.to_set().contains(n) by {
        let i=choose|i:int|0<=i<a.len() && a[i]==n;
        assert(s.names.to_set().contains(s.names[i]));
        let j=choose|j:int|0<=j<t.names.len() && t.names[j]==s.names[i];
        assert(b[j]==n);
    }
}

proof fn agreement(s:St,t:St,asked:Seq<Name>)
    requires same_exports(s,t), names_for(s,asked).len()>0,
        forall|i:int| 0<=i<asked.len() ==> has_name(s,#[trigger] asked[i])
    ensures accepts(s,t,asked)
{
    let ns=names_for(s,asked);
    let selected=Seq::new(ns.len(), |i:int| {
        let j=choose|j:int|0<=j<s.names.len() && (#[trigger] s.names[j]).0==ns[i];
        s.names[j]
    });
    assert forall|i:int|0<=i<ns.len() implies (#[trigger] selected[i]).0==ns[i] &&
        s.names.contains(selected[i]) && t.names.contains(selected[i]) by {
        if asked.len()==0 {assert(ns[i]==s.names[i].0);}
        assert(has_name(s,ns[i]));
        assert(s.names.to_set().contains(selected[i]));
    }
    let id=Seq::new(s.axioms.len(),|i:int|i);
    assert(trace::part_by(t.axioms,s.axioms,id));
    assert(trace::part(t.axioms,s.axioms));
    assert(trace::select(s,ns,selected));
    assert(trace::select(t,ns,selected));
    let m=selected_symbols(t,selected);
    assert(t.defs.filter(trace::reach::dm(m))==s.defs.filter(trace::reach::dm(m)));
    assert(t.tydefs.filter(trace::reach::tm_(m))==s.tydefs.filter(trace::reach::tm_(m)));
    assert(agrees(s,t,ns));
    if asked.len()==0 {
        names(s,t); names(t,s);
        assert(names_for(s,asked).to_set() =~= names_for(t,asked).to_set());
    }
}

/// Any successfully expanded compact conversion passes ordinary comparison
/// in both directions for all named theorems of the source.
#[verifier::spinoff_prover]
pub proof fn round_trip_compares(source:Seq<u8>, compact:Seq<u8>, output:Seq<u8>,
    claimed:bool, input:St, evaluated:St)
    requires converts(source,compact), v1::replays_bytes(source,input), input.names.len()>0,
        compact::file::validates(compact,evaluated), expansion(output,claimed,evaluated)
    ensures compares(source,output,seq![]), compares(output,source,seq![])
{
    hide(v1::validate); hide(v1::decode); hide(compact::file::validates);
    hide(compact::file::evaluate); hide(compact::wire::parses);
    hide(compact::machine::kernel); hide(trace::replay); hide(agrees);
    hide(accepts); hide(converts); hide(trace::select);
    decided(source,compact,input,evaluated);
    let rs=choose|rs:Seq<Seq<u8>>| rs.len()>0 && rs[0]==v1::header_bytes(claimed) &&
        rs.flatten()==output && (#[trigger] v1::validate(rs) matches Some(u) &&
            u==(St{tys:u.tys,tms:u.tms,..evaluated}));
    let out=v1::validate(rs)->Some_0;
    assert(v1::replays_bytes(output,out));
    assert(same_exports(input,out));
    let n=input.names[0];
    assert(input.names.to_set().contains(n));
    assert(out.names.contains(n));
    agreement(input,out,seq![]);
    agreement(out,input,seq![]);
    assert(trace::axioms::ordinary(source,input));
    assert(trace::axioms::ordinary(output,out));
    assert(compares(source,output,seq![]));
    assert(compares(output,source,seq![]));
}

}
