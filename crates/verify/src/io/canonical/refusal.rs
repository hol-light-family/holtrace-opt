use holtrace_spec::{spelling::read, v1};
use vstd::prelude::*;

verus! {

pub(crate) proof fn nonempty(rs:Seq<Seq<u8>>)
    requires v1::validate(rs) is Some
    ensures rs.flatten().len()>0, rs.flatten().last()==10
{
    v1::soundness::decoded_records_are_framed(rs);
    assert(rs.len()>0 && v1::framed(rs[rs.len()-1]));
    assert(rs =~= rs.drop_last().push(rs.last()));
    rs.drop_last().lemma_flatten_push(rs.last());
}

pub(crate) proof fn record_prefix(p:Seq<Seq<u8>>,line:Seq<u8>,rest:Seq<u8>,rs:Seq<Seq<u8>>)
    requires v1::validate(rs) is Some, p.len()==0 || v1::decode(p) is Some,
        rs.flatten()==p.flatten()+line+rest, line.len()>0,
        v1::lf_record(line) || (rest.len()==0 && line.last()!=10)
    ensures p.push(line).is_prefix_of(rs), v1::validate(p.push(line)) is Some
{
    v1::soundness::decoded_record(p,line,rest,rs);
    v1::soundness::valid_prefix(p.push(line),rs);
}
}
