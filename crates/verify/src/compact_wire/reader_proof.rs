#[cfg(verus_keep_ghost)]
use holtrace_spec::compact::wire as grammar;
use vstd::prelude::*;

verus! {

pub(crate) proof fn complete_record(payload: Seq<u8>)
    requires forall|i: int| 0 <= i<payload.len() ==> #[trigger] payload[i] != 10
    ensures holtrace_spec::spelling::read::lf_record(payload.push(10u8))
{}

pub(crate) proof fn reject_before_lf(bytes: Seq<u8>)
    requires bytes.len() == 0 || bytes.last() != 10
    ensures forall|f: grammar::File| !#[trigger] grammar::parses(bytes, f)
{
    assert forall|f: grammar::File| !#[trigger] grammar::parses(bytes, f) by {
        if grammar::parses(bytes, f) { grammar::parsed_ends_in_lf(bytes, f); }
    }
}

}
