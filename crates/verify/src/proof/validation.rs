//! Record-boundary facts for ordinary file validation.
use holtrace_spec::{trace::{state::St, syntax::Name, Trace}, v1};
use holtrace_spec::compact::wire::HEADER;
use vstd::{prelude::*, string::*};

verus! {

/// An accepted byte sequence ends at a record boundary.
pub(crate) proof fn accepted_ends_in_lf(data: Seq<u8>, ns: Seq<Name>, s: St)
    requires v1::accepts_bytes(data, ns, s)
    ensures data.len() > 0 && data.last() == 10
{
    let rs = choose|rs: Seq<Seq<u8>>| #[trigger] v1::accepts(rs, ns, s) && rs.flatten() == data;
    holtrace_spec::v1::soundness::decoded_records_are_framed(rs);
    assert(rs.len() > 0);
    let last = rs.last();
    assert(v1::framed(rs[rs.len()-1]));
    assert(rs =~= rs.drop_last().push(last));
    rs.drop_last().lemma_flatten_push(last);
    assert(data.last() == last.last());
}

pub(crate) proof fn empty_ordinary(data: Seq<u8>, ns: Seq<Name>)
    requires data.len() == 0
    ensures !HEADER.spec_bytes().is_prefix_of(data),
        forall|s: St| !#[trigger] v1::accepts_bytes(data, ns, s)
{
    reveal_strlit("HOLTrace-c ");
    is_ascii_spec_bytes(HEADER);
    assert forall|s: St| !#[trigger] v1::accepts_bytes(data, ns, s) by {
        if v1::accepts_bytes(data, ns, s) { accepted_ends_in_lf(data, ns, s); }
    }
}

/// No LF occurs in the compact format marker, so looking at the first
/// record decides whether the complete stream starts with that marker.
pub(crate) proof fn compact_prefix(header: Seq<u8>, rest: Seq<u8>, found: bool)
    requires header.len() > 0,
        v1::lf_record(header) || rest.len() == 0,
        found == (HEADER.spec_bytes().len() <= header.len() && forall|i: int|
            0 <= i < HEADER.spec_bytes().len() ==> #[trigger] header[i] == HEADER.spec_bytes()[i])
    ensures found == HEADER.spec_bytes().is_prefix_of(header + rest)
{
    let prefix = HEADER.spec_bytes();
    let data = header + rest;
    if found {
        assert(prefix =~= data.take(prefix.len() as int)) by {
            assert forall|i: int| 0 <= i < prefix.len() implies prefix[i] == data[i] by {
                assert(data[i] == header[i]);
            }
        }
    } else if prefix.is_prefix_of(data) {
        if header.len() < prefix.len() {
            let j = header.len() - 1;
            reveal_strlit("HOLTrace-c ");
            is_ascii_spec_bytes(HEADER);
            assert(prefix[j] == HEADER@[j] as u8);
            assert forall|i: int| 0 <= i < HEADER@.len() implies #[trigger] HEADER@[i] != '\n' by {}
            assert(data[j] == header.last() && data[j] == prefix[j]);
        }
        assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] header[i] == prefix[i] by {
            assert(data[i] == prefix[i] && data[i] == header[i]);
        }
    }
}

pub(crate) proof fn empty_decoding(data:Seq<u8>)
    requires data.len()==0
    ensures forall|t:Trace| !#[trigger] v1::decodes_bytes(data,t)
{
    assert forall|t:Trace| !#[trigger] v1::decodes_bytes(data,t) by {
        if v1::decodes_bytes(data,t) {
            let rs=choose|rs:Seq<Seq<u8>>| (#[trigger] v1::decode(rs) matches Some((_,u)) && u==t) && rs.flatten()==data;
            v1::soundness::decoded_records_are_framed(rs);
            assert(rs.len()>0 && v1::framed(rs.last()));
            assert(rs =~= rs.drop_last().push(rs.last()));
            rs.drop_last().lemma_flatten_push(rs.last());
        }
    }
}

pub(crate) proof fn bad_header(header:Seq<u8>,rest:Seq<u8>)
    requires header.len()>0, v1::lf_record(header) || (rest.len()==0 && header.last()!=10),
        v1::header(header) is None
    ensures forall|t:Trace| !#[trigger] v1::decodes_bytes(header+rest,t)
{
    let original=header+rest;
    assert forall|t:Trace| !#[trigger] v1::decodes_bytes(original,t) by {
        if v1::decodes_bytes(original,t) {
            let rs=choose|rs:Seq<Seq<u8>>| (#[trigger] v1::decode(rs) matches Some((_,u)) && u==t) && rs.flatten()==original;
            v1::soundness::decoded_record(seq![],header,rest,rs);
        }
    }
}

}
