//! Soundness for HOLTrace 1 files: every named theorem of an accepted file is
//! derivable from the declarations in the file. The main result is
//! `v1_bytes_sound`. The other lemmas show that the bytes determine the lines, so
//! that a checker can read a file step by step.
use crate::trace::soundness::*;
use crate::trace::*;
use crate::hol::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::trace::sound::*;
use vstd::prelude::*;

verus! {
/// Every inference in a valid v1 file follows from its listed declarations.
pub proof fn v1_sound(records: Seq<Seq<u8>>) -> (ds: Seq<Decl>)
    requires crate::v1::validate(records) is Some
    ensures ({
        let s = crate::v1::validate(records)->Some_0;
        legal(ds) && listed(s, ds) && good(s, ds) && crate::trace::claims::justifies(ds, crate::trace::claims::st_claims(s))
    })
{
    let ds = run_good(crate::v1::decode(records)->Some_0.1);
    crate::trace::sound::good_justifies(crate::v1::validate(records)->Some_0, ds);
    ds
}
pub proof fn v1_bytes_sound(file: Seq<u8>, requested: Seq<Seq<u8>>, s: St) -> (ds: Seq<Decl>)
    requires crate::v1::accepts_bytes(file, requested, s)
    ensures legal(ds), listed(s, ds), crate::trace::claims::justifies(ds, crate::trace::claims::st_claims(s))
{
    let records = choose|rs: Seq<Seq<u8>>| #[trigger] crate::v1::accepts(rs, requested, s)
        && rs.flatten() == file;
    v1_sound(records)
}

pub proof fn decoded_records_are_framed(rs: Seq<Seq<u8>>)
    requires crate::v1::decode(rs) is Some
    ensures forall|i: int| 0 <= i < rs.len() ==> crate::v1::framed(#[trigger] rs[i])
    decreases rs.len()
{
    use crate::v1::*;
    if rs.len() == 1 {
        assert(header(rs[0]) is Some);
        headers_differ();
    } else {
        decoded_records_are_framed(rs.drop_last());
        assert forall|i: int| 0 <= i < rs.len() implies framed(#[trigger] rs[i]) by {
            if i < rs.len() - 1 { assert(rs[i] == rs.drop_last()[i]); }
            else { assert(rs[i] == rs.last()); }
        }
    }
}

pub proof fn accepted_replays(file: Seq<u8>, requested: Seq<Name>, s: St)
    requires crate::v1::accepts_bytes(file,requested,s)
    ensures crate::v1::replays_bytes(file,s)
{
    use crate::v1::*;
    let rs = choose|rs:Seq<Seq<u8>>| #[trigger] accepts(rs,requested,s) && rs.flatten()==file;
    assert(validate(rs)==Some(s));
}

pub proof fn replay_unique(bytes: Seq<u8>, a: St, b: St)
    requires crate::v1::replays_bytes(bytes,a), crate::v1::replays_bytes(bytes,b)
    ensures a==b
{
    use crate::v1::*;
    let xs=choose|rs:Seq<Seq<u8>>| #[trigger] validate(rs)==Some(a) && rs.flatten()==bytes;
    let ys=choose|rs:Seq<Seq<u8>>| #[trigger] validate(rs)==Some(b) && rs.flatten()==bytes;
    decoded_records_are_framed(xs);
    decoded_records_are_framed(ys);
    crate::spelling::read::record_prefix(xs,ys);
    crate::spelling::read::record_prefix(ys,xs);
    assert(xs =~= ys);
}

/// A complete replay fixes the record boundaries and validates every
/// nonempty prefix ending at one of those boundaries.
pub proof fn replayed_prefix(rs: Seq<Seq<u8>>, bytes: Seq<u8>, s: St)
    requires rs.flatten().is_prefix_of(bytes), crate::v1::replays_bytes(bytes,s),
        forall|i:int| 0<=i<rs.len() ==> crate::v1::lf_record(#[trigger] rs[i])
    ensures rs.len()>0 ==> crate::v1::validate(rs) is Some
{
    use crate::v1::*;
    let full = choose|ss:Seq<Seq<u8>>| #[trigger] validate(ss)==Some(s) && ss.flatten()==bytes;
    decoded_records_are_framed(full);
    crate::spelling::read::record_prefix(rs,full);
    valid_prefix(rs,full);
}

pub proof fn replayed_ends_in_lf(bytes: Seq<u8>, s: St)
    requires crate::v1::replays_bytes(bytes,s)
    ensures bytes.len()>0, bytes.last()==10u8
{
    use crate::v1::*;
    let rs = choose|ss:Seq<Seq<u8>>| #[trigger] validate(ss)==Some(s) && ss.flatten()==bytes;
    decoded_records_are_framed(rs);
    assert(rs.len()>0);
    assert(framed(rs[rs.len()-1]));
    let pre = rs.drop_last();
    assert(rs =~= pre.push(rs.last()));
    pre.lemma_flatten_push(rs.last());
}

/// Each accepted file has a unique division into LF-terminated records.
pub proof fn v1_file_records(rs: Seq<Seq<u8>>, requested: Seq<Seq<u8>>, s: St)
    requires crate::v1::decode(rs) is Some,
        crate::v1::accepts_bytes(rs.flatten(), requested, s)
    ensures crate::v1::accepts(rs, requested, s)
{
    use crate::v1::*;
    let ss = choose|ss: Seq<Seq<u8>>| #[trigger] accepts(ss, requested, s) && ss.flatten() == rs.flatten();
    decoded_records_are_framed(rs);
    decoded_records_are_framed(ss);
    crate::spelling::read::record_prefix(rs, ss);
    crate::spelling::read::record_prefix(ss, rs);
    assert(rs =~= ss);
}


/// An accepted file extends every valid record boundary in its byte prefix.
/// Each LF occurs at the end of exactly one decoded record.
pub proof fn file_prefix(records: Seq<Seq<u8>>, file: Seq<u8>, ns: Seq<Name>, out: St)
    requires records.flatten().is_prefix_of(file),
        forall|i: int| 0 <= i < records.len() ==> crate::v1::lf_record(#[trigger] records[i]),
        crate::v1::accepts_bytes(file, ns, out)
    ensures records.len() > 0 ==> crate::v1::validate(records) is Some
{
    use crate::v1::*;
    let full = choose|r: Seq<Seq<u8>>| #[trigger] accepts(r, ns, out) && r.flatten() == file;
    decoded_records_are_framed(full);
    crate::spelling::read::record_prefix(records, full);
    valid_prefix(records, full);
}

pub proof fn valid_prefix(rs: Seq<Seq<u8>>, full: Seq<Seq<u8>>)
    requires rs.is_prefix_of(full), crate::v1::validate(full) is Some
    ensures rs.len()>0 ==> crate::v1::validate(rs) is Some
    decreases full.len()-rs.len()
{
    use crate::v1::*;
    if rs.len()==0 { return; }
    if rs.len()==full.len() { assert(rs =~= full); return; }
    let p=full.drop_last();
    let (_,t)=decode(p)->Some_0;
    match decode_line(decode(p)->Some_0.0,full.last())->Some_0 {
        Some(l) => { assert(t.push(l).drop_last() =~= t); }, None => {},
    }
    assert(rs.is_prefix_of(p));
    valid_prefix(rs,p);
}

/// Decoding a complete file determines every nonempty prefix of its records.
pub proof fn decoded_prefix(rs:Seq<Seq<u8>>,full:Seq<Seq<u8>>)
    requires rs.len()>0,rs.is_prefix_of(full),crate::v1::decode(full) is Some
    ensures crate::v1::decode(rs) is Some
    decreases full.len()-rs.len()
{
    if rs.len()==full.len() {assert(rs =~= full);}
    else {
        assert(rs.is_prefix_of(full.drop_last()));
        decoded_prefix(rs,full.drop_last());
    }
}

/// The next record returned by a stream is the next record of every abstract
/// decoding of the same bytes. This also rules out a truncated final record.
pub proof fn decoded_record(prefix:Seq<Seq<u8>>,row:Seq<u8>,rest:Seq<u8>,full:Seq<Seq<u8>>)
    requires crate::v1::decode(full) is Some, prefix.len()==0 || crate::v1::decode(prefix) is Some,
        full.flatten()==prefix.flatten()+row+rest, row.len()>0,
        crate::v1::lf_record(row) || (rest.len()==0 && row.last()!=10)
    ensures prefix.push(row).is_prefix_of(full),crate::v1::decode(prefix.push(row)) is Some
{
    use crate::v1::*;
    decoded_records_are_framed(full);
    if rest.len()==0 {
        assert(full.len()>0 && framed(full.last()));
        assert(full =~= full.drop_last().push(full.last()));
        full.drop_last().lemma_flatten_push(full.last());
        assert(full.flatten().last()==row.last());
    }
    let next=prefix.push(row);
    prefix.lemma_flatten_push(row);
    if prefix.len()>0 {decoded_records_are_framed(prefix);}
    assert forall|i:int|0<=i<next.len() implies lf_record(#[trigger] next[i]) by {
        if i<prefix.len() {assert(next[i]==prefix[i]);} else {assert(next[i]==row);}
    }
    assert(next.flatten().is_prefix_of(full.flatten()));
    record_prefix(next,full);
    decoded_prefix(next,full);
}

/// A name record contains a nonempty suffix of a printable ASCII record.
pub proof fn printable_names(records:Seq<Seq<u8>>)
    requires crate::v1::decode(records) is Some
    ensures forall|i:int| 0<=i<crate::v1::names_in(crate::v1::decode(records)->Some_0.1).len()
        ==> crate::spelling::printable_name(#[trigger] crate::v1::names_in(crate::v1::decode(records)->Some_0.1)[i])
    decreases records.len()
{
    use crate::v1::*;
    if records.len()>1 {
        let prior=records.drop_last();
        printable_names(prior);
        let (d,t)=decode(prior)->Some_0;
        let record=records.last();
        if let Some(Some(l))=decode_line(d,record) {
            assert(t.push(l).drop_last()==t);
            if let crate::trace::Line::Name(n,_)=l {
                let b=record.drop_last();
                let at=theorem(b,1,d).end;
                reveal(instruction);
                assert(instruction(d,b)==Some(l));
                assert(b[0]==b'/') by {match b[0] {_=>{}}}
                assert(n==b.skip(at));
                assert forall|j:int|0<=j<n.len() implies 32<=#[trigger] n[j]<=126 by {
                    assert(n[j]==record[at+j]);
                }
                let appended=names_in(t).push(n);
                assert(names_in(decode(records)->Some_0.1)==appended);
                assert forall|k:int|0<=k<appended.len() implies crate::spelling::printable_name(#[trigger] appended[k]) by {
                    if k<names_in(t).len() {assert(appended[k]==names_in(t)[k]);} else {assert(appended[k]==n);}
                }
            } else {
                assert(names_in(decode(records)->Some_0.1)==names_in(t));
            }
        }
    }
}

}
