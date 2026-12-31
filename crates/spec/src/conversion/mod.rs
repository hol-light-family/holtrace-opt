//! Conversion between HOLTrace 1 lines and HOLTrace-c records, before any bytes.
//!
//! `v1_has_compact_proof` and `compact_has_v1_proof` give the two directions.
//! `compact_sound` shows that records prove only theorems of HOL.
use crate::{compact, trace, v1};
use crate::compact::*;
use crate::trace::{Line, Trace};
use crate::trace::state::*;
use crate::trace::claims::*;
use crate::trace::syntax::*;
use crate::trace::soundness::*;
use crate::trace::sound::*;
use crate::conversion::relocate::*;
use crate::trace::completeness::*;
use crate::trace::refine::*;
use crate::trace::hol_facts::*;
use crate::hol::Decl;
use vstd::prelude::*;

pub mod comparison;
pub mod file;
pub mod lossless;
pub mod relocate;
pub mod encode;
pub mod wire;

verus! {

spec fn name_ok(l: Line) -> bool { match l { Line::Name(n, _) => n.len() > 0, _ => true } }

spec fn names_ok(t: Trace) -> bool { forall|i: int| 0 <= i < t.len() ==> name_ok(#[trigger] t[i]) }

proof fn decoded_names(records: Seq<Seq<u8>>)
    requires v1::decode(records) is Some
    ensures names_ok(v1::decode(records)->Some_0.1)
    decreases records.len()
{
    if records.len() > 1 {
        let prev = records.drop_last();
        decoded_names(prev);
        let (s, t) = v1::decode(prev)->Some_0;
        if let Some(Some(l)) = v1::decode_line(s, records.last()) {
            assert(name_ok(l)) by { reveal(v1::instruction); }
            assert forall|i: int| 0 <= i < t.len() + 1 implies name_ok(#[trigger] t.push(l)[i]) by {
                if i < t.len() { assert(t.push(l)[i] == t[i]); }
            }
        }
    }
}

proof fn explicit_step(s: St, l: Line)
    requires trace::step(s, l) is Some, name_ok(l)
    ensures match explicit(l) {
        Some(r) => compact::step(s, r) == trace::step(s, l),
        None => trace::step(s, l) == Some(s),
    }
{ match l { Line::Claim(_) => {}, _ => {} } }

/// Both decoded traces produce exactly the same state, including declarations
/// and theorem names. The translation has no machine index bound.
proof fn encode_replays(t: Trace)
    requires trace::replay(t) is Some, names_ok(t)
    ensures compact::replay(encode(t)) == trace::replay(t)
    decreases t.len()
{
    if t.len() > 0 {
        let prefix = t.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies name_ok(#[trigger] prefix[i]) by {
            assert(prefix[i] == t[i]);
        }
        assert(t.last() == t[t.len() - 1]);
        encode_replays(prefix);
        explicit_step(trace::replay(prefix)->Some_0, t.last());
        if let Some(r) = explicit(t.last()) {
            assert(encode(prefix).push(r).drop_last() =~= encode(prefix));
        }
    }
}

pub proof fn v1_has_compact_proof(records: Seq<Seq<u8>>)
    requires v1::validate(records) is Some
    ensures ({
        let rs = encode(v1::decode(records)->Some_0.1);
        compact::replay(rs) == v1::validate(records) &&
        (writable_file(rs) ==> canonical_file(file_bytes(rs), v1::validate(records)->Some_0))
    })
{
    let t = v1::decode(records)->Some_0.1;
    decoded_names(records);
    encode_replays(t);
    assert(compact::replay(encode(t)) == v1::validate(records));
}
/// A compact primitive proof has the same HOL guarantee even when its term
/// records infer a result type that has no number in the file.
pub proof fn compact_sound(records: Seq<Record>) -> (ds: Seq<Decl>)
    requires compact::replay(records) is Some
    ensures ({
        let s = compact::replay(records)->Some_0;
        good(s, ds) && uniq(s) && justifies(ds, st_claims(s))
    })
    decreases records.len()
{
    let ds = if records.len() == 0 {
        initial_sound();
        Seq::<Decl>::empty()
    } else {
        let prefix = records.drop_last();
        let s = compact::replay(prefix)->Some_0;
        let ds = compact_sound(prefix);
        let r = records.last();
        match r {
            Record::App(f, x) => { application(s, ds, f, x); ds }
            Record::Abs(v, b) => { abstraction(s, ds, v, b); ds }
            _ => step_good(s, ds, compact::instruction(r)->Some_0),
        }
    };
    crate::trace::sound::good_justifies(compact::replay(records)->Some_0, ds);
    ds
}

spec fn expand_prefix(records: Seq<Record>) -> (Trace, Indices)
    decreases records.len()
{
    if records.len() == 0 {
        (seq![], Indices { tys: seq![], tms: seq![] })
    } else {
        let (t, ids) = expand_prefix(records.drop_last());
        let r = records.last();
        match r {
            Record::App(a, b) | Record::Abs(a, b) => {
                let term = compact::replay(records)->Some_0.tms.last();
                let q = type_trace(t, type_of(term));
                let state = trace::replay(q)->Some_0;
                let y = (state.tys.len() - 1) as nat;
                let x = ids.tms[a as int];
                let z = ids.tms[b as int];
                let l = if r is App { Line::Comb(y, x, z) } else { Line::Abs(y, x, z) };
                (q.push(l), Indices { tms: ids.tms.push(state.tms.len()), ..ids })
            },
            _ => {
                let l = compact::instruction(r)->Some_0;
                (t.push(relocate(ids, l)), relocated_indices(ids, trace::replay(t)->Some_0, l))
            },
        }
    }
}

/// Conversion of the primitive compact instruction stream to ordinary syntax.
pub closed spec fn to_v1(records: Seq<Record>) -> Option<Trace> {
    if compact::replay(records) is Some { Some(expand_prefix(records).0) } else { None }
}

/// Insert missing result types and relocate later references. Compact records can
/// infer an application or abstraction type that has never appeared in a type row.
proof fn expand_records(records: Seq<Record>) -> (out: (Trace, Indices))
    requires compact::replay(records) is Some
    ensures out == expand_prefix(records), trace::replay(out.0) is Some,
        represents(compact::replay(records)->Some_0, trace::replay(out.0)->Some_0, out.1)
    decreases records.len()
{
    if records.len() == 0 {
        let t = Seq::<Line>::empty();
        return (t, Indices { tys: seq![], tms: seq![] });
    }
    let prefix = records.drop_last();
    let (t, ids) = expand_records(prefix);
    let source = compact::replay(prefix)->Some_0;
    let target = trace::replay(t)->Some_0;
    let result = compact::replay(records)->Some_0;
    let r = records.last();

    match r {
        Record::App(a, b) | Record::Abs(a, b) => {
            let ds = compact_sound(records);
            let theory = theory_of(ds);
            let term = result.tms.last();
            assert(result.tms.len() > 0);
            assert(fine(theory, result.tms[result.tms.len() - 1]));
            legal_sane(ds);
            type_same(theory, term);
            typing_ok(theory, seq![], nameless(term));
            assert(signature(target, theory));
            let extended = append_type(t, theory, type_of(term));
            let state = trace::replay(extended)->Some_0;
            let y = (state.tys.len() - 1) as nat;
            indexes_grow(ids.tys, source.tys, target.tys, state.tys);
            indexes_grow(ids.tms, source.tms, target.tms, state.tms);
            let x = ids.tms[a as int];
            let z = ids.tms[b as int];
            let instruction = match r {
                Record::App(..) => Line::Comb(y, x, z),
                _ => Line::Abs(y, x, z),
            };
            assert(trace::step(state, instruction) == Some(add_tm(state, term)));
            indexes_push(ids.tms, source.tms, state.tms, term);
            let output = extended.push(instruction);
            assert(output.drop_last() =~= extended);
            (output, Indices { tms: ids.tms.push(state.tms.len()), ..ids })
        }
        _ => {
            let instruction = compact::instruction(r)->Some_0;
            assert(!(instruction is Claim)) by { match r { Record::Prove(p) => { match p { _ => {} } }, _ => {} } }
            let next = adjust(source, target, ids, instruction);
            let output = t.push(relocate(ids, instruction));
            assert(output.drop_last() =~= t);
            (output, next)
        }
    }
}

/// Every accepted explicit compact proof has an ordinary decoded trace with
/// the identical declarations, theorem sequence, and names. Only the syntax
/// tables may contain additional rows for implicit result types.
pub proof fn compact_has_v1_proof(records: Seq<Record>) -> (t: Trace)
    requires compact::replay(records) is Some
    ensures to_v1(records) == Some(t), trace::replay(t) matches Some(s) && ({
        let c = compact::replay(records)->Some_0;
        s == (St { tys: s.tys, tms: s.tms, ..c }) && st_claims(s) == st_claims(c)
    })
{
    let (t, ids) = expand_records(records);
    t
}

pub proof fn canonical_file_sound(file: Seq<u8>, s: St) -> (ds: Seq<Decl>)
    requires canonical_file(file, s)
    ensures good(s, ds), justifies(ds, st_claims(s))
{
    let rs = choose|rs: Seq<Record>| #[trigger] file_bytes(rs) == file && writable_file(rs)
        && compact::replay(rs) == Some(s);
    compact_sound(rs)
}

}
