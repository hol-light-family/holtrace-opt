//! The relation that the programs `compact` and `expand` are proved to meet.
//! `converts` requires both files to be valid, with the same declarations and
//! named theorems.
use crate::{compact, hol::*, trace::{self, claims::*, sound::*, state::*}, v1};
use vstd::prelude::*;

verus! {

/// Keep the order and spelling of declarations and the sequent of each name.
/// Changing the order in which theorem names are exported preserves this view.
pub open spec fn same_exports(a:St, b:St) -> bool {
    &&& a.axioms == b.axioms
    &&& a.defs == b.defs
    &&& a.tydefs == b.tydefs
    &&& a.names.to_set() == b.names.to_set()
}

/// A lossless conversion preserves the signature, HOL declarations, and every
/// named sequent. Internal syntax indices and unnamed inference rows are local
/// to a proof.
pub open spec fn equivalent(a: St, b: St) -> bool {
    &&& same_exports(a,b)
    &&& a.tycons == b.tycons
    &&& a.consts == b.consts
    &&& st_claims(a) == st_claims(b)
    &&& forall|d:Decl| #[trigger] shown(a,d) == #[trigger] shown(b,d)
}

/// Both files replay, including an ordinary file with no named theorem.
pub open spec fn converts(ordinary: Seq<u8>, compact: Seq<u8>) -> bool {
    exists|a:St,b:St| #[trigger] v1::replays_bytes(ordinary,a) &&
        #[trigger] compact::file::validates(compact,b) && equivalent(a,b)
}

/// The exact explicit encoding and the observable state it proves.
pub open spec fn canonical_conversion(src:Seq<u8>,dest:Seq<u8>)->bool {
    exists|rs:Seq<Seq<u8>>,out:St| {
        let s=v1::validate(rs)->Some_0;
        &&& rs.flatten()==src && #[trigger] v1::validate(rs) is Some
        &&& dest==compact::file_bytes(compact::encode(v1::decode(rs)->Some_0.1))
        &&& #[trigger] compact::file::validates(dest,out)
        &&& out==(St{tys:out.tys,tms:out.tms,..s}) && st_claims(out)==st_claims(s)
    }
}

pub proof fn canonical_is_lossless(src:Seq<u8>,dest:Seq<u8>)
    requires canonical_conversion(src,dest)
    ensures converts(src,dest)
{
    let (rs,b)=choose|rs:Seq<Seq<u8>>,b:St| rs.flatten()==src &&
        #[trigger] v1::validate(rs) is Some &&
        dest==compact::file_bytes(compact::encode(v1::decode(rs)->Some_0.1)) &&
        #[trigger] compact::file::validates(dest,b) &&
        b==(St{tys:b.tys,tms:b.tms,..v1::validate(rs)->Some_0}) &&
        st_claims(b)==st_claims(v1::validate(rs)->Some_0);
    let a=v1::validate(rs)->Some_0;
    assert(a==(St{tys:a.tys,tms:a.tms,..b}));
    syntax_tables(a,b);
    assert(v1::replays_bytes(src,a));
}

/// The declaration rows of a sound replay show precisely its HOL declarations.
pub proof fn declarations(s: St, ds: Seq<Decl>)
    requires listed(s,ds)
    ensures forall|d:Decl| #[trigger] shown(s,d) == ds.to_set().contains(d)
{
    assert forall|d:Decl| #[trigger] shown(s,d) == ds.to_set().contains(d) by {
        if shown(s,d) { match d { Decl::Axiom(_) => {}, Decl::Const(..) => {}, Decl::Type{..} => {} } }
    }
}

pub proof fn syntax_tables(a:St,b:St)
    requires a == (St{tys:a.tys,tms:a.tms,..b})
    ensures equivalent(a,b)
{
    assert(st_claims(a).axioms =~= st_claims(b).axioms);
    assert(st_claims(a).definitions =~= st_claims(b).definitions);
    assert(st_claims(a).theorems =~= st_claims(b).theorems);
}

/// Once both files have replayed, their observed results decide conversion.
pub proof fn decided(ordinary:Seq<u8>, compact:Seq<u8>, a:St, b:St)
    requires v1::replays_bytes(ordinary,a), compact::file::validates(compact,b)
    ensures converts(ordinary,compact) == equivalent(a,b)
{
    hide(equivalent);
    if converts(ordinary,compact) {
        let (x,y)=choose|x:St,y:St| #[trigger] v1::replays_bytes(ordinary,x) &&
            #[trigger] compact::file::validates(compact,y) && equivalent(x,y);
        v1::soundness::replay_unique(ordinary,a,x);
        compact::fuel::unique(compact,b,y);
    }
}

pub proof fn syntax_preserves_comparison(a:St,b:St,c:St)
    requires b == (St{tys:b.tys,tms:b.tms,..c})
    ensures equivalent(a,b)==equivalent(a,c)
{
    syntax_tables(b,c);
    if equivalent(a,b) {
        assert forall|d:Decl| #[trigger] shown(a,d) == #[trigger] shown(c,d) by {
            assert(shown(a,d)==shown(b,d)); assert(shown(b,d)==shown(c,d));
        }
    } else if equivalent(a,c) {
        assert forall|d:Decl| #[trigger] shown(a,d) == #[trigger] shown(b,d) by {
            assert(shown(a,d)==shown(c,d)); assert(shown(b,d)==shown(c,d));
        }
    }
}

/// An optimizing writer may choose different proof expressions. Evaluating
/// its bytes gives the same signature, declarations and named sequents as
/// evaluating the canonical abstract encoding of the source instructions.
pub open spec fn realizes_compaction(src:Seq<u8>,dest:Seq<u8>)->bool {
    exists|rs:Seq<Seq<u8>>,b:St| {
        let canonical=compact::explicit::file(compact::encode(v1::decode(rs)->Some_0.1));
        &&& rs.flatten()==src && #[trigger] v1::validate(rs) is Some
        &&& #[trigger] compact::file::validates(dest,b)
        &&& compact::file::evaluate(canonical,2) matches Some(k) && equivalent(b,compact::machine::kernel(k))
    }
}

pub proof fn compaction_agrees(src:Seq<u8>,dest:Seq<u8>)
    requires converts(src,dest)
    ensures realizes_compaction(src,dest)
{
    let (a,b)=choose|a:St,b:St| #[trigger] v1::replays_bytes(src,a) &&
        #[trigger] compact::file::validates(dest,b) && equivalent(a,b);
    let rs=choose|rs:Seq<Seq<u8>>| rs.flatten()==src && #[trigger] v1::validate(rs)==Some(a);
    crate::conversion::encode::v1_has_full_compact_proof(rs);
    let canonical=compact::explicit::file(compact::encode(v1::decode(rs)->Some_0.1));
    let k=compact::machine::kernel(compact::file::evaluate(canonical,2)->Some_0);
    assert(equivalent(b,a)) by {
        assert forall|d:Decl| #[trigger] shown(a,d)==#[trigger] shown(b,d) by {assert(shown(a,d)==shown(b,d));}
    }
    syntax_preserves_comparison(b,k,a);
    assert(realizes_compaction(src,dest));
}

/// The explicit canonical encoding is lossless whenever its numbers and
/// names fit the compact wire grammar.
pub proof fn canonical_compaction(rs:Seq<Seq<u8>>)
    requires v1::validate(rs) is Some,
        compact::write::writable_file(compact::explicit::file(
            compact::encode(v1::decode(rs)->Some_0.1)))
    ensures converts(rs.flatten(),compact::write::lines(compact::explicit::file(
            compact::encode(v1::decode(rs)->Some_0.1))).flatten())
{
    crate::conversion::encode::v1_has_full_compact_proof(rs);
    let trace=v1::decode(rs)->Some_0.1;
    let f=compact::explicit::file(compact::encode(trace));
    let a=v1::validate(rs)->Some_0;
    let b=compact::machine::kernel(compact::file::evaluate(f,2)->Some_0);
    syntax_tables(b,a);
    assert(equivalent(a,b)) by {
        assert forall|d:Decl| #[trigger] shown(a,d)==#[trigger] shown(b,d) by {assert(shown(b,d)==shown(a,d));}
    }
    assert(v1::replays_bytes(rs.flatten(),a));
    assert(compact::file::validates(compact::write::lines(f).flatten(),b));
}

}
