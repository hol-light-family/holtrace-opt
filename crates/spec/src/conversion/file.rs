//! From HOLTrace-c to HOLTrace 1. `expand_file` gives the lines for a file, and
//! `compact_file_has_v1_proof` shows that they prove the same named theorems, and
//! that these are theorems of HOL.
use crate::compact::file::*;
use crate::compact::machine::*;
use crate::compact::wire::*;
use crate::v1;
use crate::v1::write as encode_v1;
use crate::trace;
use crate::trace::claims::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::conversion::*;
use crate::trace::sound::*;
use vstd::prelude::*;

verus! {

/// Saved compact syntax becomes ordinary type and term records. Explicit
/// claims also spell every term in each intermediate theorem.
pub open spec fn expansion_names(s:St,claimed:bool)->bool {
    &&& forall|i:int| 0<=i<s.tys.len() ==> v1::spelling::spell_type(#[trigger] s.tys[i])
    &&& forall|i:int| 0<=i<s.tms.len() ==> v1::spelling::spell_named(#[trigger] s.tms[i])
    &&& claimed ==> forall|i:int| 0<=i<s.ths.len() ==> crate::trace::derivations::theorem_spells(#[trigger] s.ths[i])
}

/// A successful evaluation whose syntax rows can be written in the requested dialect.
pub open spec fn can_spell_expansion(bytes:Seq<u8>,claimed:bool)->bool {
    exists|s:St| #[trigger] validates(bytes,s) && expansion_names(s,claimed)
}

/// An ordinary serialization of the compact replay result. Application and
/// abstraction can introduce extra syntax rows for their inferred types.
pub open spec fn expansion(bytes:Seq<u8>,claimed:bool,s:St)->bool {
    exists|rs:Seq<Seq<u8>>| {
        &&& rs.len()>0 && rs[0]==v1::header_bytes(claimed) && rs.flatten()==bytes
        &&& #[trigger] v1::validate(rs) matches Some(u) && u==(St{tys:u.tys,tms:u.tms,..s})
    }
}

/// Expand this evaluation to ordinary instructions, supplying implicit result types.
pub open spec fn expand_file(f: File, fuel: nat) -> Option<trace::Trace> {
    match evaluate(f, fuel) {
        Some(s) => to_v1(records(s.history)),
        None => None,
    }
}

pub proof fn expand_file_preserves(f: File, fuel: nat)
    requires evaluate(f, fuel) is Some
    ensures expand_file(f, fuel) matches Some(t) && trace::replay(t) matches Some(s) && ({
        let source = kernel(evaluate(f, fuel)->Some_0);
        s == (St { tys: s.tys, tms: s.tms, ..source }) && st_claims(s) == st_claims(source)
    })
{
    let s = evaluate(f, fuel)->Some_0;
    records_replay(s.history);
    compact_has_v1_proof(records(s.history));
}

/// The output represents the primitive proof computed by abstract expansion,
/// including each intermediate sequent. Its syntax rows can use other indices.
pub open spec fn realizes_expansion(src:Seq<u8>,bytes:Seq<u8>,claimed:bool)->bool {
    exists|f:File,n:nat| {
        &&& #[trigger] parses(src,f)
        &&& #[trigger] expand_file(f,n) matches Some(t) && trace::replay(t) matches Some(s)
              && expansion(bytes,claimed,s)
    }
}

pub proof fn written_expansion(src:Seq<u8>,bytes:Seq<u8>,claimed:bool,s:St)
    requires validates(src,s), expansion(bytes,claimed,s)
    ensures realizes_expansion(src,bytes,claimed)
{
    let (f,n)=choose|f:File,n:nat| #[trigger] parses(src,f) &&
        (#[trigger] evaluate(f,n) matches Some(k) && kernel(k)==s);
    expand_file_preserves(f,n);
    let t=expand_file(f,n)->Some_0;
    let view=trace::replay(t)->Some_0;
    let rs=choose|rs:Seq<Seq<u8>>| rs.len()>0 && rs[0]==v1::header_bytes(claimed) &&
        rs.flatten()==bytes && (#[trigger] v1::validate(rs) matches Some(u) &&
            u==(St{tys:u.tys,tms:u.tms,..s}));
    let u=v1::validate(rs)->Some_0;
    assert(u==(St{tys:u.tys,tms:u.tms,..view}));
    assert(expansion(bytes,claimed,view));
    assert(realizes_expansion(src,bytes,claimed));
}

/// A successful compact file has an ordinary proof with all the same
/// declarations and named sequents. Ordinary syntax tables can have extra
/// rows for terms and types that compact inferred from the goal.
pub proof fn compact_file_has_v1_proof(bytes: Seq<u8>, out: St) -> (result:(trace::Trace,Seq<Decl>))
    requires validates(bytes,out)
    ensures trace::replay(result.0) matches Some(s)
                && s == (St { tys:s.tys,tms:s.tms,..out }) && st_claims(s)==st_claims(out),
            good(out,result.1), justifies(result.1,st_claims(out))
{
    let (f,fuel) = choose|f:File,fuel:nat| #[trigger] parses(bytes,f) &&
        (#[trigger] evaluate(f,fuel) matches Some(s) && kernel(s)==out);
    let s = evaluate(f,fuel)->Some_0;
    records_replay(s.history);
    let rs=records(s.history);
    let ds=compact_sound(rs);
    (compact_has_v1_proof(rs),ds)
}


/// Serialize the expanded proof with the caller’s choice of ordinary header.
pub proof fn compact_file_to_v1_bytes(f: File, fuel: nat, ns: Seq<Name>, claimed: bool) -> (file: Seq<u8>)
    requires evaluate(f, fuel) is Some, ({
        let s = kernel(evaluate(f, fuel)->Some_0);
        let t = expand_file(f, fuel)->Some_0;
        s.names.len() > 0 && (forall|i:int| 0<=i<ns.len() ==> has_name(s, #[trigger] ns[i]))
            && (forall|i:int| 0<=i<t.len() ==> encode_v1::writable(#[trigger] t[i]))
            && (claimed ==> crate::trace::derivations::written(seq![],t))
    })
    ensures v1::header_bytes(claimed).is_prefix_of(file),
        exists|s:St| #[trigger] v1::accepts_bytes(file, ns, s) && ({
        let c = kernel(evaluate(f, fuel)->Some_0);
        s == (St { tys: s.tys, tms: s.tms, ..c }) && st_claims(s) == st_claims(c)
    })
{
    expand_file_preserves(f, fuel);
    let t = expand_file(f, fuel)->Some_0;
    let rs = if claimed {
        encode_v1::claimed::claimed_file(t, ns)
    } else {
        encode_v1::ordinary_file(t, ns)
    };
    let s = v1::validate(rs)->Some_0;
    reveal(Seq::flatten);
    assert(rs[0].is_prefix_of(rs.flatten()));
    assert(v1::accepts_bytes(rs.flatten(),ns,s));
    rs.flatten()
}
}
