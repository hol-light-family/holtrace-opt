//! Contracts for converting complete files or checking a proposed conversion.
use crate::{CanonicalError, ConversionError, ExpandError, ReadError};
use super::*;
use holtrace_spec::{compact::file, conversion::{file::*, lossless::*}, trace::{self,state::St}, v1};
use vstd::prelude::*;

verus! {

/// Equality of the signature, HOL declarations and all named sequents on
/// the original ordinary and compact bytes. A capacity error is inconclusive.
pub open spec fn checked_conversion(ordinary:Seq<u8>, compact:Seq<u8>, r:Result<(),ConversionError>)->bool {
    match r {
        Ok(()) => converts(ordinary,compact),
        Err(ConversionError::Capacity(c)) => c.reached(),
        Err(ConversionError::Ordinary(crate::ValidationError::Record(_,ReadError::Limit(c)))) |
        Err(ConversionError::Compact(crate::CompactValidationError::Capacity(_,c))) => c.reached(),
        Err(e) => !e.inconclusive() && !converts(ordinary,compact),
    }
}

/// The explicit writer returns the bytes prescribed by the abstract encoder.
pub open spec fn canonical_result(src:Seq<u8>,r:Result<Vec<u8>,CanonicalError>)->bool {
    match r {
        Ok(dest) => canonical_conversion(src,dest@),
        Err(e) => compaction_refusal(src,e),
    }
}

/// A shorter encoding may use any compact proof with the same observations.
pub open spec fn compaction_result(src:Seq<u8>,r:Result<Vec<u8>,CanonicalError>)->bool {
    match r {
        Ok(dest) => converts(src,dest@) && realizes_compaction(src,dest@),
        Err(e) => compaction_refusal(src,e),
    }
}

pub open spec fn compaction_refusal(src:Seq<u8>,e:CanonicalError)->bool {
    forall|rs:Seq<Seq<u8>>| #[trigger] v1::validate(rs) is Some && rs.flatten()==src ==> conversion_limit(e,rs)
}

pub open spec fn wide_field(l:trace::Line)->bool {
    match l {
        trace::Line::TyApp(_,ys)=>ys.len()>u32::MAX,
        trace::Line::Inst(_,ps)|trace::Line::InstType(_,ps)=>ps.len()>u32::MAX,
        _=>false,
    }
}

/// A valid input can exceed the ordinary checker's capacity or contain
/// a list whose length the compact 32-bit number cannot encode.
pub open spec fn conversion_limit(e:CanonicalError,rs:Seq<Seq<u8>>)->bool {
    match e {
        CanonicalError::Record(_,ReadError::Limit(c))=>c.reached(),
        CanonicalError::FieldTooLarge(row)=> 1<row<=rs.len() && {
            let prior=v1::decode(rs.take(row-1))->Some_0.0;
            v1::decode_line(prior,rs[row-1]) matches Some(Some(l)) && wide_field(l)
        },
        _=>false,
    }
}

/// A successful ordinary file has the requested header and represents the
/// state of the original compact proof. A writer error identifies a field
/// or row limit encountered after successful compact evaluation.
pub open spec fn expansion_result(src:Seq<u8>,claimed:bool,r:Result<Vec<u8>,ExpandError>)->bool {
    match r {
        Ok(b) => {
            &&& converts(b@,src)
            &&& v1::header_bytes(claimed).is_prefix_of(b@)
            &&& realizes_expansion(src,b@,claimed)
            &&& exists|s:St| #[trigger] file::validates(src,s) && #[trigger] expansion(b@,claimed,s)
        },
        Err(ExpandError::Compact(e)) => compact_error(src,seq![],e) && !(e is Input) && !(e is TooManyLines) && !(e is Names),
        Err(ExpandError::Writer(e)) => e.genuine()
            && (e is Name ==> !can_spell_expansion(src,claimed))
            && exists|s:St| #[trigger] file::validates(src,s),
    }
}

}
