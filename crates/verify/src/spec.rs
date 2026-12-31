//! Contracts for checking original trace bytes and comparing decoded proofs.
//! The mathematical file semantics and HOL claims are defined in holtrace-spec.
pub mod comparison;
pub use comparison::*;
pub mod conversion;
pub use conversion::*;
pub mod report;
pub use report::*;
use crate::io::dispatch::FileError;
use crate::{CompactValidationError, NameError, Valid, ValidationError};
use holtrace_spec::compact::{file, wire};
use holtrace_spec::trace::{claims::*, state::*, syntax::Name};
use holtrace_spec::v1;
use vstd::{prelude::*, string::*};

verus! {

/// On the original bytes, format selection gives the contract for the
/// corresponding checker. An input error can occur before the first record.
pub open spec fn file_result(data: Seq<u8>, names: Seq<Name>, result: Result<Valid, FileError>) -> bool {
    let compact = wire::HEADER.spec_bytes().is_prefix_of(data);
    match result {
        Ok(v) => if compact { compact_result(data, names, v) }
                 else { validation_result(data, names, Ok(v)) },
        Err(FileError::Ordinary(e)) => !compact && validation_result(data, names, Err(e)),
        Err(FileError::Compact(e)) => compact && compact_error(data, names, e),
        Err(FileError::Input(_)) => true,
    }
}

/// The selected format has no successful evaluation with the requested names.
pub open spec fn rejected_inference(data:Seq<u8>,names:Seq<Name>)->bool {
    if wire::HEADER.spec_bytes().is_prefix_of(data) {
        forall|s:St| !#[trigger] file::accepts_bytes(data,names,s)
    } else {
        forall|s:St| !#[trigger] v1::accepts_bytes(data,names,s)
    }
}

/// UTF-8 names supplied by callers of the buffered APIs.
pub open spec fn name_bytes(names:Seq<String>)->Seq<Name> {
    names.map_values(|n:String| vstd::utf8::encode_utf8(n@))
}

/// Receipt returned by the buffered validator, on the selected file format.
pub open spec fn validated_file(data:Seq<u8>, names:Seq<Name>, valid:Valid)->bool {
    file_result(data,names,Ok(valid))
}

/// HOLTrace 1, with or without claims. An error denoting a capacity or I/O
/// limit leaves acceptance undecided.
pub open spec fn validation_result(data: Seq<u8>, names: Seq<Name>, r: Result<Valid, ValidationError>) -> bool {
    match r {
        Ok(v) => {
            &&& v1::accepts_bytes(data, names, v.state())
            &&& v.claims() == st_claims(v.state())
            &&& justifies(v.declarations(), v.claims())
        },
        Err(ValidationError::Record(_,crate::ReadError::Limit(c))) => c.reached(),
        Err(e) => e.inconclusive() || forall|s: St| !#[trigger] v1::accepts_bytes(data, names, s),
    }
}

/// On success, the evaluation of the original bytes has the same declarations,
/// named sequents, and intermediate theorems. The syntax pools may have
/// different entries for types and terms inferred from a goal.
pub open spec fn compact_result(data: Seq<u8>, names: Seq<Name>, valid: Valid) -> bool {
    &&& justifies(valid.declarations(), valid.claims())
    &&& exists|s: St| {
        &&& #[trigger] file::accepts_bytes(data, names, s)
        &&& st_claims(s) == valid.claims()
        &&& s == (St { tys: s.tys, tms: s.tms, ..valid.state() })
    }
}

/// A compact run decides abstract acceptance unless it reports I/O or capacity.
pub open spec fn compact_validation_result(data: Seq<u8>, names: Seq<Name>,
    result: Result<Valid, CompactValidationError>) -> bool
{
    match result {
        Ok(v) => compact_result(data, names, v),
        Err(CompactValidationError::Capacity(_,c)) => c.reached(),
        Err(e) => e.inconclusive() || forall|s: St| !#[trigger] file::accepts_bytes(data, names, s),
    }
}

pub open spec fn unparseable(data: Seq<u8>) -> bool {
    forall|f: wire::File| !#[trigger] wire::parses(data, f)
}

pub open spec fn compact_error(data: Seq<u8>, names: Seq<Name>, error: CompactValidationError) -> bool {
    &&& compact_validation_result(data, names, Err(error))
    &&& match error {
        CompactValidationError::Header(_) | CompactValidationError::Syntax(..) => unparseable(data),
        CompactValidationError::TooManyLines => data.len() > usize::MAX,
        CompactValidationError::Names(NameError::Missing(i)) => i < names.len() &&
            exists|s: St| #[trigger] file::validates(data, s) && !has_name(s, names[i as int]),
        CompactValidationError::Names(NameError::Empty) => false,
        CompactValidationError::Checker(..) => forall|s: St| !#[trigger] file::validates(data, s),
        CompactValidationError::Capacity(_,c) => c.reached(),
        CompactValidationError::Input(_) => true,
    }
}

}
