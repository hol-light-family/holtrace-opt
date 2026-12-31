//! Choose the checker from the first record of a buffered trace.
use super::{compact, print::Valid, validate::{self, RecordSource, ValidationError}};
use crate::claims::tables::*;
use crate::proof::validation::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub enum FileError {
    Input(String),
    Ordinary(ValidationError),
    Compact(compact::CompactValidationError),
}

pub(crate) fn check<R: RecordSource>(mut source: R, names: &[Vec<u8>]) -> (r: Result<Valid, FileError>)
    ensures file_result(source.unread(), bytes(names@), r),
        r matches Err(FileError::Input(_)) ==> R::fallible(),
{
    let ghost data = source.unread();
    let mut header = Vec::new();
    match source.read(&mut header) {
        Err(e) => return Err(FileError::Input(e)),
        Ok(false) => {
            proof { empty_ordinary(data, bytes(names@)); }
            return Err(FileError::Ordinary(ValidationError::Header("not a HOLTrace 1 file")));
        },
        Ok(true) => {},
    }
    let prefix = crate::compact::decode::HEADER_TEXT.as_bytes();
    let is_compact = header.as_slice().starts_with(prefix);
    proof { compact_prefix(header@, source.unread(), is_compact); }
    if is_compact {
        match compact::check_after_header(source, header, names) {
            Ok(v) => Ok(v),
            Err(e) => Err(FileError::Compact(e)),
        }
    } else {
        match validate::check_after_header(source, header, names) {
            Ok(v) => Ok(v),
            Err(e) => Err(FileError::Ordinary(e)),
        }
    }
}

pub(crate) fn requested(names:&[String])->(out:Vec<Vec<u8>>)
    ensures bytes(out@)==name_bytes(names@)
{
    let mut out=Vec::new();
    let mut i=0;
    while i<names.len()
        invariant i<=names.len(),out.len()==i,
            forall|j:int|0<=j<i ==> (#[trigger] out@[j])@==vstd::utf8::encode_utf8(names@[j]@)
        decreases names.len()-i
    {
        out.push(vstd::slice::slice_to_vec(names[i].as_str().as_bytes()));
        i+=1;
    }
    assert(bytes(out@) =~= name_bytes(names@));
    out
}

/// Check either format directly and retain the distinction between a
/// semantic refusal, an input error, and a checker capacity limit.
pub fn validate_reader<R:std::io::BufRead>(mut trace:R,names:&[String])->(r:Result<Valid,FileError>)
    requires crate::io::validate::finite_reader(&trace)
    ensures file_result(validate::reader_bytes(&trace),name_bytes(names@),r)
{
    let ns=requested(names);
    check(validate::buffered(&mut trace),&ns)
}

/// Check a buffered trace and report a diagnostic suitable for the command
/// line. A file in either format needs a named theorem here. Use `validate_reader` for the structured reason for a refusal.
pub fn validate<R:std::io::BufRead>(trace:R,names:&[String])->(r:Result<Valid,crate::Refusal>)
    requires crate::io::validate::finite_reader(&trace)
    ensures r matches Ok(v) ==> validated_file(validate::reader_bytes(&trace),name_bytes(names@),v),
        r matches Err(crate::Refusal::Differs(_)) ==>
            rejected_inference(validate::reader_bytes(&trace),name_bytes(names@))
{
    match validate_reader(trace,names) {
        // A cut-off compact file can lack its last lines, which name the theorems.
        Ok(valid)=>if valid.tab.names.len()==0 {
            Err(crate::Refusal::Unclear("no theorem has a name".to_string()))
        } else {Ok(valid)},
        Err(e)=>{
            let differs=matches!(e,FileError::Ordinary(ValidationError::Record(_,crate::ReadError::Inference))
                | FileError::Compact(compact::CompactValidationError::Checker(..)));
            let message=diagnostic(e,names);
            if differs {Err(crate::Refusal::Differs(message))} else {Err(crate::Refusal::Unclear(message))}
        },
    }
}

/// Only the wording of the diagnostic is outside the proof.
#[verifier::external_body]
fn diagnostic(error:FileError,names:&[String])->String {
    use crate::{ReadError,NameError};
    match error {
        FileError::Input(e)=>e,
        FileError::Compact(e)=>e.message(names),
        FileError::Ordinary(e)=>match e {
            ValidationError::Input(e)=>e,
            ValidationError::Header(s)=>s.into(),
            ValidationError::TooManyLines=>"too many lines".into(),
            ValidationError::Record(line,ReadError::Syntax(s))=>format!("line {line}: {s}"),
            ValidationError::Record(line,ReadError::Limit(c))=>format!("line {line} exceeds a checker capacity ({c})"),
            ValidationError::Record(line,ReadError::Inference)=>format!("line {line} is refused"),
            ValidationError::Names(NameError::Missing(i))=>match names.get(i) {
                Some(n)=>format!("the trace has no theorem named {n}"), None=>"the trace has no requested theorem".into(),
            },
            ValidationError::Names(NameError::Empty)=>"no theorem has a name".into(),
        }
    }
}

}
