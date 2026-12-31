//! Check a proposed lossless conversion against the original bytes in both formats.
use super::canonical::*;
use super::{compact::{validate_compact_bytes,CompactValidationError}, print::Valid,
    validate::{replay_bytes,ValidationError}};
use crate::spec::conversion::*;
use crate::claims::equivalent as comparison;
use holtrace_spec::{compact::{file, fuel}, conversion::lossless::*, trace::{claims::*, sound::*, state::*}, v1};
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub enum ConversionError {
    Ordinary(ValidationError),
    Compact(CompactValidationError),
    Capacity(crate::Capacity),
    Different,
}

impl ConversionError {
    pub open spec fn inconclusive(&self) -> bool {
        match self {
            Self::Ordinary(e) => e.inconclusive(),
            Self::Compact(e) => e.inconclusive(),
            Self::Capacity(_) => true,
            Self::Different => false,
        }
    }
}

#[verifier::spinoff_prover]
fn same(a: Valid, b: Valid) -> (r: Result<bool,crate::Capacity>)
    ensures r matches Err(c) ==> c.reached(), r matches Ok(eq) ==> eq == equivalent(a.state(),b.state())
{
    proof { use_type_invariant(&a); use_type_invariant(&b); a.table_state(); b.table_state(); }
    let ghost (s,t)=(a.state(),b.state());
    let Valid { mut e, tab }=a;
    proof {
        assert(s==tab.st@ && t==b.tab.st@);
        declarations(s,tab.decls@);
        declarations(t,b.tab.decls@);
    }
    let result=comparison::compare(&tab,&mut e.ar,&b.tab,&b.e.ar);
    proof {
        if equivalent(s,t) {
            assert(tab.decls@.to_set() =~= b.tab.decls@.to_set()) by {
                assert forall|d:holtrace_spec::hol::Decl| #[trigger] tab.decls@.to_set().contains(d)
                    == b.tab.decls@.to_set().contains(d) by {
                    assert(shown(s,d)==shown(t,d));
                }
            }
        }
    }
    match result {
        Some(equal)=>Ok(equal),
        None=>match e.ar.capacity() {Some(c)=>Err(c),None=>unreachable!()},
    }
}

/// A successful comparison certifies both files, including traces with no
/// named theorem. A semantic refusal proves the proposed conversion incorrect.
#[verifier::spinoff_prover]
pub fn check_conversion(ordinary:&[u8], compact:&[u8]) -> (r:Result<(),ConversionError>)
    ensures checked_conversion(ordinary@,compact@,r)
{
    hide(equivalent); hide(converts); hide(file::evaluate); hide(v1::validate);
    let a=match replay_bytes(ordinary) {
        Ok(v)=>v,
        Err(e)=>{
            proof {reveal(converts);}
            return Err(ConversionError::Ordinary(e));
        },
    };
    let names:Vec<Vec<u8>>=Vec::new();
    let b=match validate_compact_bytes(compact,&names) {
        Ok(v)=>v,
        Err(e)=>{
            proof {
                reveal(converts);
                if !e.inconclusive() {
                    assert forall|s:St| !#[trigger] file::validates(compact@,s) by {
                        if file::validates(compact@,s) {
                            assert(file::accepts_bytes(compact@,crate::claims::bytes(names@),s));
                        }
                    }
                }
            }
            return Err(ConversionError::Compact(e));
        },
    };
    let ghost t=choose|s:St| #[trigger] file::accepts_bytes(compact@,crate::claims::bytes(names@),s) &&
        st_claims(s)==b.claims() && s==(St{tys:s.tys,tms:s.tms,..b.state()});
    proof {
        syntax_preserves_comparison(a.state(),t,b.state());
        decided(ordinary@,compact@,a.state(),t);
    }
    match same(a,b) {
        Ok(true)=>Ok(()),
        Ok(false)=>Err(ConversionError::Different),
        Err(c)=>Err(ConversionError::Capacity(c)),
    }
}

/// Use the proposed compact file when both byte streams prove the same
/// declarations and named sequents. Otherwise emit the canonical conversion.
pub fn compact_bytes(src:&[u8],candidate:Option<Vec<u8>>)->(r:Result<Vec<u8>,CanonicalError>)
    ensures compaction_result(src@,r),
        r matches Ok(dest) ==> candidate matches Some(c) && c@==dest@ || canonical_conversion(src@,dest@)
{
    if let Some(b)=candidate {
        if check_conversion(src,&b).is_ok() {
            proof {compaction_agrees(src@,b@);}
            return Ok(b);
        }
    }
    let b=canonical_compact_bytes(src)?;
    proof {canonical_is_lossless(src@,b@); compaction_agrees(src@,b@);}
    Ok(b)
}

}
