//! UTF-8 chunks emitted by a successful write of a validation report.
pub use crate::proof::report::*;
use vstd::prelude::*;

verus! {

/// One successful call to the writer's Rust write_all implementation.
pub uninterp spec fn write_all_ok<W>(before:W,bytes:Seq<u8>,after:W)->bool;

#[verifier::opaque]
pub open spec fn written<W>(before:W,after:W,text:Seq<char>)->bool {
    exists|events:Seq<(Seq<char>,W)>| text==events.map_values(|e:(Seq<char>,W)|e.0).flatten()
        && after==(if events.len()==0 {before}else{events.last().1})
        && valid_events(before,events)
}

pub open spec fn valid_events<W>(before:W,events:Seq<(Seq<char>,W)>)->bool
    decreases events.len()
{
    if events.len()==0 {true} else {
        let p=events.drop_last();let (s,last)=events.last();
        valid_events(before,p) && write_all_ok(if p.len()==0{before}else{p.last().1},vstd::utf8::encode_utf8(s),last)
    }
}

}
