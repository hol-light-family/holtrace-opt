//! Decode compact records with the shared wire reader.
use crate::compact_wire::reader;
pub(crate) use crate::compact_wire::reader::{header_record as header,Command,Plain,Ref,Token,HEADER_TEXT};
use holtrace_spec::compact::wire;
use crate::proof::spelling::*;
use vstd::prelude::*;

verus! {

/// Decode one LF-terminated record received from buffered input.
pub(crate) fn command<'a>(record:&'a [u8],tokens:&mut Vec<Token>,pos:&mut usize)
    -> (out:Result<Command<'a>,&'static str>)
    ensures *final(pos)<=record.len(),match out {
        Ok(c)=>wire::command(record@)==Some(c.view(final(tokens)@)) && compact_fields(c.view(final(tokens)@)),
        Err(_)=>wire::command(record@) is None,
    }
{
    let out=reader::command_record(record,tokens,pos);
    proof { if let Ok(c)=&out {command_names(record@,c.view(tokens@));} }
    out
}

/// Ordinary and compact type definitions use the same bracket-delimited
/// field. The first three entries name the type and its two constants.
pub(crate) fn typedef_names(b:&[u8]) -> (r:Option<Vec<Vec<u8>>>)
    ensures r is Some <==> b.len()>0 && b@[0]==b']' &&
        (wire::delimited(b@,1,1,seq![]) matches Some(ns) && ns.len()>=3),
        r matches Some(ns) ==> wire::delimited(b@,1,1,seq![])==Some(crate::kernel::replay::names_of(ns@)) && ns.len()>=3,
{
    let xs=crate::io::decode::type_names_at_start(b)?;
    if xs.len()>=3 {Some(xs)} else {None}
}

}
