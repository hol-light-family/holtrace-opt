//! Adapt the compact file reader to the byte opcodes consumed by the kernel.
use super::input::{self,Symbol};
use crate::compact_wire::{format,reader};
pub(crate) use crate::compact_wire::reader::{header_record as header,start,Plain,Reader,Ref,Token,HEADER_TEXT};
use holtrace_spec::compact::wire;
use crate::proof::spelling::*;
use vstd::prelude::*;

verus! {

pub(crate) enum Command<'a> {
    Plain(Plain<'a>), Proof, Term, Digits, Macro(Vec<Symbol>), Mp(u32),
}

impl Command<'_> {
    pub(crate) open spec fn value(&self,xs:wire::Symbols) -> wire::Command {
        match self {
            Command::Plain(p) => p.view(),
            Command::Proof => wire::Command::Proof(xs),
            Command::Term => wire::Command::Term(xs),
            Command::Digits => wire::Command::Digits(xs),
            Command::Macro(b) => wire::Command::Macro(input::symbols(b@)),
            Command::Mp(n) => wire::Command::Mp(*n as nat),
        }
    }
}

fn symbol(s:format::Symbol) -> (r:Symbol)
    ensures r.value()==s.view()
{
    Symbol { op:s.op.letter(), number:s.number }
}

fn expression(tokens:&[Token],xs:&mut Vec<Symbol>)
    ensures input::symbols(final(xs)@)==reader::symbols(tokens@)
{
    xs.clear();
    let mut i=0;
    while i<tokens.len()
        invariant i==xs.len() && i<=tokens.len(),
            forall|j:int|0<=j<i ==> (#[trigger] xs@[j]).value()==tokens@[j].symbol.view()
        decreases tokens.len()-i
    {
        xs.push(symbol(tokens[i].symbol));
        i+=1;
    }
    assert(input::symbols(xs@) =~= reader::symbols(tokens@));
}

fn macro_body(src:Vec<format::Symbol>) -> (r:Vec<Symbol>)
    ensures input::symbols(r@)==src@.map_values(|s:format::Symbol| s.view())
{
    let mut xs=Vec::with_capacity(src.len());
    let mut i=0;
    while i<src.len()
        invariant i==xs.len() && i<=src.len(),
            forall|j:int|0<=j<i ==> (#[trigger] xs@[j]).value()==src@[j].view()
        decreases src.len()-i
    {xs.push(symbol(src[i])); i+=1;}
    assert(input::symbols(xs@) =~= src@.map_values(|s:format::Symbol| s.view()));
    xs
}

fn adapt<'a>(c:reader::Command<'a>,tokens:&[Token],xs:&mut Vec<Symbol>)->(out:Command<'a>)
    ensures out.value(input::symbols(final(xs)@))==c.view(tokens@)
{
    match c {
        reader::Command::Plain(p)=>Command::Plain(p),
        reader::Command::Proof=>{expression(tokens,xs); Command::Proof},
        reader::Command::Term=>{expression(tokens,xs); Command::Term},
        reader::Command::Digits=>{expression(tokens,xs); Command::Digits},
        reader::Command::Macro(b)=>Command::Macro(macro_body(b)),
        reader::Command::Mp(n)=>Command::Mp(n),
    }
}

/// Decode one LF-terminated record received from buffered input.
pub(crate) fn command<'a>(record:&'a [u8],tokens:&mut Vec<Token>,xs:&mut Vec<Symbol>,pos:&mut usize)
    -> (out:Result<Command<'a>,&'static str>)
    ensures *final(pos)<=record.len(),match out {
        Ok(c)=>wire::command(record@)==Some(c.value(input::symbols(final(xs)@))) && compact_fields(c.value(input::symbols(final(xs)@))),
        Err(_)=>wire::command(record@) is None,
    }
{
    match reader::command_record(record,tokens,pos) {
        Ok(c)=>{let out=adapt(c,tokens,xs);proof {command_names(record@,out.value(input::symbols(xs@)));}Ok(out)}, Err(e)=>Err(e),
    }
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

/// The expression buffer may be reused across records. It supplies operands
/// for Proof, Term and Digits; all other records carry their own arguments.
pub(crate) fn next<'a>(r:&mut Reader<'a>,tokens:&mut Vec<Token>,xs:&mut Vec<Symbol>,pos:&mut usize)
    -> (out:Result<Option<Command<'a>>,&'static str>)
    requires old(r).wf()
    ensures match out {
        Ok(Some(c)) => final(r).wf() && final(r).source()==old(r).source() && final(r).remaining()<old(r).remaining()
            && final(r).file().recent==old(r).file().recent
            && final(r).file().commands==old(r).file().commands.push(c.value(input::symbols(final(xs)@))),
        Ok(None) => final(r).wf() && final(r).source()==old(r).source() && final(r).file()==old(r).file()
            && wire::parses(old(r).source(),old(r).file())
            && forall|f:wire::File| #[trigger] wire::parses(old(r).source(),f) ==> f==old(r).file(),
        Err(_) => forall|f:wire::File| !#[trigger] wire::parses(old(r).source(),f),
    }
{
    let (c,_)=match r.next(tokens,pos) { Ok(Some(c))=>c, Ok(None)=>return Ok(None), Err(e)=>return Err(e) };
    Ok(Some(adapt(c,tokens,xs)))
}

}
