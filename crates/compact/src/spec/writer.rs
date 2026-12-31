//! Macro compression and the bytes assembled from a compact document.
use crate::translate::check_compression::Candidate;
#[cfg(verus_keep_ghost)]
use crate::{
    format::Symbol,
    translate::check_compression::{symbols, Source},
};
#[cfg(verus_keep_ghost)]
use holtrace_spec::compact::{compression as model, cursor, wire as grammar};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::*;

verus! {

impl Candidate {
    pub(crate) open spec fn bodies(&self) -> cursor::Macros {
        self.macros@.map_values(|body:Vec<Symbol>|body@.map_values(|x:Symbol|x.view()))
    }
    #[verifier::opaque]
    pub(crate) open spec fn line_matches(&self,src:&Source,i:int) -> bool {
        model::same_line(self.bodies(),symbols(self.expressions@[i]@),src.line(i))
    }
    /// Expanding each expression through the macro dictionary reproduces the
    /// original symbols and the operand count at every use.
    pub(crate) open spec fn preserves(&self, src: &Source) -> bool {
        &&& cursor::acyclic(self.bodies())
        &&& self.expressions.len() == src.roots.len()
        &&& forall|i: int| 0 <= i < src.roots.len() ==> #[trigger] self.line_matches(src, i)
    }
}

/// Interleave the compressed expression lines with the document's declarations.
/// Each marker gives the byte offset and the kind of the expression to insert.
pub(crate) open spec fn file_bytes(recent: u32, text: Seq<u8>, markers: Seq<(usize, u8)>,
    macros: Seq<Vec<Symbol>>, expressions: Seq<Vec<Symbol>>) -> Seq<u8>
{
    let n = markers.len();
    let last = if n == 0 { 0int } else { markers[n - 1].0 as int };
    crate::reader::HEADER_TEXT.spec_bytes() + verify::compact_wire::number::base32(recent as nat) + seq![10u8]
        + macro_bytes(macros) + inserted(text, markers, expressions, n) + text.skip(last)
}

pub(crate) open spec fn encoded_symbols(xs: Seq<Symbol>) -> Seq<u8>
    decreases xs.len()
{
    if xs.len()==0 { seq![] } else { encoded_symbols(xs.drop_last()) + xs.last().encoding() }
}

pub(crate) open spec fn encoded_line(kind:u8, xs:Seq<Symbol>) -> Seq<u8> {
    seq![kind] + encoded_symbols(xs) + seq![10u8]
}

pub(crate) open spec fn macro_bytes(ms: Seq<Vec<Symbol>>) -> Seq<u8>
    decreases ms.len()
{
    if ms.len()==0 { seq![] }
    else { macro_bytes(ms.drop_last()) + encoded_line(b'!',ms.last()@) }
}

pub(crate) open spec fn inserted(text:Seq<u8>, es:Seq<(usize,u8)>, xs:Seq<Vec<Symbol>>, n:nat) -> Seq<u8>
    decreases n
{
    if n==0 { seq![] } else {
        let i=(n-1) as int;
        let from=if i==0 { 0int } else { es[i-1].0 as int };
        inserted(text,es,xs,(n-1) as nat) + text.subrange(from,es[i].0 as int) + encoded_line(es[i].1,xs[i]@)
    }
}

pub(crate) open spec fn positions(text:Seq<u8>, es:Seq<(usize,u8)>) -> bool {
    forall|i:int| 0 <= i < es.len() ==> (#[trigger] es[i]).0 <= text.len()
        && (i==0 || es[i-1].0 <= es[i].0)
}

pub(crate) open spec fn encodable(x: Symbol) -> bool {
    let op = x.op as u8;
    (grammar::numbered(op) || grammar::unnumbered(op))
        && (grammar::numbered(op) || x.number == 0)
        && (op != b'Y' || x.number < 0x4000_0000)
}

}
