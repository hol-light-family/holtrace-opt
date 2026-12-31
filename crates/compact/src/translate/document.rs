//! The expression lines and declarations selected by the compact writer.
#![allow(unexpected_cfgs)]
use super::assemble::write_document;
use super::macros::{empty_forest, Forest};
use super::RECENT;
use crate::format::{write_number, Symbol};
use inspect::util::trace_name;
#[cfg(feature = "verify")]
use vstd::prelude::*;
#[cfg(all(feature = "verify", verus_keep_ghost))]
use vstd::string::*;

#[cfg_attr(feature = "verify", verus_verify)]
pub(super) struct Builder {
    text: Vec<u8>,
    expressions: Vec<(usize, u8)>,
    forest: Forest,
    error: Option<&'static str>,
}

#[cfg_attr(feature = "verify", verus_verify)]
pub(super) struct Document {
    text: Vec<u8>,
    expressions: Vec<(usize, u8)>,
    forest: Forest,
}

#[cfg(feature = "verify")]
verus! {
spec fn boundary(bytes:Seq<u8>, at:int) -> bool {
    0<=at<=bytes.len() && (at==0 || bytes[at-1]==10)
}
spec fn starts_record(bytes:Seq<u8>,entry:(usize,u8)) -> bool {
    (entry.1==b':' || entry.1==b'=') && boundary(bytes,entry.0 as int)
}
spec fn offsets(bytes:Seq<u8>,es:Seq<(usize,u8)>) -> bool {
    crate::spec::writer::positions(bytes,es) && forall|i:int| 0<=i<es.len() ==> starts_record(bytes,#[trigger] es[i])
}
proof fn extend_text(a:Seq<u8>,b:Seq<u8>,es:Seq<(usize,u8)>)
    requires a.is_prefix_of(b), offsets(a,es)
    ensures offsets(b,es)
{
    assert forall|i:int|0<=i<es.len() implies starts_record(b,#[trigger] es[i]) by {
        let at=es[i].0;
        if at>0 {assert(a[at-1]==b[at-1]);}
    }
}
impl Builder {
    pub(super) closed spec fn layout(&self) -> bool {
        self.forest.input().valid() && offsets(self.text@,self.expressions@)
            && (self.error is None ==> (self.expressions.len()==self.forest.input().roots.len()
                || (self.expressions.len()==self.forest.input().roots.len()+1 && self.forest.input().pending==0)))
    }
}
impl Document {
    #[verifier::type_invariant]
    spec fn ready(&self) -> bool {
        self.forest.input().valid() && offsets(self.text@,self.expressions@)
            && self.expressions.len()==self.forest.input().roots.len() && self.forest.input().pending==0
            && boundary(self.text@,self.text.len() as int)
    }
    pub(super) closed spec fn assembles(&self, bytes:Seq<u8>) -> bool {
        self.ready() && exists|c:super::check_compression::Candidate| c.preserves(&self.forest.input()) &&
            bytes==self.encoded(&c)
    }

    closed spec fn encoded(&self,c:&super::check_compression::Candidate) -> Seq<u8> {
        crate::spec::writer::file_bytes(RECENT, self.text@, self.expressions@, c.macros@, c.expressions@)
    }
}
}

#[cfg_attr(feature="verify",verus_spec(r => ensures r.layout()))]
pub(super) fn start() -> Builder {
    Builder { text: Vec::new(), expressions: Vec::new(), forest: empty_forest(), error: None }
}

impl Builder {
    /// Start a line after the preceding marker has collected one whole tree.
    #[cfg_attr(feature="verify",verus_spec(requires old(self).layout() ensures final(self).layout()))]
    pub(super) fn expression(&mut self, kind: u8) {
        if self.error.is_some() {
            return;
        }
        if !self.forest.complete_at(self.expressions.len()) {
            self.error = Some("a compact expression does not contain exactly one complete tree");
            return;
        }
        if (kind != b':' && kind != b'=') || !at_boundary(&self.text, self.text.len()) {
            self.error = Some("a compact expression must start a proof or term record");
            return;
        }
        self.expressions.push((self.text.len(), kind));
        #[cfg(feature = "verify")]
        proof! {
            assert forall|i:int| 0<=i<self.expressions.len() implies starts_record(self.text@,#[trigger] self.expressions@[i]) by {
                if i<old(self).expressions.len() {assert(self.expressions@[i]==old(self).expressions@[i]);}
            }
            assert forall|i:int| 0<=i<self.expressions.len() implies (#[trigger] self.expressions@[i]).0<=self.text.len()
                    && (i==0 || self.expressions@[i-1].0<=self.expressions@[i].0) by {
                if i<old(self).expressions.len() {assert(self.expressions@[i]==old(self).expressions@[i]);}
                else if i>0 {assert(self.expressions@[i-1]==old(self).expressions@[i-1]);}
            }
        }
    }

    #[cfg_attr(feature="verify",verus_spec(requires old(self).layout() ensures final(self).layout()))]
    pub(super) fn symbol(&mut self, x: Symbol, operands: u32) {
        if self.error.is_some() {
            return;
        }
        if self.forest.complete_at(self.expressions.len()) {
            self.error = Some("a compact expression has a symbol outside its marked line");
            return;
        }
        if self.forest.len() >= u32::MAX as usize {
            self.error = Some("a compact document has too many expression symbols");
            return;
        }
        self.forest.push(x, operands);
    }

    #[cfg_attr(feature="verify",verus_spec(requires old(self).layout() ensures final(self).layout()))]
    pub(super) fn word(&mut self, c: u8) {
        self.text.push(c);
        #[cfg(feature = "verify")]
        proof! {extend_text(old(self).text@,self.text@,self.expressions@);}
    }
    #[cfg_attr(feature="verify",verus_spec(requires old(self).layout() ensures final(self).layout()))]
    pub(super) fn text(&mut self, s: &[u8]) {
        self.text.extend_from_slice(s);
        #[cfg(feature = "verify")]
        proof! {extend_text(old(self).text@,self.text@,self.expressions@);}
    }
    pub(super) fn name(&mut self, name: &str) -> inspect::Result<()> {
        self.text(trace_name(name.as_bytes())?.as_bytes());
        Ok(())
    }
    #[cfg_attr(feature="verify",verus_spec(requires old(self).layout() ensures final(self).layout()))]
    pub(super) fn number(&mut self, n: u32) {
        write_number(n, &mut self.text);
        #[cfg(feature = "verify")]
        proof! {extend_text(old(self).text@,self.text@,self.expressions@);}
    }

    #[cfg_attr(feature = "verify", verus_verify)]
    pub(super) fn finish(self) -> Result<Document, &'static str> {
        if let Some(e) = self.error {
            return Err(e);
        }
        if !self.forest.complete_at(self.expressions.len()) {
            return Err("a compact expression does not contain exactly one complete tree");
        }
        if !at_boundary(&self.text, self.text.len()) {
            return Err("the final compact declaration is not LF-terminated");
        }
        if !self.forest.valid_input() || !valid_positions(&self.expressions, &self.text) {
            return Err("a compact expression has an invalid source range");
        }
        Ok(Document { text: self.text, expressions: self.expressions, forest: self.forest })
    }
}

#[cfg_attr(feature="verify",verus_spec(r => ensures r==boundary(text@,at as int)))]
fn at_boundary(text: &[u8], at: usize) -> bool {
    at <= text.len() && (at == 0 || text[at - 1] == b'\n')
}

#[cfg_attr(feature="verify",verus_spec(r => ensures r ==> offsets(text@,es@)))]
fn valid_positions(es: &[(usize, u8)], text: &[u8]) -> bool {
    let mut i = 0;
    let mut previous = 0;
    while i < es.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i<=es.len() && (i>0 ==> previous==es@[i-1].0)
            && (forall|j:int|0<=j<i ==> starts_record(text@,#[trigger] es@[j]))
            && (forall|j:int|0<=j<i ==> (#[trigger] es@[j]).0<=text.len() && (j==0 || es@[j-1].0<=es@[j].0)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((es.len() - i,));
        let pos = es[i].0;
        let kind = es[i].1;
        if pos < previous || !at_boundary(text, pos) || (kind != b':' && kind != b'=') {
            return false;
        }
        #[cfg(feature = "verify")]
        proof! {
            assert(starts_record(text@, es@[i as int]));
            assert forall|j:int| 0<=j<=i implies starts_record(text@, #[trigger] es@[j])
                && es@[j].0<=text.len() && (j==0 || es@[j-1].0<=es@[j].0) by {
                if j==i { assert(es@[j].0==pos); }
            }
        }
        previous = pos;
        i += 1;
    }
    true
}

impl Document {
    /// The whole file: the header, the macros, and the lines.
    #[cfg_attr(feature="verify",verus_spec(r => ensures self.assembles(r@)))]
    pub(super) fn assemble(self) -> Vec<u8> {
        #[cfg(feature = "verify")]
        proof! { use_type_invariant(&self); }
        let c = self.forest.compress();
        let mut out = Vec::new();
        out.extend_from_slice(crate::reader::HEADER_TEXT.as_bytes());
        write_number(RECENT, &mut out);
        out.push(b'\n');
        #[cfg(feature = "verify")]
        proof! { assert(out@==crate::reader::HEADER_TEXT.spec_bytes()+verify::compact_wire::number::base32(RECENT as nat)+seq![10u8]); }
        write_document(&mut out, &self.text, &self.expressions, &c.macros, &c.expressions);
        #[cfg(feature = "verify")]
        proof! {
            assert(out@==self.encoded(&c));
            assert(self.assembles(out@)) by {
                assert(exists|w:super::check_compression::Candidate| w.preserves(&self.forest.input()) && out@==self.encoded(&w)) by {
                    assert(c.preserves(&self.forest.input()));
                }
            }
        }
        out
    }
}
