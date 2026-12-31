//! Streaming decoder for the HOLTrace-c file grammar.
#![allow(unexpected_cfgs)]
use super::format::Symbol;
use super::bytes::{header, line, macro_body, plain, read_symbol};
pub use super::bytes::{Plain, Ref, HEADER_TEXT};
#[cfg(all(feature = "wire-proof", verus_keep_ghost))]
use super::{contract, reader_proof::*};
#[cfg(feature = "wire-proof")]
use holtrace_spec::compact::wire as grammar;
#[cfg(feature = "wire-proof")]
use vstd::prelude::*;

/// End offset in the original record, for diagnostics during evaluation.
#[cfg_attr(feature = "wire-proof", verus_verify)]
pub struct Token {
    pub symbol: Symbol,
    pub end: usize,
}

/// Expression records use the reusable token buffer supplied to `next`.
#[cfg_attr(feature = "wire-proof", verus_verify)]
pub enum Command<'a> {
    Plain(Plain<'a>),
    Proof,
    Term,
    Digits,
    Macro(Vec<Symbol>),
    Mp(u32),
}

#[cfg(feature = "wire-proof")]
verus! {
pub open spec fn symbols(xs: Seq<Token>) -> grammar::Symbols {
    xs.map_values(|x: Token| x.symbol.view())
}

impl Command<'_> {
    pub open spec fn view(&self, xs: Seq<Token>) -> grammar::Command {
        match self {
            Self::Plain(p) => p.view(),
            Self::Proof => grammar::Command::Proof(symbols(xs)),
            Self::Term => grammar::Command::Term(symbols(xs)),
            Self::Digits => grammar::Command::Digits(symbols(xs)),
            Self::Macro(ms) => grammar::Command::Macro(ms@.map_values(|s: Symbol| s.view())),
            Self::Mp(n) => grammar::Command::Mp(*n as nat),
        }
    }
}
}

#[cfg_attr(feature = "wire-proof", verus_spec(r =>
    requires *old(pos) == 1, body.len() > 0,
    ensures *final(pos) <= body.len(), match r {
        Ok(()) => grammar::symbols(body@, 1) == Some(symbols(final(tokens)@)),
        Err(_) => grammar::symbols(body@, 1) is None,
    }
))]
fn expression(body: &[u8], tokens: &mut Vec<Token>, pos: &mut usize) -> Result<(), &'static str> {
    tokens.clear();
    let mut rest = &body[1..];
    while !rest.is_empty() {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([verus_proof_expr!({
            let i = *pos as int;
            &&& 1 <= i <= body.len() && rest@ == body@.skip(i)
            &&& grammar::symbols(body@, 1) == match grammar::symbols(body@, i) {
                Some(tail) => Some(symbols(tokens@) + tail), None => None,
            }
        })]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((rest.len(),));
        #[cfg(feature = "wire-proof")]
        proof! { grammar::token_suffix(body@, *pos as int); }
        let result = read_symbol(&mut rest);
        *pos = body.len() - rest.len();
        let symbol = result?;
        tokens.push(Token { symbol, end: *pos });
        #[cfg(feature = "wire-proof")]
        proof! {
            let prefix = symbols(tokens@.drop_last());
            assert(symbols(tokens@) =~= prefix.push(symbol.view()));
            if let Some(tail) = grammar::symbols(body@, *pos as int) {
                assert(prefix + (seq![symbol.view()] + tail) =~= symbols(tokens@) + tail);
            }
        }
    }
    Ok(())
}

#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures
    *final(pos) <= body.len(),
    match r {
        Ok(c) => grammar::command(body@.push(10u8)) == Some(c.view(final(tokens)@)),
        Err(_) => grammar::command(body@.push(10u8)) is None,
    }
))]
fn command<'a>(body: &'a [u8], tokens: &mut Vec<Token>, pos: &mut usize) -> Result<Command<'a>, &'static str> {
    #[cfg(feature = "wire-proof")]
    proof! {
        reveal(grammar::command_body);
        assert(body@.push(10u8).drop_last() =~= body@);
        assert(holtrace_spec::spelling::read::framed(body@.push(10u8)) == grammar::printable(body@));
    }
    if body.is_empty() {
        *pos = 0;
        return Err("empty line");
    }
    *pos = 1;
    let kind = body[0];
    match kind {
        b'a' | b'b' | b'c' | b'd' | b'X' | b'C' | b'A' | b'D' | b'/' => {
            let p = plain(body, pos)?;
            Ok(Command::Plain(p))
        }
        b'=' | b':' | b'N' | b'!' | b'M' => {
            if kind == b'!' {
                let mut rest = &body[1..];
                let result = macro_body(&mut rest);
                *pos = body.len() - rest.len();
                #[cfg(feature = "wire-proof")]
                proof! { grammar::symbols_suffix(body@, 1, 1); }
                let xs = result?;
                #[cfg(feature = "wire-proof")]
                proof! { grammar::expression_printable(body@); }
                return Ok(Command::Macro(xs));
            }
            expression(body, tokens, pos)?;
            #[cfg(feature = "wire-proof")]
            proof! { grammar::expression_printable(body@); }
            match kind {
                b'=' => Ok(Command::Proof),
                b':' => Ok(Command::Term),
                b'N' => Ok(Command::Digits),
                _ => {
                    if tokens.len() == 1 && tokens[0].symbol.op.letter() == b'#' {
                        Ok(Command::Mp(tokens[0].symbol.number))
                    } else {
                        Err("the number of a theorem is expected")
                    }
                }
            }
        }
        _ => Err("unknown kind of line"),
    }
}

/// Decode one LF-terminated header, as supplied by a buffered line reader.
#[cfg_attr(feature="wire-proof",verus_spec(r => ensures match r {
    Ok(n)=>grammar::header(record@)==Some(n as nat), Err(_)=>grammar::header(record@) is None,
}))]
pub fn header_record(record: &[u8]) -> Result<u32, &'static str> {
    if record.is_empty() || record[record.len() - 1] != b'\n' {
        return Err("the header does not end with a newline");
    }
    let payload = &record[..record.len() - 1];
    #[cfg(feature = "wire-proof")]
    proof! {assert(record@.drop_last() =~= payload@);}
    let n = header(payload)?;
    #[cfg(feature = "wire-proof")]
    proof! {
        grammar::header_printable(payload@);
        assert(record@ =~= payload@.push(10u8));
        assert forall|i:int|0<=i<record@.len()-1 implies 32<=#[trigger] record@[i]<=126 by {
            assert(record@[i]==payload@[i]);
        }
        assert(holtrace_spec::spelling::read::framed(record@));
    }
    Ok(n)
}

/// Decode one LF-terminated command. Token ends and the diagnostic column
/// are byte offsets from the start of this record.
#[cfg_attr(feature="wire-proof",verus_spec(r => ensures *final(pos)<=record.len(), match r {
    Ok(c)=>grammar::command(record@)==Some(c.view(final(tokens)@)), Err(_)=>grammar::command(record@) is None,
}))]
pub fn command_record<'a>(record: &'a [u8], tokens: &mut Vec<Token>, pos: &mut usize) -> Result<Command<'a>, &'static str> {
    if record.is_empty() || record[record.len() - 1] != b'\n' {
        *pos = record.len();
        return Err("the last line does not end with a newline: is the file complete?");
    }
    let payload = &record[..record.len() - 1];
    #[cfg(feature = "wire-proof")]
    proof! {assert(record@ == payload@.push(10u8));}
    command(payload, tokens, pos)
}

/// One parsed record at a time. Names borrow the original file and the
/// caller reuses its token buffer for each expression.
#[cfg_attr(feature = "wire-proof", verus_verify)]
pub struct Reader<'a> {
    rest: &'a [u8],
    pub recent: u32,
    #[cfg(feature = "wire-proof")]
    _original: Ghost<Seq<u8>>,
    #[cfg(feature = "wire-proof")]
    _records: Ghost<Seq<Seq<u8>>>,
    #[cfg(feature = "wire-proof")]
    _parsed: Ghost<grammar::File>,
}

#[cfg(feature = "wire-proof")]
verus! {
impl Reader<'_> {
    pub closed spec fn source(&self) -> Seq<u8> { self._original@ }
    pub closed spec fn file(&self) -> grammar::File { self._parsed@ }
    pub closed spec fn remaining(&self) -> nat { self.rest@.len() }

    pub closed spec fn wf(&self) -> bool {
        &&& self._records@.len() > 0
        &&& grammar::decode(self._records@) == Some(self.file())
        &&& self.file().recent == self.recent
        &&& self._records@.flatten() + self.rest@ == self.source()
        &&& self.rest@.len() > 0 ==> self.rest@.last() == 10
        &&& forall|i: int| 0 <= i<self._records@.len() ==>
            holtrace_spec::spelling::read::lf_record(#[trigger] self._records@[i])
    }
}

fn terminated(_payload: &[u8]) -> (r: Ghost<Seq<u8>>)
    ensures r@ == _payload@.push(10u8)
{ Ghost(_payload@.push(10u8)) }

fn initial_reader<'a>(_data: &[u8], rest: &'a [u8], recent: u32, _header: Ghost<Seq<u8>>) -> (r: Reader<'a>)
    ensures r.source() == _data@ && r.rest == rest && r.recent == recent && r._records@ == seq![_header@]
        && r.file() == (grammar::File { recent: recent as nat, commands: seq![] })
{
    let ghost records = seq![_header@];
    let ghost parsed = grammar::File { recent: recent as nat, commands: seq![] };
    Reader { rest, recent, _original: Ghost(_data@), _records: Ghost(records), _parsed: Ghost(parsed) }
}


}

#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures contract::start_reader(data@, r)))]
pub fn start<'a>(data: &'a [u8]) -> Result<Reader<'a>, &'static str> {
    if data.last() != Some(&b'\n') {
        #[cfg(feature = "wire-proof")]
        proof! { reject_before_lf(data@); }
        return Err("the last line does not end with a newline: is the file complete?");
    }
    let mut rest = data;
    let payload = match line(&mut rest)? {
        Some(payload) => payload,
        None => return Err("not a HOLTrace-c file: unknown first line"),
    };
    #[cfg(feature = "wire-proof")]
    let record = terminated(payload);
    #[cfg(feature = "wire-proof")]
    proof! {
        complete_record(payload@);
        assert(record@.drop_last() =~= payload@);
        assert(record@ =~= payload@ + seq![10u8]);
        seq![record@].lemma_flatten_singleton();
        assert(seq![record@].flatten() =~= record@);
    }
    let recent = match header(payload) {
        Ok(n) => n,
        Err(e) => {
            #[cfg(feature = "wire-proof")]
            proof! {
                let rs = seq![record@];
                assert(grammar::decode(rs) is None);
                assert(rs.flatten().is_prefix_of(data@));
                assert forall|i: int| 0 <= i<rs.len() implies holtrace_spec::spelling::read::lf_record(#[trigger] rs[i]) by {};
                grammar::rejected_prefix(rs, data@);
            }
            return Err(e);
        }
    };
    #[cfg(feature = "wire-proof")]
    proof! {
        grammar::header_printable(payload@);
        assert(holtrace_spec::spelling::read::framed(record@));
        assert(rest@.len() > 0 ==> rest@.last() == data@.last());
    }
    #[cfg(feature = "wire-proof")]
    let reader = initial_reader(data, rest, recent, record);
    #[cfg(not(feature = "wire-proof"))]
    let reader = Reader { rest, recent };
    Ok(reader)
}

impl<'a> Reader<'a> {
    /// The size of the recent-theorem table, as read from the header.
    #[cfg_attr(feature="wire-proof",verus_spec(r => requires self.wf() ensures r==self.file().recent))]
    pub fn recent(&self) -> u32 {
        self.recent
    }

    #[cfg_attr(feature = "wire-proof", verus_spec(r => requires old(self).wf(),
        ensures contract::next_record(old(self), final(self), final(tokens)@, r)))]
    pub fn next(&mut self, tokens: &mut Vec<Token>, pos: &mut usize) -> Result<Option<(Command<'a>, usize)>, &'static str> {
        let payload = match line(&mut self.rest)? {
            Some(payload) => payload,
            None => {
                #[cfg(feature = "wire-proof")]
                proof! {
                    let bytes = old(self).source();
                    let file = old(self).file();
                    assert(self._records@.flatten() =~= bytes);
                    assert(grammar::parses(bytes, file));
                    assert forall|f: grammar::File| #[trigger] grammar::parses(bytes, f) implies f == file by {
                        grammar::parse_unique(bytes, file, f);
                    }
                }
                return Ok(None);
            }
        };
        #[cfg(feature = "wire-proof")]
        let _record = terminated(payload);
        #[cfg(feature = "wire-proof")]
        proof! {
            complete_record(payload@);
            assert(_record@ =~= payload@ + seq![10u8]);
            self._records@.lemma_flatten_push(_record@);
            let rs = self._records@.push(_record@);
            assert(rs.drop_last() =~= self._records@);
            assert(rs.flatten() + self.rest@ =~= old(self).source());
            assert(rs.flatten().is_prefix_of(old(self).source()));
            assert forall|i: int| 0 <= i<rs.len() implies holtrace_spec::spelling::read::lf_record(#[trigger] rs[i]) by {
                if i<self._records@.len() { assert(rs[i] == self._records@[i]); }
            }
            if self.rest@.len() > 0 { assert(self.rest@.last() == old(self).rest@.last()); }
        }
        match command(payload, tokens, pos) {
            Ok(cmd) => {
                #[cfg(feature = "wire-proof")]
                proof! {
                    *self._records.borrow_mut() = self._records@.push(_record@);
                    *self._parsed.borrow_mut() = grammar::File { commands: self.file().commands.push(cmd.view(tokens@)), ..self.file() };
                }
                Ok(Some((cmd, payload.len())))
            }
            Err(e) => {
                #[cfg(feature = "wire-proof")]
                proof! { grammar::rejected_prefix(self._records@.push(_record@), old(self).source()); }
                Err(e)
            }
        }
    }
}
