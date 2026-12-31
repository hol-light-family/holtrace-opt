//! Contracts of the executable HOLTrace-c reader.
//! Each command borrows its names and refers to the reader's current token buffer.
#[cfg(verus_keep_ghost)]
use super::reader::{Command, Reader, Token};
#[cfg(verus_keep_ghost)]
use holtrace_spec::compact::wire;
use vstd::prelude::*;

verus! {

pub open spec fn start_reader(data: Seq<u8>, result: Result<Reader<'_>, &'static str>) -> bool {
    match result {
        Ok(reader) => reader.wf() && reader.source() == data && reader.file().commands.len() == 0,
        Err(_) => forall|f: wire::File| !#[trigger] wire::parses(data, f),
    }
}

/// A record advances the abstract command sequence. At EOF that sequence
/// is the unique parse of the original file. A decoding error excludes a parse.
pub open spec fn next_record(before: &Reader, after: &Reader, tokens: Seq<Token>,
    result: Result<Option<(Command<'_>, usize)>, &'static str>) -> bool
{
    match result {
        Ok(Some((cmd, _))) => {
            &&& after.wf() && after.source() == before.source()
            &&& after.remaining() < before.remaining()
            &&& after.file().recent == before.file().recent
            &&& after.file().commands == before.file().commands.push(cmd.view(tokens))
        },
        Ok(None) => {
            &&& after.wf() && after.source() == before.source() && after.file() == before.file()
            &&& wire::parses(before.source(), before.file())
            &&& forall|f: wire::File| #[trigger] wire::parses(before.source(), f) ==> f == before.file()
        },
        Err(_) => forall|f: wire::File| !#[trigger] wire::parses(before.source(), f),
    }
}

}
