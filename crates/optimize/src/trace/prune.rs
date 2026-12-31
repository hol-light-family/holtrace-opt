//! Keeps only the lines that the wanted theorems need, without running the
//! proof.
//!
//! The trace is read three times, with about one bit of memory per record,
//! so this also works for raw traces of many gigabytes:
//!
//! 1. forward: count the records, find the named theorems and the inferences
//!    that define constants and types;
//! 2. backward: mark what is needed. References only go backwards in the
//!    file, so one sweep from the end finds everything;
//! 3. forward: write the marked lines in their order, with new numbers.
//!
//! Several threads cut the file into pieces, see `pieces`. The first and the
//! third sweep do them in any order. In the second one, a line says whether
//! those before it are needed, so one thread marks what others have parsed.
//!
//! Traces with and without claims are both supported and keep their format.
//! Selection, order and encoding are those of HOLTrace's holtrace-prune:
//! the output is byte for byte the same.

mod pieces;

use super::{Fields, Line, HEADER, HEADER_CLAIMS};
use inspect::util::{FastMap, FastSet};
use inspect::{Error, Result};
use std::io::{Read, Seek, SeekFrom, Write};

/// Recordings end with the names, so a file that is cut off often has none.
pub const NO_NAMES: &str = "no theorem has a name, so there is nothing to prove. \
    A recording names its theorems at the end: is the file complete?";

/// The four numbered kinds of records, and inferences. With claims a theorem
/// is the `t` line after its inference; without, both are the same line.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Type,
    Term,
    Thm,
    Typedef,
    Inference,
}
use Kind::*;

/// Numbers of the next record of each kind.
type Counts = [usize; 5];

/// Prunes `input` for the theorems called `names`, or all named ones if
/// there are no names. It is an error if a name does not occur, or if the
/// trace names no theorem at all. Returns the number of inferences written.
///
/// Other theorems that these need keep their names, too.
pub fn prune<R: Read + Seek + Send>(input: &mut R, names: &[String], threads: usize, out: &mut dyn Write) -> Result<u64> {
    prune_with(input, names, false, threads, out)
}

/// The same, but only the theorems called `names` have names in the output.
pub fn prune_only<R: Read + Seek + Send>(input: &mut R, names: &[String], threads: usize, out: &mut dyn Write) -> Result<u64> {
    prune_with(input, names, true, threads, out)
}

fn prune_with<R: Read + Seek + Send>(input: &mut R, names: &[String], only: bool, threads: usize, out: &mut dyn Write) -> Result<u64> {
    if threads > 1 {
        // if anything is wrong, one thread goes through the file again and
        // tells the first error
        if let Ok(plan) = pieces::Plan::new(input, names, only, threads, PIECE) {
            return plan.write(input, threads, out);
        }
    }
    prune_alone(input, names, only, out)
}

fn prune_alone<R: Read + Seek>(input: &mut R, names: &[String], only: bool, out: &mut dyn Write) -> Result<u64> {
    let mut survey = Survey::new();
    forward(input, |l| survey.line(l))?;
    survey.choose(names, only)?;
    let mut marks = survey.marks(names);
    let mut at = survey.counts;
    backward(input, |l| marks.line(l, &survey, &mut at))?;
    marks.bits.iter_mut().for_each(RankedBits::count_ranks);
    let mut w = Printer::new(&survey, &marks, out);
    forward(input, |l| w.line(l))?;
    w.flush()?;
    Ok(w.new[Inference as usize])
}

/// Splits a line: calls `f` for each reference and returns the text after
/// the last one. `at` has the numbers of the records before this line.
fn references<'a>(line: &'a [u8], at: &Counts, mut f: impl FnMut(Kind, usize) -> Result<()>) -> Result<&'a [u8]> {
    let (&tag, rest) = line.split_first().ok_or("blank line")?;
    let mut fields = Fields { rest };
    // kinds of the first references, kind of all further ones, text allowed?
    let (first, more, text): (&[Kind], Option<Kind>, bool) = match tag {
        b'a' => (&[], None, true),
        b'b' => {
            for _ in 0..fields.number() {
                f(Type, fields.reference(at[Type as usize]).ok_or("bad reference")?)?;
            }
            (&[], None, true)
        }
        b'c' | b'd' => (&[Type], None, true),
        b'e' | b'f' => (&[Type, Term, Term], None, false),
        b't' => (&[], Some(Term), false),
        b'/' => (&[Thm], None, true),
        b',' | b';' => (&[], None, true),
        b'X' | b'B' | b'R' | b'U' => (&[Term], None, false),
        b'P' | b'V' | b'Z' | b'E' => (&[Thm, Thm], None, false),
        b'F' => (&[Term, Thm], None, false),
        b'S' => (&[Thm], Some(Term), false),
        b'T' => (&[Thm], Some(Type), false),
        b'C' => (&[Term], None, true),
        b'A' => (&[Type, Term, Thm], None, true),
        b'D' => (&[Typedef], None, true),
        _ => return Err(format!("unknown kind of line {:?}", tag as char).into()),
    };
    for &k in first {
        f(k, fields.reference(at[k as usize]).ok_or("bad reference")?)?;
    }
    if let Some(k) = more {
        while !fields.is_empty() {
            f(k, fields.reference(at[k as usize]).ok_or("bad reference")?)?;
        }
    }
    if !text && !fields.is_empty() {
        return Err("text at the end of a line".into());
    }
    Ok(fields.rest)
}

/// Which kinds of records a line makes.
fn records(tag: u8, claims: bool) -> &'static [Kind] {
    match (tag, claims) {
        (b'a' | b'b', _) => &[Type],
        (b'c'..=b'f', _) => &[Term],
        (b't', _) => &[Thm],
        (b'/' | b',' | b';', _) => &[],
        (b'A', true) => &[Inference, Typedef],
        (b'A', false) => &[Inference, Thm, Typedef],
        (_, true) => &[Inference],
        (_, false) => &[Inference, Thm],
    }
}

/// First sweep.
struct Survey {
    header: bool,
    claims: bool,
    counts: Counts,
    /// (theorem, name) in the order of the file
    names: Vec<(usize, Box<[u8]>)>,
    /// inference that defines a constant or type operator, None if built in
    constants: FastMap<Box<[u8]>, Option<usize>>,
    operators: FastMap<Box<[u8]>, Option<usize>>,
    /// inference of each type definition
    typedefs: Vec<usize>,
}

impl Survey {
    fn new() -> Self {
        let built_in = |s: &[&str]| s.iter().map(|s| (s.as_bytes().into(), None)).collect();
        Survey {
            header: true,
            claims: false,
            counts: Counts::default(),
            names: vec![],
            constants: built_in(&["=", "@"]),
            operators: built_in(&["bool", "fun", "ind"]),
            typedefs: vec![],
        }
    }
    fn line(&mut self, l: &[u8]) -> Result<()> {
        if std::mem::take(&mut self.header) {
            self.claims = match l {
                HEADER_CLAIMS => true,
                HEADER => false,
                _ => return Err(super::no_trace(l).into()),
            };
            return Ok(());
        }
        let mut last = 0;
        let text = references(l, &self.counts, |_, i| {
            last = i;
            Ok(())
        })?;
        let inference = self.counts[Inference as usize];
        match l[0] {
            b't' if !self.claims || inference == 0 => return Err("claim without an inference".into()),
            b'/' => self.names.push((last, text.into())),
            b'C' => define(&mut self.constants, text, inference)?,
            b'A' => {
                let mut parts = text.split(|&c| c == b']');
                let (Some(prefix), Some(ty), Some(abs), Some(rep)) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
                    return Err("bad names of a type definition".into());
                };
                if prefix.is_empty() {
                    define(&mut self.constants, abs, inference)?;
                    define(&mut self.constants, rep, inference)?;
                    define(&mut self.operators, ty, inference)?;
                }
                self.typedefs.push(inference);
            }
            _ => {}
        }
        for &k in records(l[0], self.claims) {
            self.counts[k as usize] += 1;
        }
        Ok(())
    }
    /// After the sweep: are there names, and all that are wanted? With `only`,
    /// forgets the others.
    fn choose(&mut self, names: &[String], only: bool) -> Result<()> {
        if self.names.is_empty() {
            return Err(NO_NAMES.into());
        }
        if let Some(n) = names.iter().find(|n| self.names.iter().all(|x| *x.1 != *n.as_bytes())) {
            let hint = if std::path::Path::new(n).exists() { "; words after the input are theorems, not files" } else { "" };
            return Err(format!("the input has no theorem named {n}{hint}").into());
        }
        if only && !names.is_empty() {
            self.names.retain(|x| names.iter().any(|n| *x.1 == *n.as_bytes()));
        }
        Ok(())
    }
    /// The marks before the second sweep: only the wanted theorems.
    fn marks(&mut self, wanted: &[String]) -> Marks {
        self.names.sort_by_key(|n| n.0);
        let mut marks = Marks { bits: self.counts.map(|n| RankedBits { words: vec![0; n / 64 + 1], ranks: vec![] }) };
        for (i, name) in &self.names {
            if wanted.is_empty() || wanted.iter().any(|w| w.as_bytes() == &name[..]) {
                marks.bits[Thm as usize].set(*i);
            }
        }
        marks
    }
}

fn define(table: &mut FastMap<Box<[u8]>, Option<usize>>, name: &[u8], inference: usize) -> Result<()> {
    match table.insert(name.into(), Some(inference)) {
        None => Ok(()),
        Some(_) => Err(format!("{} is defined twice", String::from_utf8_lossy(name)).into()),
    }
}

/// A set of record numbers that can tell how many are below a given one.
struct RankedBits {
    words: Vec<u64>,
    ranks: Vec<u64>,
}

impl RankedBits {
    #[inline]
    fn set(&mut self, i: usize) {
        self.words[i / 64] |= 1 << (i % 64);
    }
    #[inline]
    fn get(&self, i: usize) -> bool {
        self.words[i / 64] >> (i % 64) & 1 == 1
    }
    fn count_ranks(&mut self) {
        self.ranks.clear();
        let mut n = 0;
        for w in &self.words {
            self.ranks.push(n);
            n += w.count_ones() as u64;
        }
    }
    #[inline]
    fn rank(&self, i: usize) -> u64 {
        self.ranks[i / 64] + (self.words[i / 64] & ((1 << (i % 64)) - 1)).count_ones() as u64
    }
}

/// The needed records.
struct Marks {
    bits: [RankedBits; 5],
}

impl Marks {
    /// Second sweep, last line first; `at` counts down.
    fn line(&mut self, l: &[u8], s: &Survey, at: &mut Counts) -> Result<()> {
        let made = records(l[0], s.claims);
        for &k in made {
            at[k as usize] -= 1;
        }
        let at = &*at;
        let needed = made.iter().any(|&k| k != Typedef && self.bits[k as usize].get(at[k as usize]));
        if !needed {
            return Ok(());
        }
        for &k in made {
            self.bits[k as usize].set(at[k as usize]);
        }
        let text = references(l, at, |k, i| {
            match k {
                Typedef => self.bits[Inference as usize].set(s.typedefs[i]),
                _ => self.bits[k as usize].set(i),
            }
            Ok(())
        })?;
        let table = match l[0] {
            b't' => {
                self.bits[Inference as usize].set(at[Inference as usize] - 1);
                return Ok(());
            }
            b'b' => &s.operators,
            b'c' => &s.constants,
            _ => return Ok(()),
        };
        match table.get(text) {
            // this sweep is past a later line and could not mark what it needs
            Some(Some(i)) if *i >= at[Inference as usize] => {
                return Err(format!("{} is used before its definition", String::from_utf8_lossy(text)).into());
            }
            Some(Some(i)) => self.bits[Inference as usize].set(*i),
            Some(None) => {}
            None => return Err(format!("{} is not defined", String::from_utf8_lossy(text)).into()),
        }
        Ok(())
    }
}

/// Third sweep.
struct Printer<'a> {
    survey: &'a Survey,
    marks: &'a Marks,
    header: bool,
    /// numbers of the next record in the input and the output
    old: Counts,
    new: [u64; 5],
    names: std::iter::Peekable<std::slice::Iter<'a, (usize, Box<[u8]>)>>,
    /// the names that are written
    written: FastSet<&'a [u8]>,
    line: Line,
    buffer: Vec<u8>,
    out: &'a mut dyn Write,
}

impl<'a> Printer<'a> {
    fn new(survey: &'a Survey, marks: &'a Marks, out: &'a mut dyn Write) -> Self {
        let names = survey.names.iter().peekable();
        Printer {
            survey,
            marks,
            header: true,
            old: Counts::default(),
            new: [0; 5],
            names,
            written: FastSet::default(),
            line: Line::default(),
            buffer: vec![],
            out,
        }
    }
    fn line(&mut self, l: &[u8]) -> Result<()> {
        if std::mem::take(&mut self.header) {
            self.line.bytes = l.to_vec();
            return self.end();
        }
        let marks = self.marks;
        let made = records(l[0], self.survey.claims);
        let Some(&main) = made.first() else { return Ok(()) };
        if marks.bits[main as usize].get(self.old[main as usize]) {
            let (line, new) = (&mut self.line, &self.new);
            line.start(l[0]);
            if l[0] == b'b' {
                line.number(Fields { rest: &l[1..] }.number(), false);
            }
            let text = references(l, &self.old, |k, i| {
                line.reference(marks.bits[k as usize].rank(i), new[k as usize]);
                Ok(())
            })?;
            line.field(text);
            self.end()?;
            for &k in made {
                self.new[k as usize] += 1;
            }
        }
        for &k in made {
            self.old[k as usize] += 1;
        }
        if made.contains(&Thm) {
            self.names_of(self.old[Thm as usize] - 1)?;
        }
        Ok(())
    }
    /// The names of input theorem `i`, right after it.
    fn names_of(&mut self, i: usize) -> Result<()> {
        while let Some((_, name)) = self.names.next_if(|n| n.0 <= i) {
            if self.marks.bits[Thm as usize].get(i) {
                if name.is_empty() {
                    return Err(super::EMPTY_NAME.into());
                }
                if !self.written.insert(name) {
                    return Err(super::two_theorems(&String::from_utf8_lossy(name)).into());
                }
                let next = self.new[Thm as usize];
                self.line.start(b'/');
                self.line.reference(next - 1, next);
                self.line.field(name);
                self.end()?;
            }
        }
        Ok(())
    }
    fn end(&mut self) -> Result<()> {
        self.buffer.extend_from_slice(&self.line.bytes);
        self.buffer.push(b'\n');
        if self.buffer.len() > CHUNK {
            self.flush()?;
        }
        Ok(())
    }
    fn flush(&mut self) -> Result<()> {
        self.out.write_all(&self.buffer).map_err(|e| Error::from(format!("cannot write: {e}")))?;
        self.buffer.clear();
        Ok(())
    }
}

// ---- reading by lines ----

const CHUNK: usize = 8 << 20;
/// what one of several threads takes at once
const PIECE: usize = 1 << 20;

fn io(e: std::io::Error) -> Error {
    format!("cannot read the trace: {e}").into()
}

/// Calls `f` for each line, without the newline.
fn forward<R: Read + Seek>(input: &mut R, mut f: impl FnMut(&[u8]) -> Result<()>) -> Result<()> {
    input.seek(SeekFrom::Start(0)).map_err(io)?;
    let mut buffer = vec![0; CHUNK];
    let (mut have, mut number) = (0, 0u64);
    loop {
        let n = input.read(&mut buffer[have..]).map_err(io)?;
        have += n;
        let mut start = 0;
        while let Some(len) = buffer[start..have].iter().position(|&c| c == b'\n') {
            number += 1;
            f(&buffer[start..start + len]).map_err(|e| Error::from(format!("line {number}: {e}")))?;
            start += len + 1;
        }
        if n == 0 {
            return if have == 0 && number > 0 { Ok(()) } else { Err("the trace does not end with a newline".into()) };
        }
        buffer.copy_within(start..have, 0);
        have -= start;
        if have == buffer.len() {
            buffer.resize(2 * have, 0);
        }
    }
}

/// Calls `f` for each line but the first, last line first.
fn backward<R: Read + Seek>(input: &mut R, mut f: impl FnMut(&[u8]) -> Result<()>) -> Result<()> {
    let mut end = input.seek(SeekFrom::End(0)).map_err(io)?;
    // `buffer[..n]` is a new chunk and `carry` the incomplete line after it
    let (mut buffer, mut carry) = (vec![], vec![]);
    while end > 0 {
        let start = end.saturating_sub(CHUNK as u64);
        input.seek(SeekFrom::Start(start)).map_err(io)?;
        buffer.resize((end - start) as usize, 0);
        input.read_exact(&mut buffer).map_err(io)?;
        buffer.extend_from_slice(&carry);
        // a newline ends the last line; look for the one before each line
        let mut stop = buffer.len() - 1;
        while let Some(i) = buffer[..stop].iter().rposition(|&c| c == b'\n') {
            f(&buffer[i + 1..stop])?;
            stop = i;
        }
        carry.clear();
        carry.extend_from_slice(&buffer[..=stop]);
        end = start;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::random_proof;
    use crate::trace::claims::Claims;
    use crate::trace::write::write;
    use inspect::util::mix;
    use std::io::Cursor;

    /// Pieces of any size give what one thread gives, and see an error if and
    /// only if it does.
    #[test]
    fn pieces_give_the_same() {
        let (mut fine, mut wrong) = (0, 0);
        for seed in 0..60 {
            let laws = || crate::trace::read::read(include_bytes!("../passes/reprove/laws.50")).unwrap();
            let (mut p, o) = if seed == 0 { laws() } else { random_proof(seed, 10 * seed as usize) };
            let claims = (seed % 2 == 1).then(|| Claims::new(&mut p));
            let mut text = vec![];
            write(&p, &o, claims.as_ref(), &mut text).unwrap();
            let names: Vec<String> = o.named.iter().map(|n| n.1.clone()).collect();
            for change in 0..if seed == 0 { 6 } else { 150 } {
                let random = |k: u32, n: usize| mix(seed as u32, change, k) as usize % n;
                let mut text = text.clone();
                let at = random(1, text.len());
                match change % 6 {
                    0 => {}
                    1 => text[at] = b"!@0123abeSTPC-\n /"[random(2, 17)],
                    2 => _ = text.remove(at),
                    3 => text.insert(at, b"!@0123abeSTPC-\n /"[random(2, 17)]),
                    4 => text.truncate(at),
                    _ => {
                        // a line moves
                        let mut lines: Vec<&[u8]> = text.split_inclusive(|&c| c == b'\n').collect();
                        let line = lines.remove(random(2, lines.len()));
                        lines.insert(random(3, lines.len()), line);
                        text = lines.concat();
                    }
                }
                let wanted = &names[..random(4, names.len() + 1).min(2)];
                let only = change % 4 < 2;
                let mut old = vec![];
                let end = prune_alone(&mut Cursor::new(&text), wanted, only, &mut old);
                let mut input = Cursor::new(&text);
                let size = [1, 30, 1000, 1 << 20][random(5, 4)].max(text.len() / 300);
                let plan = pieces::Plan::new(&mut input, wanted, only, 3, size);
                assert_eq!(plan.is_ok(), end.is_ok(), "seed {seed}, change {change}: {:?} {:?}", plan.err(), end.err());
                let Ok(plan) = plan else {
                    wrong += 1;
                    continue;
                };
                fine += 1;
                let mut new = vec![];
                assert_eq!(plan.write(&mut input, 3, &mut new).unwrap(), end.unwrap());
                assert!(new == old, "seed {seed}, change {change}");
            }
        }
        assert!(fine > 1000 && wrong > 1000, "{fine} {wrong}");
    }
}
