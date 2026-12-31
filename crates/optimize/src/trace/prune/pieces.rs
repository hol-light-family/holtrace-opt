//! Pruning on several threads, with the same output.
//!
//! A first look at the file cuts it into pieces of whole lines and counts the
//! records before each one. Then a line can be parsed without the pieces
//! before it.

use super::*;
use inspect::util::{in_order, NONE};

/// Some lines of the file.
#[derive(Clone, Copy)]
struct Piece {
    start: u64,
    length: usize,
    /// records before it
    at: Counts,
}

/// What the third sweep needs.
pub struct Plan {
    survey: Survey,
    marks: Marks,
    pieces: Vec<Piece>,
}

impl Plan {
    /// The first two sweeps, for pieces of about `size` bytes. An error only
    /// says that something is wrong.
    pub fn new<R: Read + Seek + Send>(input: &mut R, names: &[String], only: bool, threads: usize, size: usize) -> Result<Plan> {
        let mut survey = Survey::new();
        let pieces = cut(input, &mut survey, threads, size)?;
        let claims = survey.claims;
        let look = |piece: Result<(Piece, Vec<u8>)>| {
            let (piece, text) = piece?;
            let mut s = Survey {
                header: false,
                claims,
                counts: piece.at,
                constants: FastMap::default(),
                operators: FastMap::default(),
                ..Survey::new()
            };
            lines(&text).try_for_each(|l| s.line(l))?;
            Ok(s)
        };
        in_order(threads, read(input, pieces.iter()), look, |s: Result<Survey>| {
            let s = s?;
            survey.names.extend(s.names);
            survey.typedefs.extend(s.typedefs);
            for (all, some) in [(&mut survey.constants, s.constants), (&mut survey.operators, s.operators)] {
                some.into_iter().try_for_each(|(name, i)| define(all, &name, i.unwrap_or(0)))?;
            }
            Ok::<_, Error>(())
        })?;
        survey.choose(names, only)?;

        let marks = mark(input, &mut survey, &pieces, names, threads)?;
        let mut written = FastSet::default();
        for (_, name) in survey.names.iter().filter(|n| marks.bits[Thm as usize].get(n.0)) {
            if name.is_empty() || !written.insert(name) {
                return Err("bad name".into());
            }
        }
        Ok(Plan { survey, marks, pieces })
    }

    /// The third sweep.
    pub fn write<R: Read + Seek + Send>(&self, input: &mut R, threads: usize, out: &mut dyn Write) -> Result<u64> {
        let (survey, marks) = (&self.survey, &self.marks);
        let print = |piece: Result<(Piece, Vec<u8>)>| {
            let (Piece { at, .. }, text) = piece?;
            let mut bytes = Vec::with_capacity(text.len());
            let mut w = Printer::new(survey, marks, &mut bytes);
            w.header = false;
            w.old = at;
            w.new = KINDS.map(|k| marks.bits[k as usize].rank(at[k as usize]));
            w.names = survey.names[survey.names.partition_point(|n| n.0 < at[Thm as usize])..].iter().peekable();
            lines(&text).try_for_each(|l| w.line(l))?;
            w.flush()?;
            Ok(bytes)
        };
        let mut write = |bytes: &[u8]| out.write_all(bytes).map_err(|e| Error::from(format!("cannot write: {e}")));
        write(if survey.claims { HEADER_CLAIMS } else { HEADER })?;
        write(b"\n")?;
        in_order(threads, read(input, self.pieces.iter()), print, |bytes: Result<Vec<u8>>| write(&bytes?))?;
        Ok(marks.bits[Inference as usize].rank(survey.counts[Inference as usize]))
    }
}

const KINDS: [Kind; 5] = [Type, Term, Thm, Typedef, Inference];

/// The lines of a text that ends with a newline.
fn lines(text: &[u8]) -> impl Iterator<Item = &[u8]> {
    text.strip_suffix(b"\n").map(|t| t.split(|&c| c == b'\n')).into_iter().flatten()
}

/// Reads one piece after the other.
fn read<'a, R: Read + Seek + Send>(
    input: &'a mut R,
    pieces: impl Iterator<Item = &'a Piece> + Send + 'a,
) -> impl Iterator<Item = Result<(Piece, Vec<u8>)>> + Send + 'a {
    pieces.map(move |&piece| {
        let mut text = vec![0; piece.length];
        input.seek(SeekFrom::Start(piece.start)).and_then(|_| input.read_exact(&mut text)).map_err(io)?;
        Ok((piece, text))
    })
}

/// Reads the first line, cuts the others into pieces, and counts all records.
fn cut<R: Read + Seek + Send>(input: &mut R, survey: &mut Survey, threads: usize, size: usize) -> Result<Vec<Piece>> {
    let end = input.seek(SeekFrom::End(0)).map_err(io)?;
    input.seek(SeekFrom::Start(0)).map_err(io)?;
    let mut first = vec![0; end.min(HEADER.len() as u64 + 1) as usize];
    input.read_exact(&mut first).map_err(io)?;
    let first = first.split(|&c| c == b'\n').next().unwrap_or_default();
    survey.line(first)?;
    let claims = survey.claims;

    let mut start = first.len() as u64 + 1;
    input.seek(SeekFrom::Start(start)).map_err(io)?;
    // the beginning of a line whose end is not read yet
    let mut carry = vec![];
    let texts = std::iter::from_fn(|| {
        let mut text = std::mem::take(&mut carry);
        loop {
            let have = text.len();
            match input.by_ref().take(size as u64).read_to_end(&mut text) {
                Err(e) => return Some(Err(io(e))),
                Ok(0) if have == 0 => return None,
                Ok(0) => return Some(Err("the last line has no end".into())),
                Ok(_) => {}
            }
            if let Some(i) = text[have..].iter().rposition(|&c| c == b'\n') {
                carry = text.split_off(have + i + 1);
                return Some(Ok(text));
            }
        }
    });
    let count = |text: Result<Vec<u8>>| {
        let text = text?;
        let mut n = Counts::default();
        for l in lines(&text) {
            let made = records(*l.first().ok_or("blank line")?, claims);
            made.iter().for_each(|&k| n[k as usize] += 1);
        }
        Ok((text.len(), n))
    };
    let (mut pieces, mut at) = (vec![], Counts::default());
    in_order(threads, texts, count, |found: Result<(usize, Counts)>| {
        let (length, n) = found?;
        pieces.push(Piece { start, length, at });
        start += length as u64;
        KINDS.iter().for_each(|&k| at[k as usize] += n[k as usize]);
        Ok::<_, Error>(())
    })?;
    survey.counts = at;
    Ok(pieces)
}

/// The lines of a piece for the second sweep. All records have numbers in one
/// list, one kind after the other.
struct Parsed {
    /// records before the end of the piece
    end: Counts,
    /// for each line its first character, and the end of what it needs in
    /// `needs`
    lines: Vec<(u8, u32)>,
    /// records; NONE if a line is wrong, which matters only if it is needed
    needs: Vec<u32>,
}

/// The second sweep.
fn mark<R: Read + Seek + Send>(input: &mut R, s: &mut Survey, pieces: &[Piece], names: &[String], threads: usize) -> Result<Marks> {
    // where each kind starts in the list of all
    let (mut first, mut all) = ([0; 5], 0);
    for k in KINDS {
        first[k as usize] = all;
        all += s.counts[k as usize] / 64 * 64 + 64;
    }
    if all >= NONE as usize {
        return Err("too many records".into());
    }
    let mut marks = s.marks(names);
    let mut words = vec![];
    KINDS.iter().for_each(|&k| words.append(&mut marks.bits[k as usize].words));
    let mut bits = RankedBits { words, ranks: vec![] };

    let s = &*s;
    let parse = |piece: Result<(Piece, Vec<u8>)>| {
        let (Piece { mut at, .. }, text) = piece?;
        let mut p = Parsed { end: at, lines: vec![], needs: vec![] };
        for l in lines(&text) {
            let record = |k: Kind, i: usize| (first[k as usize] + i) as u32;
            let rest = references(l, &at, |k, i| {
                p.needs.push(match k {
                    Typedef => record(Inference, s.typedefs[i]),
                    _ => record(k, i),
                });
                Ok(())
            })?;
            let inference = at[Inference as usize];
            let table = match l[0] {
                b'b' => Some(&s.operators),
                b'c' => Some(&s.constants),
                _ => None,
            };
            match table.map(|t| t.get(rest)) {
                Some(Some(Some(i))) if *i < inference => p.needs.push(record(Inference, *i)),
                None | Some(Some(None)) => {}
                _ => p.needs.push(NONE),
            }
            if l[0] == b't' {
                p.needs.push(record(Inference, inference - 1));
            }
            p.lines.push((l[0], p.needs.len() as u32));
            records(l[0], s.claims).iter().for_each(|&k| at[k as usize] += 1);
        }
        p.end = at;
        Ok(p)
    };
    in_order(threads, read(input, pieces.iter().rev()), parse, |p: Result<Parsed>| {
        let mut p = p?;
        while let Some((tag, end)) = p.lines.pop() {
            let made = records(tag, s.claims);
            made.iter().for_each(|&k| p.end[k as usize] -= 1);
            let number = |k: Kind| first[k as usize] + p.end[k as usize];
            if made.iter().any(|&k| k != Typedef && bits.get(number(k))) {
                made.iter().for_each(|&k| bits.set(number(k)));
                let start = p.lines.last().map_or(0, |l| l.1);
                for &i in &p.needs[start as usize..end as usize] {
                    if i == NONE {
                        return Err("something is not defined".into());
                    }
                    bits.set(i as usize);
                }
            }
        }
        Ok::<_, Error>(())
    })?;
    for k in KINDS {
        let start = first[k as usize] / 64;
        let words = bits.words[start..start + s.counts[k as usize] / 64 + 1].to_vec();
        marks.bits[k as usize] = RankedBits { words, ranks: vec![] };
        marks.bits[k as usize].count_ranks();
    }
    Ok(marks)
}
