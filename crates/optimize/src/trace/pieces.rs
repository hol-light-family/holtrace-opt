//! Checks a trace that was written from a proof in memory, in pieces on
//! several threads.
//!
//! [`read_back`](super::read::read_back) runs all lines of a file one after
//! another. Here each piece of the file is run on its own, with a kernel of
//! its own, and takes premises from other pieces as the proof in memory
//! states them. The proof says a lot that is convenient, but nothing here
//! depends on it being right: each statement that is taken somewhere is
//! compared with what the kernel derives for its line.
//!
//! # What a success means
//!
//! The file is a trace without claims, and [`read_back`](super::read::read_back)
//! accepts it, too. The returned definitions and names are those of the file,
//! in its order, and the proof in memory states exactly what the file proves.
//!
//! # Why
//!
//! P is the proof in memory. It is borrowed, so it does not change. The writer
//! of the file also gives a [`Map`]: for each type, term and theorem of the
//! file, by its number there, a number in P. Neither the map nor P is trusted.
//!
//! *Coverage.* The text after the first line is cut into pieces at ends of
//! lines, one directly after the other, so each line is in exactly one of
//! them. A first sweep counts the records of each piece. The numbers of its
//! records start where those of the pieces before it end, and when a piece is
//! done, it must have counted the same again. The numbers of all records
//! together must be the length of the map. A reference always has to be
//! smaller than the number of the record that has it, wherever that is.
//!
//! *Types and terms.* Claim: for each type and term record n of the file, the
//! object that the file describes is the one with the number map(n) in P. By
//! induction over n: the line gives an operator with its arguments, a variable
//! or constant with its type, or two parts, and names. All of these are
//! compared with the node map(n) in P. References are smaller than n, so they
//! mean the same by induction. The type field of a term must be the type
//! that follows from the parts. Constants, operators and all types are made
//! again in the kernel of the piece, which refuses what is not defined.
//!
//! *Definitions.* The first piece ends after the last line with an axiom, a
//! definition or the second theorem of a type definition. It runs as in the
//! old reader: from nothing, line by line, and a term is made when its line
//! comes. So something that is used before its definition is refused. The other
//! pieces start with the constants and types of the first one, only after it
//! was accepted as a whole. They refuse definitions.
//!
//! *Theorems.* Claim: each theorem record n of the file is derivable, and says
//! what P states for map(n), with its hypotheses as a set and its conclusion
//! with bound names. By induction over n: the premises have smaller
//! numbers, so they are derivable and say what P states for them. The kernel of
//! the piece runs the rule of this line on terms that are those of the
//! file, and on premises with these statements. The line is accepted only if
//! the result is what P states for map(n), see [`inspect::piece`]. The
//! induction goes over all pieces, so it needs that all of them were accepted.
//! In which order they ran makes no difference.
//!
//! *Names.* A name belongs to a theorem of the file, hence by the claim to a
//! statement in P. The caller compares these statements, and those of the
//! axioms and definitions, with what the input says.

use super::{two_theorems, Fields, EMPTY_NAME, HEADER};
use inspect::piece::Piece;
use inspect::util::{in_batches, in_parallel, trace_name, FastSet};
use inspect::{Error, Proof, Result, Rule, Term, Thm, Tm, Ty, Type};

/// For the records of a file their numbers in a proof.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Map {
    pub types: Vec<Ty>,
    pub terms: Vec<Tm>,
    pub thms: Vec<Thm>,
}

/// What a file says, as theorems of the proof in memory.
#[derive(PartialEq, Debug)]
pub struct Said {
    /// axioms and definitions
    pub definitions: Vec<Thm>,
    pub named: Vec<(Thm, String)>,
}

/// bytes of a piece
const PIECE: usize = 4 << 20;

/// Runs every inference of a trace without claims. See above.
pub fn check(data: &[u8], p: &Proof, map: &Map, threads: usize) -> Result<Said> {
    check_with(data, p, map, threads, PIECE)
}

fn check_with(data: &[u8], p: &Proof, map: &Map, threads: usize, size: usize) -> Result<Said> {
    let text = data.strip_prefix(HEADER).and_then(|d| d.strip_prefix(b"\n")).ok_or("the first line is wrong")?;
    if !text.is_empty() && text.last() != Some(&b'\n') {
        return Err("the last line does not end with a newline".into());
    }
    let in_proof = |numbers: &[u32], count: usize| {
        let parts = numbers.chunks(1 << 20).collect();
        in_parallel(threads, parts, |part: &[u32]| part.iter().all(|&n| (n as usize) < count)).into_iter().all(|x| x)
    };
    if !(in_proof(&map.types, p.type_count()) && in_proof(&map.terms, p.term_count()) && in_proof(&map.thms, p.len() as usize)) {
        return Err("the map has a number that is not in the proof".into());
    }

    // where the last line ends that must be in the first piece
    let mut start = 0;
    let mut parts = vec![];
    for part in cut(text, size) {
        parts.push((start, part));
        start += part.len();
    }
    let ends = in_parallel(threads, parts, |(start, part)| {
        let (mut at, mut last) = (start, None);
        for line in lines(part) {
            at += line.len();
            if matches!(line[0], b'X' | b'C' | b'A' | b'D') {
                last = Some(at);
            }
        }
        last
    });
    let first_end = ends.into_iter().flatten().last().unwrap_or(0);
    let (first, rest) = text.split_at(first_end);
    let texts: Vec<&[u8]> = std::iter::once(first).chain(cut(rest, size)).collect();
    if texts.iter().map(|t| t.len()).sum::<usize>() != text.len() {
        return Err("internal error: the pieces are not the file".into());
    }

    let counts = in_parallel(threads, texts.clone(), |t| {
        let mut c = Counts::default();
        lines(t).for_each(|l| c.add(l[0]));
        c
    });
    let mut at = Counts::default();
    let mut parts = vec![];
    for (text, count) in texts.into_iter().zip(counts) {
        let end = at.plus(count);
        parts.push(Part { text, start: at, end });
        at = end;
    }
    if [at.types, at.terms, at.thms] != [map.types.len(), map.terms.len(), map.thms.len()] {
        return Err("the file has another number of types, terms or theorems than the proof".into());
    }

    let mut checker = Checker { p, map, typedefs: vec![], at: Counts::default() };
    let mut piece = Piece::first(p);
    let mut said = checker.part(&mut piece, &parts[0])?;
    let first = piece;
    let mut found: Vec<Result<Said>> = vec![];
    let look = |_: &(), _: &mut (), part: &Part| {
        let mut checker = Checker { p, map, typedefs: vec![], at: Counts::default() };
        checker.part(&mut Piece::after(&first), part)
    };
    let next = |_: &mut (), _: &[Part], more: Vec<Result<Said>>, _: &[Part]| found.extend(more);
    let rest = &parts[1..];
    if !rest.is_empty() {
        in_batches(threads, rest.len(), rest, (), || (), look, next);
    }
    if found.len() != rest.len() {
        return Err("internal error: a piece was not checked".into());
    }
    for part in found {
        let part = part?;
        if !part.definitions.is_empty() {
            return Err("internal error: a definition after the last one".into());
        }
        said.named.extend(part.named);
    }
    let mut names = FastSet::default();
    match said.named.iter().find(|n| !names.insert(&n.1)) {
        Some(n) => Err(two_theorems(&n.1).into()),
        None => Ok(said),
    }
}

/// Cuts at the first end of a line after `size` bytes each.
fn cut(mut text: &[u8], size: usize) -> Vec<&[u8]> {
    let mut parts = vec![];
    while !text.is_empty() {
        let start = size.min(text.len());
        let end = text[start - 1..].iter().position(|&c| c == b'\n').map_or(text.len(), |k| start + k);
        let (part, rest) = text.split_at(end);
        parts.push(part);
        text = rest;
    }
    parts
}

/// The lines of a text that ends with a newline, each with its newline.
fn lines(text: &[u8]) -> impl Iterator<Item = &[u8]> {
    text.split_inclusive(|&c| c == b'\n')
}

struct Part<'a> {
    text: &'a [u8],
    /// the numbers of the next records at its start and at its end
    start: Counts,
    end: Counts,
}

/// Numbers of the next records.
#[derive(Clone, Copy, Default, PartialEq)]
struct Counts {
    types: usize,
    terms: usize,
    thms: usize,
}

impl Counts {
    fn plus(self, other: Counts) -> Counts {
        Counts { types: self.types + other.types, terms: self.terms + other.terms, thms: self.thms + other.thms }
    }
    /// Counts the record of a line.
    #[inline]
    fn add(&mut self, kind: u8) {
        match kind {
            b'a' | b'b' => self.types += 1,
            b'c'..=b'f' => self.terms += 1,
            b'/' | b',' | b';' => {}
            _ => self.thms += 1,
        }
    }
}

struct Checker<'a> {
    p: &'a Proof,
    map: &'a Map,
    /// the type definitions so far, in the first piece
    typedefs: Vec<Thm>,
    at: Counts,
}

impl Checker<'_> {
    fn part(&mut self, piece: &mut Piece, part: &Part) -> Result<Said> {
        self.at = part.start;
        let mut said = Said { definitions: vec![], named: vec![] };
        for (n, line) in lines(part.text).enumerate() {
            let line = &line[..line.len() - 1];
            self.line(piece, line, &mut said).map_err(|e| {
                let text = String::from_utf8_lossy(&line[..line.len().min(60)]);
                Error::from(format!("line {} of a piece ({text}): {e}", n + 1))
            })?;
            self.at.add(line[0]);
        }
        if self.at != part.end {
            return Err("internal error: a piece has other lines than before".into());
        }
        Ok(said)
    }

    #[inline]
    fn ty(&self, f: &mut Fields) -> Result<Ty> {
        f.reference(self.at.types).map(|n| self.map.types[n]).ok_or("bad type reference".into())
    }
    #[inline]
    fn term(&self, f: &mut Fields) -> Result<Tm> {
        f.reference(self.at.terms).map(|n| self.map.terms[n]).ok_or("bad term reference".into())
    }
    #[inline]
    fn thm(&self, f: &mut Fields) -> Result<Thm> {
        f.reference(self.at.thms).map(|n| self.map.thms[n]).ok_or("bad theorem reference".into())
    }

    fn line(&mut self, piece: &mut Piece, line: &[u8], said: &mut Said) -> Result<()> {
        let Some((&kind, rest)) = line.split_first() else { return Err("empty line".into()) };
        let f = &mut Fields { rest };
        let p = self.p;
        let different = || Err("the proof in memory has another record here".into());
        match kind {
            b'a' | b'b' => {
                let y = self.map.types[self.at.types];
                let args = match kind {
                    b'a' => vec![],
                    _ => (0..f.arity()?).map(|_| self.ty(f)).collect::<Result<Vec<_>>>()?,
                };
                let name = trace_name(f.rest)?;
                let same = match p.ty(y) {
                    Type::Var(n) => kind == b'a' && p.name_str(n) == name,
                    Type::App(n, theirs) => kind == b'b' && p.name_str(n) == name && theirs == args,
                };
                if !same {
                    return different();
                }
                return piece.ty(y).map(|_| ());
            }
            b'c'..=b'f' => {
                let t = self.map.terms[self.at.terms];
                let y = self.ty(f)?;
                let same = match (kind, p.term(t)) {
                    (b'c', Term::Const { name, ty }) | (b'd', Term::Var { name, ty }) => p.name_str(name) == trace_name(f.rest)? && ty == y,
                    (b'e', Term::App { fun: a, arg: b }) | (b'f', Term::Abs { var: a, body: b }) => {
                        let parts = (self.term(f)?, self.term(f)?);
                        nothing_more(f)?;
                        parts == (a, b)
                    }
                    _ => false,
                };
                if !same {
                    return different();
                }
                return piece.has_type(t, y);
            }
            b'/' => {
                let i = self.thm(f)?;
                let name = trace_name(f.rest)?;
                if name.is_empty() {
                    return Err(EMPTY_NAME.into());
                }
                said.named.push((i, name.into()));
                return Ok(());
            }
            b',' | b';' => return Ok(()),
            _ => {}
        }

        let i = self.map.thms[self.at.thms];
        let mut name = "";
        // the order of the arguments is that of the fields
        let (rule, args) = match kind {
            b'R' => (Rule::Refl, vec![self.term(f)?]),
            b'U' => (Rule::Assume, vec![self.term(f)?]),
            b'B' => (Rule::Beta, vec![self.term(f)?]),
            b'P' => (Rule::EqMp, vec![self.thm(f)?, self.thm(f)?]),
            b'V' => (Rule::Trans, vec![self.thm(f)?, self.thm(f)?]),
            b'E' => (Rule::Comb, vec![self.thm(f)?, self.thm(f)?]),
            b'Z' => (Rule::Deduct, vec![self.thm(f)?, self.thm(f)?]),
            b'F' => (Rule::Abs, vec![self.term(f)?, self.thm(f)?]),
            b'S' | b'T' => {
                let mut args = vec![self.thm(f)?];
                while !f.is_empty() {
                    args.push(if kind == b'S' { self.term(f)? } else { self.ty(f)? });
                }
                (if kind == b'S' { Rule::Inst } else { Rule::InstType }, args)
            }
            b'X' => (Rule::Axiom, vec![self.term(f)?]),
            b'C' => {
                let t = self.term(f)?;
                name = trace_name(std::mem::take(&mut f.rest))?;
                (Rule::Define, vec![t])
            }
            b'A' => {
                let args = vec![self.ty(f)?, self.term(f)?, self.thm(f)?];
                name = trace_name(std::mem::take(&mut f.rest))?;
                self.typedefs.push(i);
                (Rule::TypeDef, args)
            }
            b'D' => {
                let n = f.reference(self.typedefs.len()).ok_or("bad type definition reference")?;
                (Rule::TypeDefRep, vec![self.typedefs[n]])
            }
            _ => return Err("unknown kind of line".into()),
        };
        nothing_more(f)?;
        piece.run(i, rule, &args, name)?;
        if rule.is_definition() {
            said.definitions.push(i);
        }
        Ok(())
    }
}

fn nothing_more(f: &Fields) -> Result<()> {
    match f.is_empty() {
        true => Ok(()),
        false => Err("text at the end of a line".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outline::Outline;
    use crate::random::Random;
    use crate::testing::random_proof;
    use crate::theory::{theory, theory_with, Theory};
    use crate::trace::layout::write_with_map;
    use crate::trace::read::{read, read_back};

    struct Written {
        p: Proof,
        lines: Vec<Vec<u8>>,
        map: Map,
        said: Theory,
    }

    fn written(p: Proof, o: &Outline) -> Written {
        let mut text = vec![];
        let (_, map) = write_with_map(&p, o, 1, &mut text).unwrap();
        let said = theory(&p, &o.named);
        Written { p, lines: lines(&text).map(<[u8]>::to_vec).collect(), map, said }
    }

    /// A random proof with an axiom.
    fn random(seed: u64, n: usize) -> Written {
        let (mut p, mut o) = random_proof(seed, n);
        let t = p.concl(o.named[0].0);
        o.named.push((p.axiom(t).unwrap(), "axiom".into()));
        written(p, &o)
    }

    /// What the file says for the check in pieces, and for the old reader.
    fn both(w: &Written, lines: &[Vec<u8>], map: &Map, size: usize) -> (Option<Theory>, Option<Theory>) {
        let text = lines.concat();
        let new = check_with(&text, &w.p, map, 1 + size % 2, size).ok().map(|x| theory_with(&w.p, &x.definitions, &x.named));
        let old = read_back(&text, false).ok().map(|(p, o)| theory(&p, &o.named));
        (new, old)
    }

    /// Whatever is accepted must be a trace for the old reader, too, and say
    /// the same there. Returns if it was accepted.
    fn compare(w: &Written, lines: &[Vec<u8>], map: &Map, size: usize, what: &str) -> bool {
        let (new, old) = both(w, lines, map, size);
        assert!(new.is_none() || new == old, "{what}, pieces of {size} bytes, {}", String::from_utf8_lossy(&lines.concat()));
        new.is_some()
    }

    const SIZES: [usize; 4] = [1, 30, 200, 1 << 20];

    #[test]
    fn right_files_are_accepted() {
        let laws = read(include_bytes!("../passes/reprove/laws.50")).unwrap();
        let laws = written(laws.0, &laws.1);
        for (w, sizes) in (0..60).map(|seed| (random(seed, 20 * seed as usize), &SIZES[..])).chain([(laws, &[1 << 14, 1 << 18][..])]) {
            for &size in sizes {
                let (new, old) = both(&w, &w.lines, &w.map, size);
                assert!(new.as_ref() == Some(&w.said) && new == old);
            }
        }
    }

    #[test]
    fn type_constructor_arity_is_required() {
        let (proof, outline) = read(b"HOLTrace 1 noclaims\nb0bool\nd0x\nR0\n/0 A\n").unwrap();
        let w = written(proof, &outline);
        let mut lines = w.lines.clone();
        assert_eq!(lines[1], b"b0bool\n");
        lines[1][1] = b' ';
        assert!(compare(&w, &lines, &w.map, 30, "a blank encodes zero"));
        lines[1].remove(1);
        assert_eq!(both(&w, &lines, &w.map, 30), (None, None));
    }

    /// The part of the map for a line, and the number of its record there.
    fn record<'a>(map: &'a mut Map, lines: &[Vec<u8>], k: usize) -> Option<(&'a mut Vec<u32>, usize)> {
        let mut at = Counts::default();
        lines[1..k].iter().for_each(|l| at.add(l[0]));
        match lines[k][0] {
            b'a' | b'b' => Some((&mut map.types, at.types)),
            b'c'..=b'f' => Some((&mut map.terms, at.terms)),
            b'/' => None,
            _ => Some((&mut map.thms, at.thms)),
        }
    }

    /// Changes each line of some files in many ways. The map stays as it is, or
    /// follows the change so that the numbers of records fit.
    #[test]
    fn changed_files_are_refused_or_right() {
        let mut random_numbers = Random::new(5);
        let mut below = |n: usize| random_numbers.below(n as u32) as usize;
        let mut kinds = std::collections::BTreeSet::new();
        let (mut accepted, mut refused) = (0, 0);
        for seed in 0..12 {
            let w = random(seed, 40);
            for k in 0..w.lines.len() {
                if k > 0 {
                    kinds.insert(w.lines[k][0]);
                }
                for change in 0..10 {
                    let (mut lines, mut map) = (w.lines.clone(), w.map.clone());
                    let other = 1 + below(lines.len() - 1);
                    let follow = |map: &mut Map, f: &dyn Fn(&mut Vec<u32>, usize)| {
                        if k > 0 {
                            if let Some((numbers, n)) = record(map, &w.lines, k) {
                                f(numbers, n);
                            }
                        }
                    };
                    match change {
                        0 | 1 => {
                            lines.remove(k);
                            if change == 1 {
                                follow(&mut map, &|v, n| _ = v.remove(n));
                            }
                        }
                        2 | 3 => {
                            lines.insert(k, w.lines[k].clone());
                            if change == 3 {
                                follow(&mut map, &|v, n| v.insert(n, v[n]));
                            }
                        }
                        4 | 5 if k + 1 < lines.len() => {
                            lines.swap(k, k + 1);
                            if change == 5 && k > 0 {
                                let next = record(&mut map, &w.lines, k + 1).map(|x| x.1);
                                follow(&mut map, &|v, n| {
                                    if next == Some(n + 1) && n + 1 < v.len() {
                                        v.swap(n, n + 1);
                                    }
                                });
                            }
                        }
                        6 => lines[k] = w.lines[other].clone(),
                        7 => lines[k][0] = b"abcdef,;/RUBPVEZFSTXCADt"[below(24)],
                        _ => {
                            let at = below(lines[k].len());
                            let all = b"0123456789ABCDXYabcpqxy!@#$%^&*()- ]\n=";
                            lines[k][at] = all[below(all.len())];
                        }
                    }
                    if lines == w.lines {
                        continue;
                    }
                    let size = SIZES[below(SIZES.len())];
                    match compare(&w, &lines, &map, size, &format!("line {k}, change {change}")) {
                        true => accepted += 1,
                        false => refused += 1,
                    }
                }
            }
        }
        assert_eq!(kinds.into_iter().collect::<Vec<_>>(), b"/ABCDEFPRSTUVXZabcdef");
        // some changes do no harm, such as another name for a theorem
        assert!(accepted > 50 && refused > 5 * accepted, "{accepted} accepted, {refused} refused");
    }

    /// A wrong map can only cause a refusal, and so can a proof that states
    /// something else.
    #[test]
    fn a_wrong_map_is_refused_or_harmless() {
        let mut random_numbers = Random::new(6);
        let mut below = |n: usize| random_numbers.below(n as u32) as usize;
        let mut refused = 0;
        for seed in 0..20 {
            let w = random(seed, 60);
            for _ in 0..200 {
                let mut map = w.map.clone();
                let (numbers, count) = match below(3) {
                    0 => (&mut map.types, w.p.type_count()),
                    1 => (&mut map.terms, w.p.term_count()),
                    _ => (&mut map.thms, w.p.len() as usize),
                };
                let at = below(numbers.len());
                match below(3) {
                    0 => numbers[at] = below(count + 1) as u32,
                    1 => {
                        let other = below(numbers.len());
                        numbers.swap(at, other);
                    }
                    _ => _ = numbers.remove(at),
                }
                if map != w.map {
                    refused += !compare(&w, &w.lines, &map, SIZES[below(SIZES.len())], "map") as usize;
                }
            }
            let other = random(seed + 100, 60);
            compare(&other, &w.lines, &w.map, 30, "another proof");
        }
        assert!(refused > 3000, "{refused}");
    }
}
