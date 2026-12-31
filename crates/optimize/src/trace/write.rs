//! Writes the part of a proof that an outline needs.

use super::claims::Claims;
use super::pieces::Map;
use super::{reference_length, Line, HEADER, HEADER_CLAIMS};
use crate::outline::{schedule, Outline, Renamed};
use inspect::util::{Bits, FastMap, NONE};
use inspect::{Proof, Result, Rule, Term, Thm, Tm, Ty, Type};
use std::io::Write;

/// Counts of a written trace.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Size {
    pub inferences: u64,
    pub bytes: u64,
    /// Nodes of the terms, as trees, that a kernel without shared terms
    /// walks in INST, INST_TYPE and BETA.
    pub walk: u64,
    /// Nodes that a kernel visits to compare terms that differ only in bound
    /// names, see [`compared`](super::claims::compared). Known only for a
    /// [`State`](crate::pipeline::State).
    pub compared: u64,
}

/// The size of the statement of `i` as a tree.
pub fn statement_size(p: &Proof, i: Thm) -> u64 {
    p.hyps(p.hyps_id(i)).iter().chain([&p.concl(i)]).map(|&t| p.tree_size(t) as u64).sum()
}

/// The part of inference `i` in [`Size::walk`].
pub fn walk(p: &Proof, i: Thm) -> u64 {
    match p.rule(i) {
        Rule::Inst | Rule::InstType => statement_size(p, p.arg(i, 0)),
        Rule::Beta => p.tree_size(p.concl(i)) as u64,
        _ => 0,
    }
}

/// Writes a trace, with claims if there are any. Types and terms come just
/// before their first use.
pub fn write(p: &Proof, o: &Outline, claims: Option<&Claims>, out: &mut dyn Write) -> Result<Size> {
    let mut e = Emitter::new(p, o, None, claims, Some(out));
    schedule(p, o)?.into_iter().for_each(|i| e.thm(i));
    e.finish()
}

/// Bytes spent on references to a term or type.
#[derive(Clone, Copy, Default)]
pub struct RefCost {
    pub count: u32,
    pub bytes: u32,
    /// those with more than one character
    pub far: u32,
}

/// The numbers of the records that are written, for another part of the
/// same trace.
#[derive(Clone, Default)]
pub struct Numbers {
    /// for each record of the proof, NONE if it is not written
    pub(super) types: Vec<u32>,
    pub(super) terms: Vec<u32>,
    /// the first number of terms that were written again, else NONE; empty if
    /// there are none
    pub(super) first: Vec<u32>,
    pub(super) thms: Vec<u32>,
    pub(super) typedefs: FastMap<Thm, u32>,
    pub(super) type_count: u32,
    pub(super) term_count: u32,
    pub(super) thm_count: u32,
}

/// The inferences that an [`Emitter`] writes, and their terms. Both have
/// numbers of their own; names and types are those of the proof.
pub trait Source: Copy {
    fn proof(&self) -> &Proof;
    fn line_count(&self) -> usize;
    fn term_count(&self) -> usize;
    fn term(&self, t: Tm) -> Term;
    fn type_of(&self, t: Tm) -> Ty;
    fn rule(&self, i: Thm) -> Rule;
    fn args(&self, i: Thm) -> &[u32];
    fn premises(&self, i: Thm) -> &[Thm];
    /// The number here of `i` in the proof, a definition.
    fn definition(&self, i: Thm) -> Option<Thm>;
    /// The number of `i` in the proof.
    fn original(&self, i: Thm) -> Thm;
    fn original_term(&self, t: Tm) -> Tm;
    /// The theorems that get names.
    fn named(&self) -> &[(Thm, String)];
    /// See [`Size::walk`].
    fn walk(&self, i: Thm) -> u64;
}

/// A whole proof.
#[derive(Clone, Copy)]
pub struct Whole<'a> {
    pub p: &'a Proof,
    pub o: &'a Outline,
}

impl Source for Whole<'_> {
    #[inline]
    fn proof(&self) -> &Proof {
        self.p
    }
    fn line_count(&self) -> usize {
        self.p.len() as usize
    }
    fn term_count(&self) -> usize {
        self.p.term_count()
    }
    #[inline]
    fn term(&self, t: Tm) -> Term {
        self.p.term(t)
    }
    #[inline]
    fn type_of(&self, t: Tm) -> Ty {
        self.p.type_of(t)
    }
    #[inline]
    fn rule(&self, i: Thm) -> Rule {
        self.p.rule(i)
    }
    #[inline]
    fn args(&self, i: Thm) -> &[u32] {
        self.p.args(i)
    }
    #[inline]
    fn premises(&self, i: Thm) -> &[Thm] {
        self.o.premises(self.p, i)
    }
    fn definition(&self, i: Thm) -> Option<Thm> {
        Some(i)
    }
    fn original(&self, i: Thm) -> Thm {
        i
    }
    fn original_term(&self, t: Tm) -> Tm {
        t
    }
    fn named(&self) -> &[(Thm, String)] {
        &self.o.named
    }
    #[inline]
    fn walk(&self, i: Thm) -> u64 {
        walk(self.p, i)
    }
}

/// Formats records one after another and numbers them.
pub struct Emitter<'a, S: Source = Whole<'a>> {
    s: S,
    /// other names for constants and types; no variable has the old ones
    /// except in definitions
    renamed: Option<&'a Renamed>,
    /// if wanted, the theorems are stated, too
    claims: Option<&'a Claims>,
    out: Option<&'a mut dyn Write>,
    error: Option<std::io::Error>,
    size: Size,
    line: Line,
    buffer: Vec<u8>,
    names: FastMap<Thm, Vec<String>>,
    /// the theorems in `names`
    named: Bits,
    at: Numbers,
    /// types and terms that need no definition that is not yet written
    ready: (Bits, Bits),
    /// if wanted, what references cost
    pub costs: Option<(Vec<RefCost>, Vec<RefCost>)>,
    /// if wanted, the numbers of all records in the proof
    pub map: Option<Map>,
}

impl<'a> Emitter<'a> {
    /// Starts a trace of a proof.
    pub fn new(
        p: &'a Proof,
        o: &'a Outline,
        renamed: Option<&'a Renamed>,
        claims: Option<&'a Claims>,
        out: Option<&'a mut dyn Write>,
    ) -> Self {
        Self::start(Whole { p, o }, renamed, claims, out)
    }

    /// Continues a trace. The names of theorems that are written already come
    /// first.
    pub fn after(
        p: &'a Proof,
        o: &'a Outline,
        at: Numbers,
        renamed: Option<&'a Renamed>,
        claims: Option<&'a Claims>,
        out: Option<&'a mut dyn Write>,
    ) -> Self {
        let mut e = Self::with(Whole { p, o }, at, renamed, claims, out);
        for (i, _) in o.named.iter().filter(|x| e.at.thms[x.0 as usize] != NONE).collect::<Vec<_>>() {
            e.names_of(*i);
        }
        e
    }
}

impl<'a, S: Source> Emitter<'a, S> {
    /// Starts a trace. The claims must be those of a whole proof.
    pub fn start(s: S, renamed: Option<&'a Renamed>, claims: Option<&'a Claims>, out: Option<&'a mut dyn Write>) -> Self {
        let numbers = Numbers {
            types: vec![NONE; s.proof().type_count()],
            terms: vec![NONE; s.term_count()],
            thms: vec![NONE; s.line_count()],
            ..Default::default()
        };
        let mut e = Self::with(s, numbers, renamed, claims, out);
        e.line.text(if claims.is_some() { HEADER_CLAIMS } else { HEADER });
        e.end();
        e
    }

    fn with(s: S, at: Numbers, renamed: Option<&'a Renamed>, claims: Option<&'a Claims>, out: Option<&'a mut dyn Write>) -> Self {
        let mut names = FastMap::<Thm, Vec<String>>::default();
        let mut named = Bits::new(s.line_count());
        for (i, name) in s.named() {
            names.entry(*i).or_default().push(name.clone());
            named.set(*i);
        }
        let line = Line { only_length: out.is_none(), ..Line::default() };
        Emitter {
            s,
            out,
            error: None,
            size: Size::default(),
            line,
            buffer: vec![],
            names,
            named,
            at,
            ready: (Bits::new(s.proof().type_count()), Bits::new(s.term_count())),
            renamed,
            claims,
            costs: None,
            map: None,
        }
    }

    pub fn source(&self) -> S {
        self.s
    }

    /// What is written so far.
    pub fn bytes(&self) -> u64 {
        self.size.bytes
    }

    pub fn finish(self) -> Result<Size> {
        self.finish_part().map(|x| x.0)
    }

    /// Also returns the numbers for another part.
    pub fn finish_part(mut self) -> Result<(Size, Numbers)> {
        self.flush();
        if let Some(e) = self.error {
            return Err(format!("cannot write: {e}").into());
        }
        Ok((self.size, self.at))
    }

    /// Is the term written?
    pub fn has_term(&self, t: Tm) -> bool {
        self.at.terms[t as usize] != NONE
    }

    // ---- lines and fields ----

    fn ty_ref(&mut self, y: Ty) {
        let before = self.line.length;
        self.line.reference(self.at.types[y as usize] as u64, self.at.type_count as u64);
        let bytes = (self.line.length - before) as u32;
        if let Some((types, _)) = &mut self.costs {
            types[y as usize].count += 1;
            types[y as usize].bytes += bytes;
        }
    }
    /// The first number of a term that was written again.
    #[inline]
    fn first(&self, t: Tm) -> Option<u32> {
        self.at.first.get(t as usize).copied().filter(|&n| n != NONE)
    }
    fn term_ref(&mut self, t: Tm) {
        let before = self.line.length;
        let (last, count) = (self.at.terms[t as usize] as u64, self.at.term_count as u64);
        match self.first(t) {
            Some(first) if reference_length(first as u64, count) < reference_length(last, count) => {
                self.line.reference(first as u64, count)
            }
            _ => self.line.reference(last, count),
        }
        let bytes = (self.line.length - before) as u32;
        if let Some((_, terms)) = &mut self.costs {
            terms[t as usize].count += 1;
            terms[t as usize].bytes += bytes;
            terms[t as usize].far += (bytes > 1) as u32;
        }
    }
    fn thm_ref(&mut self, i: Thm) {
        self.line.reference(self.at.thms[i as usize] as u64, self.at.thm_count as u64);
    }
    fn end(&mut self) {
        self.line.text(b"\n");
        self.size.bytes += self.line.length as u64;
        if self.out.is_some() {
            self.buffer.extend_from_slice(&self.line.bytes);
            if self.buffer.len() > 1 << 20 {
                self.flush();
            }
        }
    }
    fn flush(&mut self) {
        if let Some(out) = &mut self.out {
            if self.error.is_none() {
                self.error = out.write_all(&self.buffer).err();
            }
        }
        self.buffer.clear();
    }

    // ---- records ----

    /// Are the definitions that the type needs written? They stay written,
    /// so the answer yes is kept, and a shared part is visited only once.
    pub fn ty_ready(&mut self, y: Ty) -> bool {
        if self.at.types[y as usize] != NONE || self.ready.0.get(y) {
            return true;
        }
        let s = self.s;
        let ready = match s.proof().ty(y) {
            Type::Var(_) => true,
            Type::App(n, args) => self.defined(s.proof().type_definition_of(n)) && args.iter().all(|&a| self.ty_ready(a)),
        };
        if ready {
            self.ready.0.set(y);
        }
        ready
    }
    /// Are the definitions that the term needs written?
    pub fn term_ready(&mut self, t: Tm) -> bool {
        if self.at.terms[t as usize] != NONE || self.ready.1.get(t) {
            return true;
        }
        let s = self.s;
        let ready = self.ty_ready(s.type_of(t))
            && match s.term(t) {
                Term::Const { name, .. } => self.defined(s.proof().definition_of(name)),
                Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => self.term_ready(a) && self.term_ready(b),
                _ => true,
            };
        if ready {
            self.ready.1.set(t);
        }
        ready
    }
    fn defined(&self, d: Option<Thm>) -> bool {
        d.is_none_or(|i| self.s.definition(i).is_some_and(|i| self.at.thms[i as usize] != NONE))
    }

    pub fn ty(&mut self, y: Ty) {
        if self.at.types[y as usize] != NONE {
            return;
        }
        let s = self.s;
        let p = s.proof();
        match p.ty(y) {
            Type::Var(n) => {
                self.line.start(b'a');
                self.line.text(p.name_str(n).as_bytes());
            }
            Type::App(n, args) => {
                args.iter().for_each(|&a| self.ty(a));
                self.line.start(b'b');
                self.line.number(args.len() as u64, false);
                args.iter().for_each(|&a| self.ty_ref(a));
                self.line.field(self.renamed.map_or(p.name_str(n), |r| r.ty(p.name_str(n))).as_bytes());
            }
        }
        self.end();
        self.map.iter_mut().for_each(|m| m.types.push(y));
        self.at.types[y as usize] = self.at.type_count;
        self.at.type_count += 1;
    }

    /// Writes a type once more, so that it is near what follows. All types
    /// in it are written.
    pub fn ty_again(&mut self, y: Ty) {
        self.at.types[y as usize] = NONE;
        self.ty(y);
    }

    /// Writes a term once more, so that it is near what follows.
    pub fn term_again(&mut self, t: Tm) {
        let old = std::mem::replace(&mut self.at.terms[t as usize], NONE);
        if self.at.first.is_empty() {
            self.at.first = vec![NONE; self.s.term_count()];
        }
        let first = &mut self.at.first[t as usize];
        if *first == NONE {
            *first = old;
        }
        self.term(t);
    }

    /// What a reference to a term costs now.
    pub fn term_cost(&self, t: Tm) -> u32 {
        let cost = |i: u32| reference_length(i as u64, self.at.term_count as u64);
        cost(self.at.terms[t as usize]).min(self.first(t).map_or(u32::MAX, cost))
    }

    pub fn term(&mut self, t: Tm) {
        if self.at.terms[t as usize] != NONE {
            return;
        }
        let s = self.s;
        match s.term(t) {
            Term::Var { name, ty } | Term::Const { name, ty } => {
                self.ty(ty);
                self.line.start(if matches!(s.term(t), Term::Var { .. }) { b'd' } else { b'c' });
                self.ty_ref(ty);
                self.line.field(constant_name(self.renamed, s.proof().name_str(name)).as_bytes());
            }
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                self.term(a);
                self.term(b);
                self.ty(s.type_of(t));
                self.line.start(if matches!(s.term(t), Term::App { .. }) { b'e' } else { b'f' });
                self.ty_ref(s.type_of(t));
                self.term_ref(a);
                self.term_ref(b);
            }
            Term::Bound { .. } | Term::Lam { .. } => unreachable!("the kernel only takes named terms"),
        }
        self.end();
        self.map.iter_mut().for_each(|m| m.terms.push(self.s.original_term(t)));
        self.at.terms[t as usize] = self.at.term_count;
        self.at.term_count += 1;
    }

    /// Those of the terms whose definitions are written.
    pub fn ready_terms(&mut self, terms: &[Tm]) {
        for &t in terms {
            if self.term_ready(t) {
                self.term(t);
            }
        }
    }

    /// An inference whose premises and definitions are written.
    pub fn thm(&mut self, i: Thm) {
        let s = self.s;
        let (rule, args, premises) = (s.rule(i), s.args(i), s.premises(i));
        rule.types(args).iter().for_each(|&y| self.ty(y));
        rule.terms(args).iter().for_each(|&t| self.term(t));
        self.line.start(rule as u8);
        if rule == Rule::Given && self.out.is_some() {
            self.error = Some(std::io::Error::other("a theorem has no proof"));
        }
        match rule {
            Rule::Abs => {
                self.term_ref(args[0]);
                self.thm_ref(args[1]);
            }
            Rule::TypeDef => {
                self.ty_ref(args[0]);
                self.term_ref(args[1]);
                self.thm_ref(premises[0]);
                let names = s.proof().typedef_names(s.original(i));
                match self.renamed {
                    Some(r) => self.line.field(r.typedef(names).as_bytes()),
                    None => self.line.field(names.as_bytes()),
                }
                self.at.typedefs.insert(i, self.at.typedefs.len() as u32);
            }
            Rule::TypeDefRep => {
                let n = self.at.typedefs[&args[0]];
                self.line.reference(n as u64, self.at.typedefs.len() as u64);
            }
            _ => {
                premises.iter().for_each(|&j| self.thm_ref(j));
                rule.terms(args).iter().for_each(|&t| self.term_ref(t));
                rule.types(args).iter().for_each(|&y| self.ty_ref(y));
                if rule == Rule::Define {
                    self.line.field(constant_name(self.renamed, s.proof().name_str(args[1])).as_bytes());
                }
            }
        }
        self.end();
        self.size.walk += s.walk(i);
        if let Some(claims) = self.claims {
            self.claim(claims, i);
        }
        self.map.iter_mut().for_each(|m| m.thms.push(s.original(i)));
        self.at.thms[i as usize] = self.at.thm_count;
        self.at.thm_count += 1;
        self.size.inferences += 1;
        if self.named.get(i) {
            self.names_of(i);
        }
    }

    /// States the theorem that the line before proves. Its terms cannot come
    /// earlier, since a definition introduces a constant that is in them.
    fn claim(&mut self, claims: &Claims, i: Thm) {
        let p = self.s.proof();
        let hyps = claims.hyps_as(p, i, self.renamed);
        let terms: Vec<Tm> = hyps.iter().map(|h| h.named).chain([p.concl(i)]).collect();
        terms.iter().for_each(|&t| self.term(t));
        self.line.start(b't');
        terms.iter().for_each(|&t| self.term_ref(t));
        self.end();
    }

    fn names_of(&mut self, i: Thm) {
        for s in self.names.remove(&i).unwrap_or_default() {
            self.line.start(b'/');
            self.thm_ref(i);
            self.line.field(s.as_bytes());
            self.end();
        }
    }
}

/// What a constant is called, or the variable in its definition.
fn constant_name<'a>(renamed: Option<&'a Renamed>, name: &'a str) -> &'a str {
    renamed.map_or(name, |r| r.constant(name))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_parts_are_visited_once() {
        let mut p = Proof::new();
        let names = ["x", "f", "c"].map(|s| p.name(s));
        let mut ty = p.bool_ty;
        let x = p.var(names[0], ty);
        let mut t = p.abs(x, x);
        // as trees, the type and the term have 2 to the power 100 leaves
        for _ in 0..100 {
            ty = p.fun_ty(ty, ty);
            t = p.eq(t, t);
        }
        let f = p.var(names[1], ty);
        let c = p.var(names[2], p.type_of(t));
        let definition = p.eq(c, t);
        let definition = p.define(definition).unwrap();
        let both = p.concl(definition);
        let o = Outline::default();
        let mut e = Emitter::new(&p, &o, None, None, None);
        assert!(e.term_ready(f) && e.term_ready(t));
        assert!(!e.term_ready(both));
        e.thm(definition);
        assert!(e.term_ready(both));
    }
}
