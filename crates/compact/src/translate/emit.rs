//! Writes the lines and expressions of a file.
//!
//! The same walk makes drafts and the final version. It goes through the
//! proof as the replayer will, with the replayer's own tables of known
//! theorems and rules, so it can tell what `.` and `,` find. A draft writes
//! nothing. It counts references to theorems and terms, because the final
//! version must know when it writes a theorem whether it will be needed
//! again. Both take the same decisions: they depend on the order of the
//! proof and on the prices only, and those stay the same.

use super::cost::{Context, Prices, Walk};
use super::document::{start, Builder, Document};
use super::numerals::Numerals;
use super::scope::Scope;
use super::table::{Habits, Key, Place};
use super::ways::{Piece, Source, Ways};
use super::RECENT;
use crate::format::{Op, Symbol};
use crate::goal::{Goal, Known, Mode};
use crate::net::Use;
use inspect::util::{Bits, FastMap, FastSet, NONE};
use inspect::{Result, Rule, Term, Thm, Tm, Ty, Type};

/// What a draft finds out for the version after it.
pub struct Draft {
    /// how often each theorem is referenced by its number
    references: Vec<u32>,
    /// theorems that need a number so that `.` finds them
    recalled: Bits,
    /// for each theorem the user whose proof contains its proof; the first
    /// user for a theorem that was not written
    pub writers: Vec<Thm>,
    /// how often each term is written or referenced
    pub terms: FastMap<Tm, u32>,
    /// types, constants and variables in the order of their first use
    types: Vec<Ty>,
    atoms: Vec<Tm>,
    /// how many types and atoms the lines up to each one need
    needs: Vec<(usize, usize)>,
    /// the first line with a numeral
    numeral_line: Option<usize>,
}

/// References to a theorem or term count back from the next number if it is
/// near and has few uses. Else the number itself is better: it is the same
/// for all uses, so macros can contain it.
const FEW_USES: u32 = 8;
const NEAR: u32 = 1024;

pub struct Writer<'a> {
    s: &'a mut Source,
    prices: &'a Prices,
    numerals: Option<&'a Numerals>,
    /// the draft before the final version; None if this is a draft
    last: Option<&'a Draft>,
    draft: Draft,
    /// records the uses of rules; the table stays empty then
    habits: Option<Habits>,

    /// the state of the replayer
    known: Known,
    scope: Scope,
    entered: FastSet<Key>,
    /// theorems that were evaluated
    written: Bits,
    /// the numbers of theorems (NONE without one), terms and types
    numbers: Vec<u32>,
    next: u32,
    terms: FastMap<Tm, u32>,
    types: FastMap<Ty, u32>,

    line: usize,
    /// all three constants for numerals are defined
    has_digits: bool,
    /// where the next expression stands
    place: Place,
    ways: Ways,
    document: Builder,
}

impl<'a> Writer<'a> {
    fn new(s: &'a mut Source, prices: &'a Prices, numerals: Option<&'a Numerals>) -> Writer<'a> {
        let n = s.p.len() as usize;
        s.table.clear();
        Writer {
            s,
            prices,
            numerals,
            last: None,
            draft: Draft {
                references: vec![0; n],
                recalled: Bits::new(n),
                writers: vec![],
                terms: FastMap::default(),
                types: vec![],
                atoms: vec![],
                needs: vec![],
                numeral_line: None,
            },
            habits: None,
            known: Known::new(RECENT as usize),
            scope: Scope::default(),
            entered: FastSet::default(),
            written: Bits::new(n),
            numbers: vec![NONE; n],
            next: 0,
            terms: FastMap::default(),
            types: FastMap::default(),
            line: 0,
            has_digits: false,
            place: Place::START,
            ways: Ways::default(),
            document: start(),
        }
    }

    /// Goes through the proof without writing. With `habits`, it records
    /// where rules are used.
    pub fn draft(
        s: &'a mut Source,
        prices: &'a Prices,
        numerals: Option<&'a Numerals>,
        named: &[(Thm, String)],
        habits: Option<Habits>,
    ) -> Result<(Draft, Option<Habits>)> {
        let mut w = Writer::new(s, prices, numerals);
        w.habits = habits;
        w.draft.writers.clone_from(&w.s.graph.user);
        // these have lines that name them
        for i in 0..w.s.p.len() {
            w.draft.references[i as usize] = w.s.graph.root.get(i) as u32;
        }
        w.lines(named)?;
        Ok((w.draft, w.habits))
    }

    /// Writes the file after the last draft, for the same prices.
    pub fn finish(
        s: &'a mut Source,
        prices: &'a Prices,
        numerals: Option<&'a Numerals>,
        named: &[(Thm, String)],
        last: &'a Draft,
    ) -> Result<Document> {
        let mut w = Writer::new(s, prices, numerals);
        w.last = Some(last);
        w.types = last.types.iter().copied().zip(0..).collect();
        w.lines(named)?;
        Ok(w.document.finish()?)
    }

    fn is_draft(&self) -> bool {
        self.last.is_none()
    }

    fn put(&mut self, op: Op, number: u32, operands: u32) {
        if !self.is_draft() {
            self.document.symbol(Symbol::new(op, number), operands);
        }
    }

    // ---- lines ----

    /// All lines: axioms, definitions and the theorem for modus ponens in
    /// the order of the proof, then the theorems with names.
    fn lines(&mut self, named: &[(Thm, String)]) -> Result<()> {
        let mp = self.s.graph.mp.map(|mp| mp.thm);
        let last_digit = self.numerals.map(|n| n.digits.iter().filter_map(|&c| self.definition(c)).max());
        let mut typedefs = FastMap::default();
        for i in 0..self.s.p.len() {
            let rule = self.s.p.rule(i);
            if !rule.is_definition() && rule != Rule::TypeDefRep && mp != Some(i) {
                continue;
            }
            self.has_digits = last_digit.is_some_and(|d| d.is_none_or(|d| d < i));
            self.begin_line()?;
            match rule {
                Rule::Axiom | Rule::Define => {
                    let n = self.term_with_number(self.s.p.arg(i, 0));
                    self.document.word(rule as u8);
                    self.document.number(n);
                    if rule == Rule::Define {
                        self.document.text(b" ");
                        self.document.name(self.s.p.name_str(self.s.p.arg(i, 1)))?;
                    }
                }
                Rule::TypeDef => {
                    let y = self.ty(self.s.p.arg(i, 0));
                    let t = self.term_with_number(self.s.p.arg(i, 1));
                    let th = self.theorem_with_number(self.s.graph.premises(&self.s.p, i)[0]);
                    typedefs.insert(i, typedefs.len() as u32);
                    self.document.word(b'A');
                    for n in [y, t, th] {
                        self.document.number(n);
                        self.document.text(b" ");
                    }
                    self.document.name(self.s.p.typedef_names(i))?;
                }
                Rule::TypeDefRep => {
                    self.document.word(b'D');
                    self.document.number(typedefs[&self.s.p.arg(i, 0)]);
                }
                _ => {
                    let n = self.theorem_with_number(i);
                    self.document.word(b'M');
                    self.document.text(b"#");
                    self.document.number(n);
                }
            }
            self.document.text(b"\n");
            if mp != Some(i) {
                self.written.set(i);
                self.number(i);
            }
            self.end_line();
        }
        self.has_digits = last_digit.is_some();
        for (i, name) in named {
            self.begin_line()?;
            let n = self.theorem_with_number(self.s.graph.first_same[*i as usize]);
            self.document.word(b'/');
            self.document.number(n);
            self.document.text(b" ");
            self.document.name(name)?;
            self.document.text(b"\n");
            self.end_line();
        }
        Ok(())
    }

    /// The definition of a constant.
    fn definition(&self, c: Tm) -> Option<Thm> {
        match self.s.p.term(c) {
            Term::Const { name, .. } => self.s.p.definition_of(name),
            _ => None,
        }
    }

    /// Declares the types and atoms that the line needs.
    fn begin_line(&mut self) -> Result<()> {
        let Some(d) = self.last else { return Ok(()) };
        let from = if self.line == 0 { (0, 0) } else { d.needs[self.line - 1] };
        let to = d.needs[self.line];
        for &y in &d.types[from.0..to.0] {
            let (kind, name) = match self.s.p.ty(y) {
                Type::Var(n) => (b'a', n),
                Type::App(n, args) => {
                    self.document.word(b'b');
                    self.document.number(args.len() as u32);
                    for a in args {
                        self.document.text(b" ");
                        self.document.number(self.types[a]);
                    }
                    (b' ', n)
                }
            };
            self.document.word(kind);
            self.document.name(self.s.p.name_str(name))?;
            self.document.text(b"\n");
        }
        for &t in &d.atoms[from.1..to.1] {
            let (kind, name, ty) = match self.s.p.term(t) {
                Term::Const { name, ty } => (b'c', name, ty),
                Term::Var { name, ty } => (b'd', name, ty),
                _ => unreachable!("not an atom"),
            };
            self.document.word(kind);
            self.document.number(self.types[&ty]);
            self.document.text(b" ");
            self.document.name(self.s.p.name_str(name))?;
            self.document.text(b"\n");
            self.number_term(t);
        }
        if let Some(n) = self.numerals.filter(|_| d.numeral_line == Some(self.line)) {
            self.document.word(b'N');
            for c in n.digits {
                self.document.text(b"%");
                self.document.number(self.terms[&c]);
            }
            self.document.text(b"\n");
        }
        Ok(())
    }

    fn end_line(&mut self) {
        if self.is_draft() {
            self.draft.needs.push((self.draft.types.len(), self.draft.atoms.len()));
        }
        self.line += 1;
    }

    /// Writes a theorem on a line of its own unless it has a number.
    fn theorem_with_number(&mut self, i: Thm) -> u32 {
        if !self.written.get(i) {
            if !self.is_draft() {
                self.document.expression(b'=');
            }
            self.place = Place::START;
            self.body(i, Mode::Any);
            self.written.set(i);
            self.number(i);
        }
        self.numbers[i as usize]
    }

    /// Writes a term on a line of its own unless it has a number.
    fn term_with_number(&mut self, t: Tm) -> u32 {
        if self.is_draft() {
            self.term(t);
            return NONE;
        }
        if !self.terms.contains_key(&t) {
            self.document.expression(b':');
            self.write_term(t);
            self.number_term(t);
        }
        self.terms[&t]
    }

    fn number(&mut self, i: Thm) {
        self.numbers[i as usize] = self.next;
        self.next += 1;
        self.known.number(&mut self.s.p, i);
    }

    fn number_term(&mut self, t: Tm) {
        self.terms.insert(t, self.terms.len() as u32);
    }

    // ---- proofs ----

    /// Theorem `x` as a part of an expression, evaluated with a goal.
    fn child(&mut self, x: Thm, goal: Goal) {
        let fits = self.s.fits(x, goal);
        if fits {
            if let Some(op) = self.s.leaf(x, goal.mode()) {
                return self.put(op, 0, 0);
            }
            if self.is_known(x, goal) {
                return self.put(Op::Recall, 0, 0);
            }
            if goal != Goal::Any && self.is_draft() && self.written.get(x) {
                // with a number, `.` will find it, or else its number will do
                self.draft.recalled.set(x);
                return;
            }
        }
        if self.written.get(x) {
            return self.reference(x);
        }
        if fits {
            self.emit(x, goal.exact().mode());
        } else {
            self.put(Op::Forget, 0, 1);
            self.emit(x, Mode::Any);
        }
    }

    /// Does `.` find a theorem as good as `x`? Bound names do not matter if
    /// the goal does not tell them.
    fn is_known(&mut self, x: Thm, goal: Goal) -> bool {
        // A draft does not know yet which theorems will have numbers. If a
        // numbered one could take the place of a new theorem, the final
        // version would not write the same theorems as the draft.
        let p = &mut self.s.p;
        let found = if self.written.get(x) { self.known.find(p, goal) } else { self.known.find_recent(p, goal) };
        found.is_some_and(|y| p.hyps_id(x) == p.hyps_id(y) && (p.concl(x) == p.concl(y) || matches!(goal, Goal::Form(_))))
    }

    /// A theorem that has a number.
    fn reference(&mut self, x: Thm) {
        let Some(last) = self.last else {
            self.draft.references[x as usize] += 1;
            return;
        };
        let n = self.numbers[x as usize];
        assert!(n != NONE, "theorem {x} has no number, but the draft did not refer to it");
        let back = self.next - n;
        if last.references[x as usize] < FEW_USES && back < NEAR {
            self.put(Op::ThmBack, back, 0);
        } else {
            self.put(Op::Thm, n, 0);
        }
    }

    /// Writes theorem `i`, and gives it a number if it is needed again.
    fn emit(&mut self, i: Thm, mode: Mode) {
        let save = self.last.is_some_and(|d| d.references[i as usize] > 0 || d.recalled.get(i));
        if save {
            self.put(Op::Save, 0, 1);
        }
        self.body(i, mode);
        self.written.set(i);
        if save {
            self.number(i);
        }
    }

    /// Writes theorem `i` in the cheapest way.
    fn body(&mut self, i: Thm, mode: Mode) {
        let place = self.place;
        self.s.ways(i, mode, &mut self.ways);
        let inside = self.scope.has_all(&self.s.p, self.s.p.hyps_id(i));
        let here = Context { inside, walk: Some(Walk { written: &self.written, scope: &self.scope }) };
        let way = self.prices.cheapest(self.s, &self.ways, here).1.to_vec();
        let Some((&Piece::Symbol(head), rest)) = way.split_first() else { unreachable!("theorem {i} cannot be written") };

        let mut lemma = None;
        let (mut found, mut enter) = (false, false);
        if let Some(&Piece::Lemma(u, side)) = rest.first() {
            if self.written.get(u.lemma) {
                lemma = Some(u.lemma);
                let goal = self.s.goal(i, mode);
                if let Some(h) = &mut self.habits {
                    h.record(place, (u, side), goal);
                } else if self.prices.by_goal.contains(&(u, side)) {
                    found = self.s.table.find(&mut self.s.p, goal) == Some(u);
                    enter = !found && self.entered.insert((u, side));
                    if enter {
                        self.s.table.enter(&mut self.s.p, u, goal);
                    }
                }
            }
        }

        let operands = rest.iter().filter(|x| !matches!(x, Piece::Open(_) | Piece::Close)).count() as u32;
        if found {
            self.put(Op::Find, 0, operands - 1);
        } else {
            if enter {
                self.put(Op::Enter, 0, 1);
            }
            self.put(head.op, head.number, operands);
        }
        if self.is_draft() {
            self.record_writers(i, rest);
        }
        let mut operand = 0;
        for piece in rest {
            match *piece {
                Piece::Symbol(x) => self.put(x.op, x.number, 0),
                Piece::Proof(x, goal) | Piece::Inside(x, goal) | Piece::Outside(x, goal) => {
                    self.place = Place::new(head, lemma, operand);
                    operand += 1;
                    self.child(x, goal);
                }
                Piece::Lemma(..) if found => {}
                Piece::Lemma(u, _) if lemma.is_some() => self.reference(u.lemma),
                Piece::Lemma(u, _) => {
                    self.place = Place::START;
                    self.emit(u.lemma, Mode::Any);
                }
                Piece::Stays(t) => {
                    operand += 1;
                    self.put(Op::Assume, 0, t.is_some() as u32);
                    if let Some(t) = t {
                        self.assumption(t);
                    }
                }
                Piece::Term(t) => self.term(t),
                Piece::Assumption(t) => self.assumption(t),
                Piece::Type(y) => {
                    let n = self.ty(y);
                    self.put(Op::Type, n, 0);
                }
                Piece::Open(t) => self.scope.open(&mut self.s.p, t),
                Piece::Close => self.scope.close(&mut self.s.p),
            }
        }
        if head.op.is_noted() {
            self.known.note(&mut self.s.p, i);
        }
    }

    /// The proof of theorem `i` consists of these pieces, and writes the
    /// theorems that are new. Their writer is the one that has them as
    /// premises: `i` or a step on the way to it.
    fn record_writers(&mut self, i: Thm, pieces: &[Piece]) {
        for piece in pieces {
            let (Piece::Proof(x, _) | Piece::Inside(x, _) | Piece::Outside(x, _) | Piece::Lemma(Use { lemma: x, .. }, _)) = *piece else {
                continue;
            };
            if !self.written.get(x) {
                let has_premise = |&y: &Thm| self.s.graph.premises(&self.s.p, y).contains(&x);
                self.draft.writers[x as usize] = self.ways.inner.iter().copied().find(has_premise).unwrap_or(i);
            }
        }
    }

    // ---- terms and types ----

    /// A term that may be an assumption in scope.
    fn assumption(&mut self, t: Tm) {
        match self.scope.position(t) {
            Some(n) => self.put(Op::Assumption, n as u32, 0),
            None => self.term(t),
        }
    }

    fn term(&mut self, t: Tm) {
        if let Some(n) = self.numerals.filter(|n| self.has_digits && n.length(t) > 0) {
            return self.numeral(n, t);
        }
        let Some(last) = self.last else {
            let uses = self.draft.terms.entry(t).or_default();
            *uses += 1;
            if *uses == 1 {
                self.write_term(t);
            }
            return;
        };
        let Some(&uses) = last.terms.get(&t) else { panic!("term {t} did not occur in the draft") };
        if let Some(&n) = self.terms.get(&t) {
            let back = self.terms.len() as u32 - n;
            let is_atom = matches!(self.s.p.term(t), Term::Var { .. } | Term::Const { .. });
            if !is_atom && uses < FEW_USES && back < NEAR {
                self.put(Op::TermBack, back, 0);
            } else {
                self.put(Op::Term, n, 0);
            }
            return;
        }
        if uses > 1 {
            self.put(Op::Save, 0, 1);
        }
        self.write_term(t);
        if uses > 1 {
            self.number_term(t);
        }
    }

    /// Writes a term that has no number yet.
    fn write_term(&mut self, t: Tm) {
        let (op, a, b) = match self.s.p.term(t) {
            Term::App { fun, arg } => (Op::App, fun, arg),
            Term::Abs { var, body } => (Op::Lam, var, body),
            Term::Var { ty, .. } | Term::Const { ty, .. } => {
                // in the final version, atoms have lines
                self.ty(ty);
                self.draft.atoms.push(t);
                return;
            }
            Term::Lam { .. } | Term::Bound { .. } => unreachable!("a nameless term cannot be written"),
        };
        self.put(op, 0, 2);
        self.term(a);
        self.term(b);
    }

    fn numeral(&mut self, numerals: &Numerals, mut t: Tm) {
        if self.is_draft() && self.draft.numeral_line.is_none() {
            self.draft.numeral_line = Some(self.line);
            for c in numerals.digits {
                self.term(c);
            }
        }
        loop {
            let (n, rest) = numerals.low_digits(&self.s.p, t);
            if rest == numerals.digits[2] {
                return self.put(Op::Numeral, n, 0);
            }
            self.put(Op::Digits, n, 1);
            t = rest;
        }
    }

    /// The number of a type. A draft gives it one if it is new.
    fn ty(&mut self, y: Ty) -> u32 {
        if let Some(&n) = self.types.get(&y) {
            return n;
        }
        assert!(self.is_draft(), "type {y} did not occur in the draft");
        if let Type::App(_, args) = self.s.p.ty(y) {
            let args = args.to_vec();
            for a in args {
                self.ty(a);
            }
        }
        let n = self.types.len() as u32;
        self.types.insert(y, n);
        self.draft.types.push(y);
        n
    }
}
