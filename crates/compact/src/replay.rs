//! Replays a file: runs every line with the kernel.
//!
//! The format is described in [`format`](crate::format). This file has the
//! lines and the reading of symbols, `eval.rs` the expressions.
//!
//! Trust: the replayer holds a [`Proof`], and only the rules of the kernel
//! can add theorems to it. A mistake here, or a manipulated file, can make a
//! replay fail or prove something else than expected, but not something
//! false. So whoever relies on a file must look at the statements, axioms
//! and definitions that come out, as for any other format.

use crate::cursor::{self, Call};
use crate::format::{Op, Symbol};
use crate::goal::Known;
use crate::reader::{self, Command, Token};
use crate::reader::{Plain, Ref};
use crate::rules::{ModusPonens, Table};
use inspect::util::{trace_name, FastSet};
use inspect::{Error, Proof, Result, Thm, Tm, Ty};

/// The first line, up to the number of recent theorems.
pub const HEADER: &[u8] = crate::reader::HEADER_TEXT.as_bytes();

/// What a file proves, with all inferences.
pub struct Replayed {
    pub proof: Proof,
    pub named: Vec<(Thm, String)>,
}

/// Replays a compact file into an inspection graph.
///
/// Cost: one kernel step for most symbols, up to about ten for a derived
/// rule, and one walk along the variables of a rule for each of its uses.
/// Memory: all inferences and terms, as in a trace of the other format.
pub fn inspect_proof(data: &[u8]) -> Result<Replayed> {
    let mut reader = reader::start(data)?;
    let mut r = Replayer {
        p: Proof::new(),
        named: vec![],
        names: FastSet::default(),
        types: vec![],
        terms: vec![],
        thms: vec![],
        typedefs: vec![],
        known: Known::new(reader.recent as usize),
        table: Table::default(),
        mp: None,
        digits: None,
        scope: vec![],
        input: Input::default(),
    };
    let mut number = 1usize;
    loop {
        let mut pos = 0;
        let record = reader.next(&mut r.input.tokens, &mut pos);
        let (command, len) = match record {
            Ok(Some(record)) => record,
            Ok(None) => break,
            Err(e) => return Err(format!("line {}, column {}: {e}", number + 1, pos + 1).into()),
        };
        number += 1;
        r.input.index = 0;
        r.input.pos = 1;
        r.line(command, len).map_err(|e| format!("line {number}, column {}: {e}", r.input.pos + 1))?;
    }
    Ok(Replayed { proof: r.p, named: r.named })
}

/// Compatibility name for inspection replay.
pub use inspect_proof as replay;

/// Entry `n` of a table.
pub(crate) fn get<T: Copy>(table: &[T], n: usize, what: &'static str) -> Result<T> {
    table.get(n).copied().ok_or(Error::from(what))
}

pub(crate) const NO_TYPE: &str = "there is no type with this number";
pub(crate) const NO_TERM: &str = "there is no term with this number";
pub(crate) const NO_THM: &str = "there is no theorem with this number";

pub(crate) struct Replayer {
    pub p: Proof,
    named: Vec<(Thm, String)>,
    /// the names in `named`
    names: FastSet<String>,
    pub types: Vec<Ty>,
    pub terms: Vec<Tm>,
    pub thms: Vec<Thm>,
    typedefs: Vec<Thm>,
    pub known: Known,
    pub table: Table,
    pub mp: Option<ModusPonens>,
    /// the functions for the digits 0 and 1, and the empty numeral
    pub digits: Option<[Tm; 3]>,
    /// the assumptions in scope, the innermost one last
    pub scope: Vec<Tm>,
    pub input: Input,
}

impl Replayer {
    fn line(&mut self, command: Command<'_>, len: usize) -> Result<()> {
        match command {
            Command::Proof => {
                let i = self.proof(crate::goal::Goal::Any)?;
                self.add_thm(i);
            }
            Command::Term => {
                let t = self.term()?;
                self.terms.push(t);
            }
            Command::Macro(body) => {
                self.input.macros.push(body);
                return Ok(());
            }
            Command::Mp(id) => {
                if self.mp.is_some() {
                    return Err("there is a line M already".into());
                }
                self.input.pos = len;
                let i = get(&self.thms, id as usize, NO_THM)?;
                let mp = ModusPonens::new(&self.p, i).ok_or("the theorem is not of the form [p] |- (p OP q) = q")?;
                self.table.implies = Some(mp.implies);
                self.mp = Some(mp);
                return Ok(());
            }
            Command::Digits if self.digits.is_some() => return Err("there is a line N already".into()),
            Command::Digits => self.digits = Some([self.term()?, self.term()?, self.term()?]),
            Command::Plain(c) => return self.plain_line(c, len),
        }
        if self.input.index < self.input.tokens.len() || self.input.is_inside_macro() {
            return Err("the line goes on after its expression".into());
        }
        Ok(())
    }

    /// Resolve the absolute references of an ordinary declaration in compact tables.
    fn plain_line(&mut self, command: Plain<'_>, len: usize) -> Result<()> {
        fn resolve<T: Copy>(pos: &mut usize, table: &[T], r: Ref, error: &'static str) -> Result<T> {
            *pos = r.end;
            get(table, r.id as usize, error)
        }
        let pos = &mut self.input.pos;
        *pos = len;
        let p = &mut self.p;
        match command {
            Plain::TyVar(n) => {
                let n = p.name(trace_name(n)?);
                self.types.push(p.type_var(n));
            }
            Plain::TyApp(args, n) => {
                let args = args.into_iter().map(|r| resolve(pos, &self.types, r, NO_TYPE)).collect::<Result<Vec<_>>>()?;
                *pos = len;
                let n = p.name(trace_name(n)?);
                self.types.push(p.type_operator(n, &args)?);
            }
            Plain::Const(y, n) | Plain::Var(y, n) => {
                let y = resolve(pos, &self.types, y, NO_TYPE)?;
                *pos = len;
                let n = p.name(trace_name(n)?);
                self.terms.push(if matches!(command, Plain::Const(..)) { p.constant(n, y)? } else { p.var(n, y) });
            }
            Plain::Axiom(t) => {
                let t = resolve(pos, &self.terms, t, NO_TERM)?;
                let i = p.axiom(t)?;
                self.add_thm(i);
            }
            Plain::Def(t, n) => {
                let t = resolve(pos, &self.terms, t, NO_TERM)?;
                let i = p.define(t)?;
                *pos = len;
                if p.name_str(p.arg(i, 1)) != trace_name(n)? {
                    return Err("the name is not that of the constant".into());
                }
                self.add_thm(i);
            }
            Plain::TyDef(y, t, h, n) => {
                let y = resolve(pos, &self.types, y, NO_TYPE)?;
                let t = resolve(pos, &self.terms, t, NO_TERM)?;
                let h = resolve(pos, &self.thms, h, NO_THM)?;
                *pos = len;
                let i = p.type_def(y, t, h, trace_name(n)?)?;
                self.typedefs.push(i);
                self.add_thm(i);
            }
            Plain::TyDef2(n) => {
                let a = resolve(pos, &self.typedefs, n, "there is no type definition with this number")?;
                let i = p.type_def_rep(a)?;
                self.add_thm(i);
            }
            Plain::Name(h, n) => {
                let i = resolve(pos, &self.thms, h, NO_THM)?;
                *pos = len;
                let n = trace_name(n)?;
                if !self.names.insert(n.into()) {
                    return Err(format!("there are two theorems {n}").into());
                }
                self.named.push((i, n.into()));
            }
        }
        Ok(())
    }

    /// Gives a theorem the next number.
    pub fn add_thm(&mut self, i: Thm) {
        self.thms.push(i);
        self.known.number(&mut self.p, i);
    }
}

/// The symbols of a line, with macros put in.
#[derive(Default)]
pub(crate) struct Input {
    tokens: Vec<Token>,
    index: usize,
    pos: usize,
    macros: Vec<Vec<Symbol>>,
    /// so many macros are known not to call themselves
    checked: usize,
    /// the macro bodies that are being read, each with the position in it
    calls: Vec<Call>,
}

impl Input {
    /// The next symbol of the line itself.
    fn read(&mut self) -> Result<Symbol> {
        let t = self.tokens.get(self.index).ok_or("the expression is not complete")?;
        self.index += 1;
        self.pos = t.end;
        Ok(t.symbol)
    }

    /// The next symbol.
    pub fn next(&mut self) -> Result<Symbol> {
        loop {
            let s = match cursor::read(&self.macros, &mut self.calls) {
                Some(s) => s,
                None => self.read()?,
            };
            if s.op != Op::Macro {
                return Ok(s);
            }
            if s.number as usize >= self.macros.len() {
                return Err("there is no macro with this number".into());
            }
            if self.checked < self.macros.len() {
                self.check_macros()?;
            }
            self.calls.push(Call { body: s.number, offset: 0 });
        }
    }

    /// Continues at the place where the innermost macro was called, to read
    /// an argument there.
    pub fn leave_macro(&mut self) -> Result<Call> {
        cursor::leave(&mut self.calls).ok_or(Error::from("an argument outside a macro"))
    }
    pub fn return_to_macro(&mut self, call: Call) {
        cursor::restore(&self.macros, &mut self.calls, call);
    }

    /// Refuses macros that call themselves, also through others.
    fn check_macros(&mut self) -> Result<()> {
        #[derive(Clone, Copy, PartialEq)]
        enum State {
            New,
            Open,
            Done,
        }
        let mut state = vec![State::New; self.macros.len()];
        let mut open: Vec<(usize, usize)> = vec![];
        for start in 0..self.macros.len() {
            if state[start] == State::New {
                state[start] = State::Open;
                open.push((start, 0));
            }
            while let Some((body, at)) = open.last_mut() {
                let Some(s) = self.macros[*body].get(*at) else {
                    state[*body] = State::Done;
                    open.pop();
                    continue;
                };
                *at += 1;
                // one that does not exist is an error when it is called
                let called = s.number as usize;
                match state.get(called).filter(|_| s.op == Op::Macro) {
                    Some(State::New) => {
                        state[called] = State::Open;
                        open.push((called, 0));
                    }
                    Some(State::Open) => return Err("a macro calls itself".into()),
                    Some(State::Done) | None => {}
                }
            }
        }
        self.checked = self.macros.len();
        Ok(())
    }

    /// Is something left of a macro body? Forgets finished ones.
    fn is_inside_macro(&mut self) -> bool {
        cursor::resume(&self.macros, &mut self.calls)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lines after a header that declares bool, x and y.
    fn replay_lines(lines: &str) -> std::result::Result<Vec<String>, String> {
        let file = format!("HOLTrace-c 8\nb0 bool\nd0 x\nd0 y\n{}\n", lines.trim_end_matches('\n'));
        let r = replay(file.as_bytes()).map_err(|e| e.to_string())?;
        Ok(r.named.iter().map(|(i, name)| format!("{name}: {}", r.proof.show_thm(*i, 100))).collect())
    }

    #[test]
    fn expressions_use_what_is_known() {
        // TRANS (ASSUME (x = y)) (REFL y): the second premise needs no term
        let eq = "b2 0 0 fun\nb2 0 1 fun\nc2 =\n:@@%2%0%1\n";
        assert_eq!(replay_lines(&format!("{eq}=vu%3r\n/0 t")).unwrap(), ["t: [(x = y)] |- (x = y)"]);
        // the same with a macro for `u%3`, and one whose argument is `r`
        assert_eq!(replay_lines(&format!("{eq}!u%3\n!v!0?\n=!1r\n/0 t\n")).unwrap(), ["t: [(x = y)] |- (x = y)"]);
        // `.` finds the first premise again, `*` numbers it
        assert_eq!(replay_lines(&format!("{eq}=v*u%3y.\n=r%0\n/1 t")).unwrap(), ["t: [(x = y)] |- (x = x)"]);
    }

    #[test]
    fn a_macro_can_be_an_argument_of_itself() {
        let eq = "b2 0 0 fun\nb2 0 1 fun\nc2 =\n:@@%2%0%1\n";
        // y(y(v (y(y A)) (y(y .)))) with y(y ?) as macro 0
        let file = format!("{eq}!y!1\n!y?\n=!0v!0*u%3!0r\n/1 t");
        assert_eq!(replay_lines(&file).unwrap(), ["t: [(x = y)] |- (x = y)"]);
    }

    #[test]
    fn a_term_for_a_variable_has_its_type() {
        // theorem 0 is [x = y] |- x = y, theorem 1 is |- f = f with f: bool->bool
        let start = "b2 0 0 fun\nb2 0 1 fun\nc2 =\n:@@%2%0%1\nd1 f\n=u%3\n=r%4\n";
        assert_eq!(replay_lines(&format!("{start}=j0#0%1%1\n/2 t")).unwrap(), ["t: [(y = y)] |- (y = y)"]);
        for line in ["=j0#0%4%1", "=l0#0%1%4", "=j0#1%0", "=k1#0%4%4u%3"] {
            let e = replay_lines(&format!("{start}{line}")).unwrap_err();
            assert!(e.contains("has another type"), "{line}: {e}");
        }
    }

    #[test]
    fn some_lines_occur_only_once() {
        let error = |lines: &str| replay_lines(lines).unwrap_err();
        assert_eq!(replay_lines("N%0%0%0").unwrap(), [""; 0]);
        assert_eq!(error("N%0%0%0\nN%0%0%0"), "line 6, column 2: there is a line N already");
        // x = ((x = y) = y) as an axiom, so [x] |- (x = y) = y
        let start = "b2 0 0 fun\nb2 0 1 fun\nc2 =\n:@@%2%0%1\n:@@%2%3%1\n:@@%2%0%4\nX5\n=pu%0#0\n";
        assert_eq!(replay_lines(&format!("{start}M#1")).unwrap(), [""; 0]);
        assert_eq!(error(&format!("{start}M#1\nM#1")), "line 14, column 2: there is a line M already");
    }

    #[test]
    fn broken_files_are_refused() {
        let error = |lines: &str| replay_lines(lines).unwrap_err();
        assert!(replay(b"HOLTrace 1 noclaims\n").is_err());
        assert!(replay(b"").is_err());
        assert!(replay(b"HOLTrace-c 8\n").is_ok());
        for first in ["HOLTrace-c 8", "HOLTrace-c \n", "HOLTrace-c 8 \n", "HOLTrace-c 8 junk\n", "HOLTrace-c 8x\n"] {
            assert!(replay(first.as_bytes()).is_err(), "{first}");
        }
        assert_eq!(error("=r%5"), "line 5, column 5: there is no term with this number");
        assert_eq!(error("=r%0%1"), "line 5, column 5: the line goes on after its expression");
        assert_eq!(error("=v"), "line 5, column 3: the expression is not complete");
        assert_eq!(error("=."), "line 5, column 3: no known theorem proves the goal");
        assert_eq!(error("=#0"), "line 5, column 4: there is no theorem with this number");
        assert_eq!(error("=,"), "line 5, column 3: no rule in the table fits the goal");
        assert_eq!(error("=mu%0u%1"), "line 5, column 3: no implication is declared");
        assert_eq!(error("=rX5"), "line 5, column 5: no digits are declared");
        assert_eq!(error("=?"), "line 5, column 3: an argument outside a macro");
        assert_eq!(error("!!0\n=!0"), "line 6, column 4: a macro calls itself");
        assert_eq!(error("!!1\n!!0\n=!0"), "line 7, column 4: a macro calls itself");
        assert_eq!(error(":@%0%1"), "line 5, column 7: the types of an application do not fit");
        assert_eq!(error("=u%99999999999"), "line 5, column 10: a number is too large");
        assert_eq!(error("/0 t"), "line 5, column 4: there is no theorem with this number");
        assert_eq!(error("=r%0\n/0 t\n/0 t"), "line 7, column 5: there are two theorems t");
        assert_eq!(error("=r%"), "line 5, column 4: a number is expected");
        assert_eq!(error("=ur%0"), "line 5, column 4: a term is expected");
        assert_eq!(error(":Y1000000%0"), "line 5, column 10: a number is too large for 30 binary digits");
        assert_eq!(error(":YVVVVVV%0"), "line 5, column 11: no digits are declared");
        assert_eq!(error("X0 junk"), "line 5, column 4: the line goes on after its number");
        assert_eq!(error("=r%0\n/0 "), "line 6, column 4: a name is missing");
        assert!(error("a").contains("a name is missing"));
        assert!(error("d0 π").contains("not printable ASCII"));
        assert!(error("=r%0\n/0 x\t").contains("not printable ASCII"));
        assert_eq!(error("K"), "line 5, column 2: unknown kind of line");
        assert_eq!(error("\n=r%0"), "line 5, column 1: empty line");
        assert_eq!(error("c0 c"), "line 5, column 5: no such constant");
    }
}
