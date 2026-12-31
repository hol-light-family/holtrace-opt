//! Reads a trace: every line is run by the kernel.

use super::claims::Claims;
use super::write::Numbers;
use super::{Fields, HEADER, HEADER_CLAIMS};
use crate::outline::Outline;
use inspect::util::{trace_name, FastSet, NONE};
use inspect::{Error, Proof, Result, Rule, Thm, Tm, Ty};

/// Reads and checks a trace. With claims, they are compared with what the
/// kernel derives.
pub fn read(data: &[u8]) -> Result<(Proof, Outline)> {
    read_with(data, 1)
}

/// The same. With several threads, another one fills the table of terms.
pub fn read_with(data: &[u8], threads: usize) -> Result<(Proof, Outline)> {
    let mut r = Reader::new(Proof::new());
    if threads > 1 {
        r.p.start_helper();
    }
    r.read(data)?;
    r.p.stop_helper();
    Ok((r.p, Outline { named: r.named, ..Default::default() }))
}

/// Reads a trace that this program has written. It must have claims or not, as
/// `claims` says, and state its theorems exactly as HOL Light does.
pub fn read_back(data: &[u8], claims: bool) -> Result<(Proof, Outline)> {
    let mut r = Reader::new(Proof::new());
    r.exact = Some(Claims::default());
    r.read(data)?;
    if r.claims != claims {
        return Err("the first line is wrong".into());
    }
    Ok((r.p, Outline { named: r.named, ..Default::default() }))
}

/// Reads one trace into a proof.
#[derive(Clone)]
pub struct Reader {
    pub p: Proof,
    pub named: Vec<(Thm, String)>,
    /// the names in `named`
    names: FastSet<String>,
    types: Vec<Ty>,
    terms: Vec<Tm>,
    thms: Vec<Thm>,
    typedefs: Vec<Thm>,
    claims: bool,
    /// with claims, the last inference: lines that state its theorem follow
    last: Option<Thm>,
    /// some inference has no number: no such line follows, or a line took several
    unnumbered: bool,
    /// for claims with the hypotheses that HOL Light has, in its order and with
    /// its bound names. Without this, a claim is compared as a set of
    /// hypotheses up to alpha-equivalence.
    exact: Option<Claims>,
}

impl Reader {
    pub fn new(p: Proof) -> Self {
        Reader {
            p,
            named: vec![],
            names: FastSet::default(),
            types: vec![],
            terms: vec![],
            thms: vec![],
            typedefs: vec![],
            claims: false,
            last: None,
            unnumbered: false,
            exact: None,
        }
    }

    /// Does the trace state its theorems?
    pub fn claims(&self) -> bool {
        self.claims
    }

    /// Can a further part mention every theorem?
    pub fn is_numbered(&self) -> bool {
        !self.unnumbered && (!self.claims || self.last.is_none_or(|i| self.thms.last() == Some(&i)))
    }

    pub fn read(&mut self, data: &[u8]) -> Result<()> {
        let mut lines = data.split(|&c| c == b'\n');
        self.claims = match lines.next() {
            Some(HEADER) => false,
            Some(HEADER_CLAIMS) => true,
            line => return Err(super::no_trace(line.unwrap_or_default()).into()),
        };
        Self::complete(data)?;
        self.lines(lines, 2)
    }

    /// Reads a further part of a trace.
    pub fn read_part(&mut self, data: &[u8]) -> Result<()> {
        Self::complete(data)?;
        self.lines(data.split(|&c| c == b'\n'), 1)
    }

    /// The numbers of the records so far, for a proof `p` that starts with
    /// what was read.
    pub fn numbers(&self, p: &Proof) -> Numbers {
        let first = |records: &[u32], size: usize| {
            let mut numbers = vec![NONE; size];
            for (k, &i) in records.iter().enumerate().rev() {
                numbers[i as usize] = k as u32;
            }
            numbers
        };
        Numbers {
            types: first(&self.types, p.type_count()),
            terms: first(&self.terms, p.term_count()),
            thms: first(&self.thms, p.len() as usize),
            typedefs: self.typedefs.iter().enumerate().map(|(k, &i)| (i, k as u32)).collect(),
            type_count: self.types.len() as u32,
            term_count: self.terms.len() as u32,
            thm_count: self.thms.len() as u32,
            ..Default::default()
        }
    }

    /// A last line without an end may be the beginning of a longer one.
    fn complete(data: &[u8]) -> Result<()> {
        match data.last() {
            None | Some(b'\n') => Ok(()),
            _ => Err("the last line does not end with a newline: is the file complete?".into()),
        }
    }

    fn lines<'a>(&mut self, lines: impl Iterator<Item = &'a [u8]>, first: usize) -> Result<()> {
        let mut lines = lines.enumerate().peekable();
        while let Some((n, l)) = lines.next() {
            if l.is_empty() && lines.peek().is_none() {
                break;
            }
            self.line(l).map_err(|e| {
                let text = String::from_utf8_lossy(&l[..l.len().min(60)]);
                Error::from(format!("line {} ({text}): {e}", n + first))
            })?;
        }
        Ok(())
    }

    fn ty(&self, f: &mut Fields) -> Result<Ty> {
        f.reference(self.types.len()).map(|i| self.types[i]).ok_or("bad type reference".into())
    }
    fn tm(&self, f: &mut Fields) -> Result<Tm> {
        f.reference(self.terms.len()).map(|i| self.terms[i]).ok_or("bad term reference".into())
    }
    fn th(&self, f: &mut Fields) -> Result<Thm> {
        f.reference(self.thms.len()).map(|i| self.thms[i]).ok_or("bad theorem reference".into())
    }

    fn line(&mut self, l: &[u8]) -> Result<()> {
        let Some((&kind, rest)) = l.split_first() else { return Err("empty line".into()) };
        let mut f = Fields { rest };
        let f = &mut f;
        let before = self.p.len();
        let i = match kind {
            b'a' => {
                let n = self.p.name(trace_name(f.rest)?);
                self.types.push(self.p.type_var(n));
                return Ok(());
            }
            b'b' => {
                let n = f.arity()?;
                let args = (0..n).map(|_| self.ty(f)).collect::<Result<Vec<_>>>()?;
                let n = self.p.name(trace_name(f.rest)?);
                self.types.push(self.p.type_operator(n, &args)?);
                return Ok(());
            }
            b'c' | b'd' => {
                let y = self.ty(f)?;
                let n = self.p.name(trace_name(f.rest)?);
                self.terms.push(if kind == b'c' { self.p.constant(n, y)? } else { self.p.var(n, y) });
                return Ok(());
            }
            b'e' | b'f' => {
                let (y, a, b) = (self.ty(f)?, self.tm(f)?, self.tm(f)?);
                f.end()?;
                let t = if kind == b'f' {
                    if !self.p.is_var(a) {
                        return Err("abstraction over a term that is no variable".into());
                    }
                    self.p.abs(a, b)
                } else {
                    if !self.p.app_fits(a, b) {
                        return Err("the types of an application do not fit".into());
                    }
                    self.p.app(a, b)
                };
                if self.p.type_of(t) != y {
                    return Err("the type field is wrong".into());
                }
                self.terms.push(t);
                return Ok(());
            }
            b't' if self.claims => return self.claim(f),
            b'/' => {
                let i = self.th(f)?;
                if f.rest.is_empty() {
                    return Err(super::EMPTY_NAME.into());
                }
                let name = trace_name(f.rest)?;
                if !self.names.insert(name.into()) {
                    return Err(super::two_theorems(name).into());
                }
                self.named.push((i, name.into()));
                return Ok(());
            }
            b',' | b';' => return Ok(()),
            b'R' | b'U' | b'B' => {
                let t = self.tm(f)?;
                let rule = [Rule::Refl, Rule::Assume, Rule::Beta][b"RUB".iter().position(|&c| c == kind).unwrap_or(0)];
                self.p.infer(rule, &[t])?
            }
            b'P' | b'V' | b'E' | b'Z' => {
                let rule = [Rule::EqMp, Rule::Trans, Rule::Comb, Rule::Deduct][b"PVEZ".iter().position(|&c| c == kind).unwrap_or(0)];
                let args = [self.th(f)?, self.th(f)?];
                self.p.infer(rule, &args)?
            }
            b'F' => {
                let args = [self.tm(f)?, self.th(f)?];
                self.p.infer(Rule::Abs, &args)?
            }
            b'S' | b'T' => {
                let mut args = vec![self.th(f)?];
                while !f.is_empty() {
                    args.push(if kind == b'S' { self.tm(f)? } else { self.ty(f)? });
                }
                match kind {
                    b'S' => self.p.inst_as_given(&args)?,
                    _ => self.p.infer(Rule::InstType, &args)?,
                }
            }
            b'X' => {
                let t = self.tm(f)?;
                self.p.axiom(t)?
            }
            b'C' => {
                let t = self.tm(f)?;
                let i = self.p.define(t)?;
                if self.p.name_str(self.p.arg(i, 1)) != trace_name(f.rest)? {
                    return Err("the name field is not the constant's name".into());
                }
                i
            }
            b'A' => {
                let (y, t, th) = (self.ty(f)?, self.tm(f)?, self.th(f)?);
                let i = self.p.type_def(y, t, th, trace_name(f.rest)?)?;
                self.typedefs.push(i);
                i
            }
            b'D' => {
                let a = f.reference(self.typedefs.len()).ok_or("bad type definition reference")?;
                self.p.type_def_rep(self.typedefs[a])?
            }
            _ => return Err("unknown kind of line".into()),
        };
        if !matches!(kind, b'C' | b'A') {
            f.end()?;
        }
        // INST can take several inferences, and only the last one has a number
        self.unnumbered |= i > before;
        if self.claims {
            self.unnumbered |= !self.is_numbered();
            self.last = Some(i);
            if let Some(exact) = &mut self.exact {
                for j in before..=i {
                    exact.add(&mut self.p, j);
                }
            }
        } else {
            self.thms.push(i);
        }
        Ok(())
    }

    /// A claim: hypotheses, then the conclusion of the last inference. An
    /// inference can have several.
    fn claim(&mut self, f: &mut Fields) -> Result<()> {
        let Some(i) = self.last else { return Err("a claim without an inference".into()) };
        let mut terms = vec![];
        while !f.is_empty() {
            terms.push(self.tm(f)?);
        }
        if terms.pop() != Some(self.p.concl(i)) {
            return Err("the claimed conclusion is wrong".into());
        }
        let right = match &self.exact {
            Some(exact) => exact.hyps(i).iter().map(|h| h.named).eq(terms),
            None => self.p.hyps_of(&terms) == self.p.hyps_id(i),
        };
        if !right {
            return Err("the claimed hypotheses are wrong".into());
        }
        self.thms.push(i);
        Ok(())
    }
}
