//! HOLTrace-c evaluates prefix expressions with information about their results.

mod derived;
mod goal;
mod input;
mod lemma;

use crate::kernel::{Proof, Result, Thm, Tm, Ty};
use crate::records::{back, entry, Reader, Tables};
use derived::{beta_conv, conv, cut, sym, ModusPonens};
use goal::{Goal, Side};
use input::{symbols, Input, Symbol};
use lemma::Entry;
use std::collections::VecDeque;

pub struct Replay {
    window: usize,
    recent: VecDeque<Thm>,
    digits: Option<[Tm; 3]>,
    mp: Option<ModusPonens>,
    rules: Vec<Entry>,
    assumptions: Vec<Tm>,
    input: Input,
    depth: usize,
}

impl Replay {
    pub fn new(window: usize) -> Self {
        Self {
            window,
            recent: VecDeque::new(),
            digits: None,
            mp: None,
            rules: vec![],
            assumptions: vec![],
            input: Input::default(),
            depth: 0,
        }
    }

    pub fn line(&mut self, s: &mut Tables, tag: u8, r: Reader<'_>) -> Result<()> {
        match tag {
            b'!' => self.input.define(symbols(r)?),
            b'M' => {
                let tokens = symbols(r)?;
                let [Symbol { tag: b'#', number }] = tokens[..] else {
                    return Err("expected M followed by a theorem reference".into());
                };
                if self.mp.is_some() {
                    return Err("duplicate M record".into());
                }
                let th = entry(&s.theorems, number as usize)?;
                self.mp = Some(ModusPonens::new(&s.proof, th).ok_or("invalid modus ponens theorem")?);
            }
            b'=' | b':' | b'N' => {
                self.input.start(symbols(r)?);
                match tag {
                    b'=' => {
                        let th = self.proof(s, Goal::Any)?;
                        s.theorems.push(th);
                    }
                    b':' => {
                        let term = self.term(s)?;
                        s.terms.push(term);
                    }
                    _ => {
                        if self.digits.is_some() {
                            return Err("duplicate N record".into());
                        }
                        self.digits = Some([self.term(s)?, self.term(s)?, self.term(s)?]);
                    }
                }
                self.input.end()?;
            }
            _ => {
                if let Some(th) = s.declaration(tag, r)? {
                    s.theorems.push(th);
                }
            }
        }
        Ok(())
    }

    fn nested<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth == 65_536 {
            return Err("expression nesting limit".into());
        }
        self.depth += 1;
        let result = read(self);
        self.depth -= 1;
        result
    }

    fn argument<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let call = self.input.argument()?;
        let result = self.nested(read);
        self.input.restore(call);
        result
    }

    fn assumption(&mut self, n: u32) -> Result<Tm> {
        self.assumptions.iter().rev().nth(n as usize).copied().ok_or_else(|| "no such assumption in scope".into())
    }

    fn number(&mut self, tag: u8) -> Result<u32> {
        let symbol = self.input.next()?;
        match symbol.tag {
            b'?' => self.argument(|r| r.number(tag)),
            c if c == tag => Ok(symbol.number),
            _ => Err("unexpected reference kind".into()),
        }
    }

    fn term(&mut self, s: &mut Tables) -> Result<Tm> {
        self.nested(|replay| replay.read_term(s))
    }

    fn read_term(&mut self, s: &mut Tables) -> Result<Tm> {
        let Symbol { tag, number } = self.input.next()?;
        match tag {
            b'?' => self.argument(|r| r.term(s)),
            b'%' => entry(&s.terms, number as usize),
            b'~' => back(&s.terms, number as usize),
            b'$' => self.assumption(number),
            b'@' => {
                let (f, x) = (self.term(s)?, self.term(s)?);
                s.proof.apply(f, x)
            }
            b'\\' => {
                let (v, b) = (self.term(s)?, self.term(s)?);
                if !s.proof.is_var(v) {
                    return Err("abstraction requires a variable".into());
                }
                Ok(s.proof.abs(v, b))
            }
            b'*' => {
                let t = self.term(s)?;
                s.terms.push(t);
                Ok(t)
            }
            b'X' | b'Y' => {
                let digits = self.digits.ok_or("no N record")?;
                let (width, mut t) = if tag == b'X' { (u32::BITS - number.leading_zeros(), digits[2]) } else { (30, self.term(s)?) };
                for bit in (0..width).rev() {
                    t = s.proof.apply(digits[(number >> bit & 1) as usize], t)?;
                }
                Ok(t)
            }
            _ => Err("expected a term expression".into()),
        }
    }

    fn proof(&mut self, s: &mut Tables, goal: Goal) -> Result<Thm> {
        self.nested(|r| {
            let symbol = r.input.next()?;
            r.proof_from(s, goal, symbol)
        })
    }

    fn proof_from(&mut self, s: &mut Tables, goal: Goal, Symbol { tag, number }: Symbol) -> Result<Thm> {
        match tag {
            b'?' => self.argument(|r| r.proof(s, goal)),
            b'.' => self.recall(s, goal),
            b'*' => {
                let th = self.proof(s, goal)?;
                s.theorems.push(th);
                Ok(th)
            }
            _ => {
                let th = self.rule(s, goal.exact(), tag, number)?;
                // Only these operations contribute to the recent window.
                if self.window != 0 && b"efvwpqzsotyhgxamnikjl{}[];,".contains(&tag) {
                    if self.recent.len() == self.window {
                        self.recent.pop_front();
                    }
                    self.recent.push_back(th);
                }
                Ok(th)
            }
        }
    }

    fn recall(&self, s: &mut Tables, goal: Goal) -> Result<Thm> {
        fn candidate(p: &mut Proof, goal: Goal, ths: impl Iterator<Item = Thm>) -> Option<Thm> {
            let (side, wanted) = goal.key(p)?;
            for th in ths {
                let c = p.concl(th);
                let part = match (side, p.dest_eq(c)) {
                    (Side::Left, Some((l, _))) => l,
                    (Side::Right, Some((_, r))) => r,
                    (Side::Statement, None) => c,
                    _ => continue,
                };
                let key = if matches!(goal, Goal::Form(_)) { p.alpha(part) } else { part };
                if key == wanted {
                    return goal.agrees(p, c).then_some(th);
                }
            }
            None
        }
        candidate(&mut s.proof, goal, self.recent.iter().rev().copied())
            .or_else(|| candidate(&mut s.proof, goal, s.theorems.iter().rev().copied()))
            .ok_or_else(|| "no theorem matches recall goal".into())
    }

    fn under(&mut self, s: &mut Tables, goal: Goal, assumption: Tm) -> Result<Thm> {
        self.assumptions.push(assumption);
        let th = self.proof(s, goal);
        self.assumptions.pop();
        th
    }

    fn mp(&self) -> Result<ModusPonens> {
        self.mp.ok_or_else(|| "no M record".into())
    }

    fn rule(&mut self, s: &mut Tables, goal: Goal, tag: u8, n: u32) -> Result<Thm> {
        use Goal::{Any, Left, Right, Whole};
        match tag {
            b'#' => entry(&s.theorems, n as usize),
            b'-' => back(&s.theorems, n as usize),
            b'_' => self.proof(s, Any),

            b'r' | b'b' => {
                let t = match (tag, goal) {
                    (_, Left(t)) | (b'r', Right(t)) => t,
                    (_, Whole(t)) => s.proof.sides(t)?.0,
                    _ => self.term(s)?,
                };
                if tag == b'r' {
                    s.proof.refl(t)
                } else {
                    beta_conv(&mut s.proof, t)
                }
            }
            b'u' => {
                let t = if let Whole(t) = goal { t } else { self.term(s)? };
                s.proof.assume(t)
            }
            b'e' => {
                let (f, x) = match goal {
                    Left(t) => {
                        let (f, x) = s.proof.dest_app(t)?;
                        (Left(f), Left(x))
                    }
                    Right(t) => {
                        let (f, x) = s.proof.dest_app(t)?;
                        (Right(f), Right(x))
                    }
                    Whole(t) => {
                        let (l, r) = s.proof.sides(t)?;
                        let ((f, x), (g, y)) = (s.proof.dest_app(l)?, s.proof.dest_app(r)?);
                        (Whole(s.proof.equation(f, g)?), Whole(s.proof.equation(x, y)?))
                    }
                    _ => (Any, Any),
                };
                let (f, x) = (self.proof(s, f)?, self.proof(s, x)?);
                s.proof.mk_comb(f, x)
            }
            b'f' => {
                let (var, body) = match goal {
                    Left(t) => {
                        let (v, b) = s.proof.dest_abs(t)?;
                        (v, Left(b))
                    }
                    Right(t) => {
                        let (v, b) = s.proof.dest_abs(t)?;
                        (v, Right(b))
                    }
                    Whole(t) => {
                        let (l, r) = s.proof.sides(t)?;
                        let ((v, b), (w, c)) = (s.proof.dest_abs(l)?, s.proof.dest_abs(r)?);
                        (v, if v == w { Whole(s.proof.equation(b, c)?) } else { Left(b) })
                    }
                    _ => (self.term(s)?, Any),
                };
                let th = self.proof(s, body)?;
                s.proof.mk_abs(var, th)
            }
            b'v' | b'w' => self.trans(s, goal, tag),
            b'p' | b'q' => self.eq_mp(s, goal, tag),
            b'z' => {
                let (a, right) = match goal {
                    Whole(t) => {
                        let (l, r) = s.proof.sides(t)?;
                        (self.under(s, Whole(l), r)?, Whole(r))
                    }
                    Left(l) => (self.proof(s, Whole(l))?, Any),
                    _ => (self.proof(s, Any)?, Any),
                };
                let b = self.under(s, right, s.proof.concl(a))?;
                s.proof.deduct(a, b)
            }
            b's' | b'o' => {
                let th = self.proof(s, Any)?;
                let mut pairs = vec![];
                for _ in 0..n {
                    pairs.push((self.term(s)?, self.term(s)?));
                }
                s.proof.instantiate(th, &pairs, tag == b'o')
            }
            b't' => {
                let th = self.proof(s, Any)?;
                let mut pairs = vec![];
                for _ in 0..n {
                    let mut ty = || -> Result<Ty> { entry(&s.types, self.number(b'&')? as usize) };
                    pairs.push((ty()?, ty()?));
                }
                s.proof.inst_type(th, &pairs)
            }

            b'y' => {
                let goal = match goal {
                    Left(t) => Right(t),
                    Right(t) => Left(t),
                    Whole(t) => {
                        let (l, r) = s.proof.sides(t)?;
                        Whole(s.proof.eq(r, l))
                    }
                    g => g,
                };
                let th = self.proof(s, goal)?;
                sym(&mut s.proof, th)
            }
            b'h' => {
                let a = self.proof(s, Any)?;
                let b = self.under(s, goal, s.proof.concl(a))?;
                cut(&mut s.proof, a, b)
            }
            b'g' => {
                let b = self.proof(s, goal)?;
                let n = self.number(b'$')? as usize;
                let hypothesis = *s.proof.hyps(b).get(n).ok_or("no such hypothesis")?;
                let hypothesis = s.proof.alpha(hypothesis);
                let a = self.proof(s, Goal::statement(&s.proof, hypothesis))?;
                cut(&mut s.proof, a, b)
            }
            b'x' => self.conv(s, goal),
            b'a' => {
                let mp = self.mp()?;
                let mut th = self.proof(s, Any)?;
                for _ in 0..n {
                    let (l, _) = mp.split(&s.proof, s.proof.concl(th))?;
                    let a = self.proof(s, Whole(l))?;
                    th = mp.apply(&mut s.proof, th, a)?;
                }
                Ok(th)
            }
            b'm' | b'n' => {
                let mp = self.mp()?;
                let a = self.proof(s, Any)?;
                let goal = if let (b'n', Whole(t)) = (tag, goal) {
                    let premise = s.proof.concl(a);
                    Whole(mp.implication(&mut s.proof, premise, t)?)
                } else {
                    Any
                };
                let th = self.proof(s, goal)?;
                mp.apply(&mut s.proof, th, a)
            }
            b'i' | b'j' | b'k' | b'l' | b'{' | b'}' | b'[' | b']' => self.lemma(s, goal, tag, n, false),
            b';' => self.register(s, goal),
            b',' => self.recall_rule(s, goal),
            _ => Err("expected a proof expression".into()),
        }
    }

    fn trans(&mut self, s: &mut Tables, goal: Goal, tag: u8) -> Result<Thm> {
        use Goal::{Any, Left, Right, Whole};
        if tag == b'v' && !matches!(goal, Right(_)) {
            let (first, right) = if let Whole(t) = goal {
                let (l, r) = s.proof.sides(t)?;
                (Left(l), Some(r))
            } else {
                (goal, None)
            };
            let a = self.proof(s, first)?;
            let (_, middle) = s.proof.sides(s.proof.concl(a))?;
            let second = match right {
                Some(r) => Whole(s.proof.equation(middle, r)?),
                None => Left(middle),
            };
            let b = self.proof(s, second)?;
            s.proof.trans(a, b)
        } else {
            let (second, left) = match (tag, goal) {
                (b'v', _) => (goal, None),
                (_, Whole(t)) => {
                    let (l, r) = s.proof.sides(t)?;
                    (Right(r), Some(l))
                }
                _ => (Any, None),
            };
            let b = self.proof(s, second)?;
            let (middle, _) = s.proof.sides(s.proof.concl(b))?;
            let first = match left {
                Some(l) => Whole(s.proof.equation(l, middle)?),
                None => Right(middle),
            };
            let a = self.proof(s, first)?;
            s.proof.trans(a, b)
        }
    }

    fn eq_mp(&mut self, s: &mut Tables, goal: Goal, tag: u8) -> Result<Thm> {
        use Goal::{Any, Left, Right, Whole};
        let (equation_th, other) = match (tag, goal) {
            (b'p', Whole(t)) => {
                let eq = self.proof(s, Right(t))?;
                let (left, _) = s.proof.sides(s.proof.concl(eq))?;
                (eq, self.proof(s, Whole(left))?)
            }
            (b'q', Whole(t)) => {
                let a = self.proof(s, Any)?;
                let left = s.proof.concl(a);
                let eq = s.proof.equation(left, t)?;
                (self.proof(s, Whole(eq))?, a)
            }
            (b'p', _) => {
                let a = self.proof(s, Any)?;
                (self.proof(s, Left(s.proof.concl(a)))?, a)
            }
            _ => {
                let eq = self.proof(s, Any)?;
                let (left, _) = s.proof.sides(s.proof.concl(eq))?;
                (eq, self.proof(s, Whole(left))?)
            }
        };
        s.proof.eq_mp(equation_th, other)
    }

    fn conv(&mut self, s: &mut Tables, goal: Goal) -> Result<Thm> {
        use Goal::{Any, Left, Right, Whole};
        if let Right(_) = goal {
            let d = self.proof(s, goal)?;
            let (r, _) = s.proof.sides(s.proof.concl(d))?;
            let th = self.proof(s, Right(r))?;
            let (a, _) = s.proof.sides(s.proof.concl(th))?;
            let c = self.proof(s, Left(a))?;
            return conv(&mut s.proof, c, th, d);
        }
        let (first, right) = match goal {
            Left(l) => (Right(l), None),
            Whole(t) => {
                let (l, r) = s.proof.sides(t)?;
                (Right(l), Some(r))
            }
            _ => (Any, None),
        };
        let c = self.proof(s, first)?;
        let (a, _) = s.proof.sides(s.proof.concl(c))?;
        let th = self.proof(s, Left(a))?;
        let (_, r) = s.proof.sides(s.proof.concl(th))?;
        let last = match right {
            Some(t) => Whole(s.proof.equation(r, t)?),
            None => Left(r),
        };
        let d = self.proof(s, last)?;
        conv(&mut s.proof, c, th, d)
    }
}
