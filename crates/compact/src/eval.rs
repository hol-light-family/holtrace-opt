//! Evaluates proof expressions.

use crate::format::{Family, Op, Symbol};
use crate::goal::{apply, dest_abs, dest_app, equation, sides, Goal};
use crate::lemma::Lemma;
use crate::net::Use;
use crate::order;
use crate::refs::{reference, Origin};
use crate::replay::{Replayer, NO_TERM, NO_THM, NO_TYPE};
use crate::rules::{beta_conv, conv, cut, sym, ModusPonens};
use inspect::{Error, Result, Thm, Tm, Ty};

impl Replayer {
    /// Reads an argument of the innermost macro where the macro was called.
    fn argument<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let call = self.input.leave_macro()?;
        let r = read(self)?;
        self.input.return_to_macro(call);
        Ok(r)
    }

    // ---- types and terms ----

    fn ty(&mut self) -> Result<Ty> {
        let s = self.input.next()?;
        match s.op {
            Op::Type => reference(&self.types, Origin::Absolute, s.number).ok_or_else(|| NO_TYPE.into()),
            Op::Argument => self.argument(Self::ty),
            _ => Err("a type is expected".into()),
        }
    }

    pub fn term(&mut self) -> Result<Tm> {
        let s = self.input.next()?;
        match s.op {
            Op::Term => reference(&self.terms, Origin::Absolute, s.number).ok_or_else(|| NO_TERM.into()),
            Op::TermBack => reference(&self.terms, Origin::Back, s.number).ok_or_else(|| NO_TERM.into()),
            Op::App => {
                let (f, x) = (self.term()?, self.term()?);
                apply(&mut self.p, f, x)
            }
            Op::Lam => {
                let (v, b) = (self.term()?, self.term()?);
                if !self.p.is_var(v) {
                    return Err("an abstraction over a term that is no variable".into());
                }
                Ok(self.p.abs(v, b))
            }
            Op::Save => {
                let t = self.term()?;
                self.terms.push(t);
                Ok(t)
            }
            Op::Assumption => {
                reference(&self.scope, Origin::InScope, s.number).ok_or_else(|| "there is no such assumption in scope".into())
            }
            Op::Numeral => {
                let empty = self.digits()?[2];
                self.numeral(s.number, u32::BITS - s.number.leading_zeros(), empty)
            }
            Op::Digits => {
                let t = self.term()?;
                self.numeral(s.number, 30, t)
            }
            Op::Argument => self.argument(Self::term),
            _ => Err("a term is expected".into()),
        }
    }

    fn digits(&self) -> Result<[Tm; 3]> {
        self.digits.ok_or(Error::from("no digits are declared"))
    }

    /// Puts the lowest `count` binary digits of `n` in front of `t`.
    fn numeral(&mut self, n: u32, count: u32, mut t: Tm) -> Result<Tm> {
        let digits = self.digits()?;
        for i in (0..count).rev() {
            t = apply(&mut self.p, digits[(n >> i & 1) as usize], t)?;
        }
        Ok(t)
    }

    // ---- theorems ----

    /// Evaluates the next proof expression.
    pub fn proof(&mut self, goal: Goal) -> Result<Thm> {
        let s = self.input.next()?;
        self.proof_from(s, goal)
    }

    /// Evaluates the expression that begins with `s`.
    fn proof_from(&mut self, s: Symbol, goal: Goal) -> Result<Thm> {
        let i = match s.op {
            Op::Argument => return self.argument(|r| r.proof(goal)),
            Op::Recall => return self.known.find(&mut self.p, goal).ok_or(Error::from("no known theorem proves the goal")),
            Op::Save => {
                let i = self.proof(goal)?;
                self.add_thm(i);
                return Ok(i);
            }
            _ => self.rule(s, goal.exact())?,
        };
        if s.op.is_noted() {
            self.known.note(&mut self.p, i);
        }
        Ok(i)
    }

    fn mp(&self) -> Result<ModusPonens> {
        self.mp.ok_or(Error::from("no implication is declared"))
    }

    /// Evaluates with an assumption in scope.
    fn proof_under(&mut self, assumption: Tm, goal: Goal) -> Result<Thm> {
        self.scope.push(assumption);
        let i = self.proof(goal)?;
        self.scope.pop();
        Ok(i)
    }

    /// The goals for the function and the argument of MK_COMB.
    fn goals_of_parts(&mut self, goal: Goal) -> Result<(Goal, Goal)> {
        let p = &mut self.p;
        Ok(match goal {
            Goal::Left(t) => {
                let (f, x) = dest_app(p, t)?;
                (Goal::Left(f), Goal::Left(x))
            }
            Goal::Right(t) => {
                let (f, x) = dest_app(p, t)?;
                (Goal::Right(f), Goal::Right(x))
            }
            Goal::Whole(t) => {
                let (l, r) = sides(p, t)?;
                let ((f, x), (g, y)) = (dest_app(p, l)?, dest_app(p, r)?);
                (Goal::Whole(equation(p, f, g)?), Goal::Whole(equation(p, x, y)?))
            }
            Goal::Any | Goal::Form(_) => (Goal::Any, Goal::Any),
        })
    }

    /// The rule for the symbol `s`; the goal is exact.
    fn rule(&mut self, s: Symbol, goal: Goal) -> Result<Thm> {
        if let Some(family) = s.op.family() {
            return self.use_theorem(family, s.number, goal, false);
        }
        match s.op {
            Op::Thm => reference(&self.thms, Origin::Absolute, s.number).ok_or_else(|| NO_THM.into()),
            Op::ThmBack => reference(&self.thms, Origin::Back, s.number).ok_or_else(|| NO_THM.into()),
            Op::Forget => self.proof(Goal::Any),

            Op::Refl => {
                let t = match goal {
                    Goal::Left(t) | Goal::Right(t) => t,
                    Goal::Whole(t) => sides(&self.p, t)?.0,
                    _ => self.term()?,
                };
                self.p.refl(t)
            }
            Op::Assume => {
                let t = if let Goal::Whole(t) = goal { t } else { self.term()? };
                self.p.assume(t)
            }
            Op::Beta => {
                let t = match goal {
                    Goal::Left(t) => t,
                    Goal::Whole(t) => sides(&self.p, t)?.0,
                    _ => self.term()?,
                };
                beta_conv(&mut self.p, t)
            }
            Op::Comb => {
                let (f, x) = self.goals_of_parts(goal)?;
                let (f, x) = (self.proof(f)?, self.proof(x)?);
                self.p.mk_comb(f, x)
            }
            Op::Abs => {
                let (v, body) = match goal {
                    Goal::Left(t) => {
                        let (v, b) = dest_abs(&self.p, t)?;
                        (v, Goal::Left(b))
                    }
                    Goal::Right(t) => {
                        let (v, b) = dest_abs(&self.p, t)?;
                        (v, Goal::Right(b))
                    }
                    Goal::Whole(t) => {
                        let (l, r) = sides(&self.p, t)?;
                        let ((v, b), (w, c)) = (dest_abs(&self.p, l)?, dest_abs(&self.p, r)?);
                        (v, if v == w { Goal::Whole(equation(&mut self.p, b, c)?) } else { Goal::Left(b) })
                    }
                    _ => (self.term()?, Goal::Any),
                };
                let i = self.proof(body)?;
                self.p.mk_abs(v, i)
            }
            Op::Trans => {
                if let Goal::Right(_) = goal {
                    let b = self.proof(goal)?;
                    let (m, _) = sides(&self.p, self.p.concl(b))?;
                    let a = self.proof(Goal::Right(m))?;
                    return self.p.trans(a, b);
                }
                let (first, right) = match goal {
                    Goal::Whole(t) => {
                        let (l, r) = sides(&self.p, t)?;
                        (Goal::Left(l), Some(r))
                    }
                    _ => (goal, None),
                };
                let a = self.proof(first)?;
                let (_, m) = sides(&self.p, self.p.concl(a))?;
                let second = match right {
                    Some(r) => Goal::Whole(equation(&mut self.p, m, r)?),
                    None => Goal::Left(m),
                };
                let b = self.proof(second)?;
                self.p.trans(a, b)
            }
            Op::TransBack => {
                let (second, left) = match goal {
                    Goal::Whole(t) => {
                        let (l, r) = sides(&self.p, t)?;
                        (Goal::Right(r), Some(l))
                    }
                    _ => (Goal::Any, None),
                };
                let b = self.proof(second)?;
                let (m, _) = sides(&self.p, self.p.concl(b))?;
                let first = match left {
                    Some(l) => Goal::Whole(equation(&mut self.p, l, m)?),
                    None => Goal::Right(m),
                };
                let a = self.proof(first)?;
                self.p.trans(a, b)
            }
            Op::EqMp | Op::EqMpBack => self.eq_mp(s.op == Op::EqMp, goal),
            Op::Deduct => {
                let (left, right, assumption) = match goal {
                    Goal::Whole(t) => {
                        let (l, r) = sides(&self.p, t)?;
                        (Goal::Whole(l), Goal::Whole(r), Some(r))
                    }
                    Goal::Left(l) => (Goal::Whole(l), Goal::Any, None),
                    _ => (Goal::Any, Goal::Any, None),
                };
                let a = match assumption {
                    Some(t) => self.proof_under(t, left)?,
                    None => self.proof(left)?,
                };
                let b = self.proof_under(self.p.concl(a), right)?;
                self.p.deduct(a, b)
            }
            Op::Inst | Op::OrderedInst => {
                let i = self.proof(Goal::Any)?;
                let mut pairs = vec![];
                for _ in 0..s.number {
                    pairs.push((self.term()?, self.term()?));
                }
                if s.op == Op::OrderedInst {
                    let mut args = vec![i];
                    for (var, value) in pairs {
                        args.extend([var, value]);
                    }
                    self.p.inst_as_given(&args)
                } else {
                    self.p.inst(i, &pairs)
                }
            }
            Op::InstType => {
                let i = self.proof(Goal::Any)?;
                let mut pairs = vec![];
                for _ in 0..s.number {
                    pairs.push((self.ty()?, self.ty()?));
                }
                self.p.inst_type(i, &pairs)
            }

            Op::Sym => {
                let goal = match goal {
                    Goal::Left(t) => Goal::Right(t),
                    Goal::Right(t) => Goal::Left(t),
                    Goal::Whole(t) => {
                        let (l, r) = sides(&self.p, t)?;
                        Goal::Whole(self.p.eq(r, l))
                    }
                    g => g,
                };
                let i = self.proof(goal)?;
                sym(&mut self.p, i)
            }
            Op::Cut => {
                let a = self.proof(Goal::Any)?;
                let b = self.proof_under(self.p.concl(a), goal)?;
                cut(&mut self.p, a, b)
            }
            Op::CutBack => {
                let b = self.proof(goal)?;
                let n = self.hypothesis_number()?;
                let h = order::nth(&self.p, self.p.hyps_id(b), n).ok_or("there is no hypothesis with this number")?;
                let a = self.proof(Goal::statement(&self.p, h))?;
                cut(&mut self.p, a, b)
            }
            Op::Conv => self.conv(goal),
            Op::MpAll => {
                let mp = self.mp()?;
                let mut i = self.proof(Goal::Any)?;
                for _ in 0..s.number {
                    let (a, _) = mp.split(&self.p, self.p.concl(i))?;
                    let x = self.proof(Goal::Whole(a))?;
                    i = mp.apply(&mut self.p, i, x)?;
                }
                Ok(i)
            }
            Op::Mp | Op::MpGoal => {
                let mp = self.mp()?;
                let x = self.proof(Goal::Any)?;
                let a = self.p.concl(x);
                let goal = match goal {
                    Goal::Whole(t) if s.op == Op::MpGoal => Goal::Whole(mp.implication(&mut self.p, a, t)?),
                    _ => Goal::Any,
                };
                let i = self.proof(goal)?;
                mp.apply(&mut self.p, i, x)
            }

            Op::Enter => self.enter(goal),
            Op::Find => {
                let u = self.table.find(&mut self.p, goal).ok_or("no rule in the table fits the goal")?;
                self.use_lemma(u, goal)
            }
            _ => Err("a proof is expected".into()),
        }
    }

    fn eq_mp(&mut self, forward: bool, goal: Goal) -> Result<Thm> {
        let (e, th) = match goal {
            Goal::Whole(t) if forward => {
                let e = self.proof(Goal::Right(t))?;
                let (l, _) = sides(&self.p, self.p.concl(e))?;
                (e, self.proof(Goal::Whole(l))?)
            }
            Goal::Whole(t) => {
                let th = self.proof(Goal::Any)?;
                let l = self.p.concl(th);
                let eq = equation(&mut self.p, l, t)?;
                (self.proof(Goal::Whole(eq))?, th)
            }
            _ if forward => {
                let th = self.proof(Goal::Any)?;
                (self.proof(Goal::Left(self.p.concl(th)))?, th)
            }
            _ => {
                let e = self.proof(Goal::Any)?;
                let (l, _) = sides(&self.p, self.p.concl(e))?;
                (e, self.proof(Goal::Whole(l))?)
            }
        };
        self.p.eq_mp(e, th)
    }

    /// From c: a = b, t: a = r and d: r = s conclude b = s.
    fn conv(&mut self, goal: Goal) -> Result<Thm> {
        if let Goal::Right(_) = goal {
            let d = self.proof(goal)?;
            let (r, _) = sides(&self.p, self.p.concl(d))?;
            let t = self.proof(Goal::Right(r))?;
            let (a, _) = sides(&self.p, self.p.concl(t))?;
            let c = self.proof(Goal::Left(a))?;
            return conv(&mut self.p, c, t, d);
        }
        let (first, right) = match goal {
            Goal::Left(b) => (Goal::Right(b), None),
            Goal::Whole(t) => {
                let (b, s) = sides(&self.p, t)?;
                (Goal::Right(b), Some(s))
            }
            _ => (Goal::Any, None),
        };
        let c = self.proof(first)?;
        let (a, _) = sides(&self.p, self.p.concl(c))?;
        let t = self.proof(Goal::Left(a))?;
        let (_, r) = sides(&self.p, self.p.concl(t))?;
        let last = match right {
            Some(s) => Goal::Whole(equation(&mut self.p, r, s)?),
            None => Goal::Left(r),
        };
        let d = self.proof(last)?;
        conv(&mut self.p, c, t, d)
    }

    fn hypothesis_number(&mut self) -> Result<usize> {
        let s = self.input.next()?;
        match s.op {
            Op::Assumption => Ok(s.number as usize),
            Op::Argument => self.argument(Self::hypothesis_number),
            _ => Err("the number of a hypothesis is expected".into()),
        }
    }

    // ---- theorems as rules ----

    /// `;` and the rule after it.
    fn enter(&mut self, goal: Goal) -> Result<Thm> {
        let s = self.input.next()?;
        match (s.op, s.op.family()) {
            (Op::Argument, _) => self.argument(|r| r.enter(goal)),
            (_, Some(family)) => self.use_theorem(family, s.number, goal, true),
            _ => Err("the use of a theorem as a rule is expected".into()),
        }
    }

    /// The theorem to be used as a rule; true if it has a number, so that it
    /// is likely to be used again.
    fn lemma(&mut self) -> Result<(Thm, bool)> {
        let s = self.input.next()?;
        match s.op {
            Op::Argument => self.argument(Self::lemma),
            _ => Ok((self.proof_from(s, Goal::Any)?, matches!(s.op, Op::Thm | Op::ThmBack | Op::Save))),
        }
    }

    fn use_theorem(&mut self, family: Family, premises: u32, goal: Goal, enter: bool) -> Result<Thm> {
        let (lemma, numbered) = self.lemma()?;
        let u = Use { family, premises, lemma };
        if enter {
            self.table.enter(&mut self.p, u, goal);
        }
        let r = self.use_lemma(u, goal)?;
        if !numbered {
            self.table.forget(lemma);
        }
        Ok(r)
    }

    fn use_lemma(&mut self, u: Use, goal: Goal) -> Result<Thm> {
        let l = self.table.lemma(&mut self.p, u.lemma);
        let plan = l.plan(&mut self.p, self.table.implies, u.family, u.premises, goal.mode());
        let plan = plan.ok_or("the theorem does not have so many premises")?;
        let mut values = l.no_values();
        if let Goal::Left(t) | Goal::Right(t) | Goal::Whole(t) = goal {
            plan.goal.run(&self.p, t, &mut values)?;
        }
        for &v in &plan.terms_before {
            values[v as usize] = self.value(&l, v)?;
        }
        let hyps = if u.family.hyps { l.hyps.len() } else { 0 };
        let mut premises = vec![None; u.premises as usize];
        for q in &plan.premises {
            let goal = q.goal(&mut self.p, &l, &values);
            let s = self.input.next()?;
            let (statement, th) = self.premise(s, goal, q.index < hyps)?;
            q.matcher.run(&self.p, statement, &mut values)?;
            premises[q.index] = th;
        }
        for &v in &plan.terms_after {
            values[v as usize] = self.value(&l, v)?;
        }
        self.instance(&l, u, &values, premises)
    }

    /// A term for variable `v` of a lemma.
    fn value(&mut self, l: &Lemma, v: u32) -> Result<Tm> {
        let t = self.term()?;
        if self.p.type_of(t) != self.p.type_of(l.vars[v as usize]) {
            return Err("a term for a variable of the theorem has another type".into());
        }
        Ok(t)
    }

    /// A premise: its statement, and its proof unless it is a hypothesis
    /// that stays, written `u`.
    fn premise(&mut self, s: Symbol, goal: Goal, hypothesis: bool) -> Result<(Tm, Option<Thm>)> {
        match s.op {
            Op::Argument => self.argument(|r| {
                let s = r.input.next()?;
                r.premise(s, goal, hypothesis)
            }),
            Op::Assume if hypothesis => match goal {
                Goal::Whole(t) | Goal::Form(t) => Ok((t, None)),
                _ => Ok((self.term()?, None)),
            },
            _ => {
                let i = self.proof_from(s, goal)?;
                Ok((self.p.concl(i), Some(i)))
            }
        }
    }

    /// Instantiates a lemma and discharges its premises.
    fn instance(&mut self, l: &Lemma, u: Use, values: &[Tm], mut premises: Vec<Option<Thm>>) -> Result<Thm> {
        let hyps = if u.family.hyps { l.hyps.len() } else { 0 };
        let antecedents = u.premises as usize - hyps - u.family.equation as usize;
        let open = self.open_antecedents(l, antecedents)?;
        let mut i = self.p.inst(open, &l.substitution(values))?;
        let last = if u.family.equation { premises.pop().flatten() } else { None };
        for &a in premises.iter().flatten() {
            i = cut(&mut self.p, a, i)?;
        }
        match last {
            Some(a) => self.p.eq_mp(i, a),
            None => Ok(i),
        }
    }

    /// The lemma with its first `n` antecedents as hypotheses. Proved once.
    fn open_antecedents(&mut self, l: &Lemma, n: usize) -> Result<Thm> {
        if n == 0 {
            return Ok(l.thm);
        }
        if let Some(i) = l.opened(n) {
            return Ok(i);
        }
        let mp = self.mp()?;
        let mut i = l.thm;
        for _ in 0..n {
            let (a, _) = mp.split(&self.p, self.p.concl(i))?;
            let a = self.p.assume(a)?;
            i = mp.apply(&mut self.p, i, a)?;
        }
        l.set_opened(n, i);
        Ok(i)
    }
}
