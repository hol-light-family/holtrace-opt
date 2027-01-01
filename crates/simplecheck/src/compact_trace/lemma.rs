//! Theorems as rules. Select premises and match terms during replay.

use super::derived::cut;
use super::goal::{Goal, Side};
use super::{Replay, Symbol};
use crate::kernel::{Proof, Result, Term, Thm, Tm};
use crate::records::Tables;

const FAMILY: &[u8] = b"ijkl{}[]";

#[derive(Clone, Copy)]
struct Use {
    theorem: Thm,
    tag: u8,
    count: u32,
}

/// The symbols of a rule pattern in prefix order. A free variable is
/// a wildcard, and binder types and names do not participate.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum PatternSymbol {
    Variable,
    Constant(Tm),
    Bound(u32),
    App,
    Lam,
}

fn pattern_symbols(p: &Proof, form: Tm) -> impl Iterator<Item = PatternSymbol> + '_ {
    let mut pending = vec![form];
    std::iter::from_fn(move || {
        let term = pending.pop()?;
        Some(match p.term(term) {
            Term::Var { .. } => PatternSymbol::Variable,
            Term::Const { .. } => PatternSymbol::Constant(term),
            Term::Bound { index, .. } => PatternSymbol::Bound(index),
            Term::App { fun, arg } => {
                pending.extend([arg, fun]);
                PatternSymbol::App
            }
            Term::Lam { body, .. } | Term::Abs { body, .. } => {
                pending.push(body);
                PatternSymbol::Lam
            }
        })
    })
}

pub struct Entry {
    side: Side,
    form: Tm,
    pattern: Tm,
    rule: Use,
}

type Values = Vec<(Tm, Option<Tm>)>;

fn missing(values: &Values, var: Tm) -> bool {
    values.iter().any(|&(v, t)| v == var && t.is_none())
}

/// Learn only the paths to variables that have no value yet. The kernel
/// checks the instantiated rule when its premises are discharged.
fn learn(p: &Proof, pattern: Tm, term: Tm, values: &mut Values) -> Result<()> {
    if !p.free_vars(pattern).into_iter().any(|v| missing(values, v)) {
        return Ok(());
    }
    match (p.term(pattern), p.term(term)) {
        (Term::Var { ty, .. }, _) if ty == p.type_of(term) => {
            let value = values.iter_mut().find(|(v, _)| *v == pattern).ok_or("unknown lemma variable")?;
            value.1 = Some(term);
        }
        (Term::App { fun, arg }, Term::App { fun: f, arg: x }) => {
            learn(p, fun, f, values)?;
            learn(p, arg, x, values)?;
        }
        (Term::Lam { body, .. }, Term::Lam { body: t, .. } | Term::Abs { body: t, .. }) => learn(p, body, t, values)?,
        _ => return Err("lemma pattern does not fit".into()),
    }
    Ok(())
}

/// Does this named rule pattern fit the exact goal? A repeated free
/// variable must stand for the same term on each occurrence.
fn fits(p: &Proof, pattern: Tm, term: Tm, bound: &mut Vec<Tm>, values: &mut Vec<(Tm, Tm)>) -> bool {
    match (p.term(pattern), p.term(term)) {
        (Term::Var { ty, .. }, _) if !bound.contains(&pattern) => {
            if p.type_of(term) != ty {
                return false;
            }
            match values.iter().find(|&&(v, _)| v == pattern) {
                Some(&(_, t)) => t == term,
                None => {
                    values.push((pattern, term));
                    true
                }
            }
        }
        (Term::App { fun, arg }, Term::App { fun: f, arg: x }) => fits(p, fun, f, bound, values) && fits(p, arg, x, bound, values),
        (Term::Abs { var, body }, Term::Abs { var: v, body: t }) if var == v => {
            bound.push(var);
            let equal = fits(p, body, t, bound, values);
            bound.pop();
            equal
        }
        _ => pattern == term,
    }
}

fn known(p: &mut Proof, term: Tm, values: &Values) -> bool {
    let form = p.alpha(term);
    p.free_vars(form).into_iter().all(|v| !missing(values, v))
}

fn substitution(values: &Values) -> Vec<(Tm, Tm)> {
    values.iter().filter_map(|&(v, t)| t.filter(|&t| t != v).map(|t| (v, t))).collect()
}

fn instance(p: &mut Proof, t: Tm, values: &Values) -> Tm {
    let mut pairs = substitution(values);
    if p.is_named(t) {
        p.subst(&pairs, t)
    } else {
        for (_, value) in &mut pairs {
            *value = p.alpha(*value);
        }
        p.subst(&pairs, t)
    }
}

/// The goal for a premise using the variable values found so far.
fn premise_goal(p: &mut Proof, statement: Tm, values: &Values) -> Goal {
    if known(p, statement, values) {
        let t = instance(p, statement, values);
        return Goal::statement(p, t);
    }
    if let Some((l, r)) = p.dest_eq(statement) {
        if p.is_named(l) && known(p, l, values) {
            return Goal::Left(instance(p, l, values));
        }
        if p.is_named(r) && known(p, r, values) {
            return Goal::Right(instance(p, r, values));
        }
    }
    Goal::Any
}

impl Replay {
    pub(super) fn register(&mut self, s: &mut Tables, goal: Goal) -> Result<Thm> {
        let Symbol { tag, number } = self.input.next()?;
        if tag == b'?' {
            return self.argument(|r| r.register(s, goal));
        }
        if !FAMILY.contains(&tag) {
            return Err("expected a theorem used as a rule after ;".into());
        }
        self.lemma(s, goal, tag, number, true)
    }

    pub(super) fn recall_rule(&mut self, s: &mut Tables, goal: Goal) -> Result<Thm> {
        let (side, term) = goal.key(&s.proof).ok_or("no goal for rule lookup")?;
        let rule = self
            .rules
            .iter()
            .filter(|entry| entry.side == side && fits(&s.proof, entry.pattern, term, &mut vec![], &mut vec![]))
            // Prefer the pattern with a constructor at the first
            // position where the other pattern has a wildcard.
            .max_by(|a, b| pattern_symbols(&s.proof, a.form).cmp(pattern_symbols(&s.proof, b.form)))
            .ok_or("no matching rule")?
            .rule;
        self.apply_lemma(s, goal, rule, false)
    }

    pub(super) fn lemma(&mut self, s: &mut Tables, goal: Goal, tag: u8, count: u32, register: bool) -> Result<Thm> {
        let theorem = self.proof(s, Goal::Any)?;
        self.apply_lemma(s, goal, Use { theorem, tag, count }, register)
    }

    fn apply_lemma(&mut self, s: &mut Tables, goal: Goal, rule: Use, register: bool) -> Result<Thm> {
        let hyps = s.proof.forms_of_hyps(rule.theorem);
        let mut concl = s.proof.concl(rule.theorem);
        let mut values = vec![];
        for term in std::iter::once(s.proof.alpha(concl)).chain(hyps.iter().copied()) {
            for var in s.proof.free_vars(term) {
                if !values.iter().any(|&(v, _)| v == var) {
                    values.push((var, None));
                }
            }
        }

        let mut statements = if b"ik{[".contains(&rule.tag) { hyps } else { vec![] };
        let hypotheses = statements.len();
        let equation = b"{}[]".contains(&rule.tag);
        let count = rule.count as usize;
        let antecedents = count.checked_sub(hypotheses + usize::from(equation)).ok_or("too few premises for lemma")?;
        for _ in 0..antecedents {
            let (a, b) = self.mp()?.split(&s.proof, concl)?;
            statements.push(a);
            concl = b;
        }
        if equation {
            let (a, b) = s.proof.sides(concl)?;
            statements.push(a);
            concl = b;
        }

        if register {
            let pattern = match (goal, s.proof.dest_eq(concl)) {
                (Goal::Left(_) | Goal::Whole(_), Some((l, _))) => Some((Side::Left, l)),
                (Goal::Right(_), Some((_, r))) => Some((Side::Right, r)),
                (Goal::Whole(_), None) => Some((Side::Statement, concl)),
                _ => None,
            };
            if let Some((side, pattern)) = pattern {
                let form = s.proof.alpha(pattern);
                self.rules.retain(|old| {
                    old.side != side || (old.form != form && !pattern_symbols(&s.proof, old.form).eq(pattern_symbols(&s.proof, form)))
                });
                self.rules.push(Entry { side, form, pattern, rule });
            }
        }
        let match_goal = match (goal, s.proof.dest_eq(concl)) {
            (Goal::Whole(t), _) => Some((concl, t)),
            (Goal::Left(t), Some((l, _))) => Some((l, t)),
            (Goal::Right(t), Some((_, r))) => Some((r, t)),
            _ => None,
        };
        if let Some((pattern, term)) = match_goal {
            let form = s.proof.alpha(pattern);
            learn(&s.proof, form, term, &mut values)?;
        }
        if b"kl[]".contains(&rule.tag) {
            self.read_values(s, &mut values)?;
        }

        // Read the first pending premise with a goal, or the first one if
        // none is known. New bindings may determine the next premise.
        let mut pending: Vec<_> = statements.into_iter().enumerate().collect();
        let mut proofs = vec![None; count];
        while !pending.is_empty() {
            let next = pending
                .iter()
                .enumerate()
                .find_map(|(i, &(_, statement))| {
                    let goal = premise_goal(&mut s.proof, statement, &values);
                    (goal != Goal::Any).then_some((i, goal))
                })
                .unwrap_or((0, Goal::Any));
            let (i, statement) = pending.remove(next.0);
            let (term, proof) = self.premise(s, next.1, i < hypotheses)?;
            let form = s.proof.alpha(statement);
            learn(&s.proof, form, term, &mut values)?;
            proofs[i] = proof;
        }
        self.read_values(s, &mut values)?;

        let mut th = rule.theorem;
        for _ in 0..antecedents {
            let mp = self.mp()?;
            let (premise, _) = mp.split(&s.proof, s.proof.concl(th))?;
            let assumed = s.proof.assume(premise)?;
            th = mp.apply(&mut s.proof, th, assumed)?;
        }
        th = s.proof.inst(th, &substitution(&values))?;
        let last = if equation { proofs.pop().flatten() } else { None };
        for proof in proofs.into_iter().flatten() {
            th = cut(&mut s.proof, proof, th)?;
        }
        match last {
            Some(proof) => s.proof.eq_mp(th, proof),
            None => Ok(th),
        }
    }

    fn read_values(&mut self, s: &mut Tables, values: &mut Values) -> Result<()> {
        for (var, value) in values {
            if value.is_none() {
                let term = self.term(s)?;
                if s.proof.type_of(*var) != s.proof.type_of(term) {
                    return Err("lemma variable has a value of the wrong type".into());
                }
                *value = Some(term);
            }
        }
        Ok(())
    }

    fn premise(&mut self, s: &mut Tables, goal: Goal, hypothesis: bool) -> Result<(Tm, Option<Thm>)> {
        let symbol = self.input.next()?;
        match symbol.tag {
            b'?' => self.argument(|r| r.premise(s, goal, hypothesis)),
            b'u' if hypothesis => {
                let t = match goal {
                    Goal::Whole(t) | Goal::Form(t) => t,
                    _ => self.term(s)?,
                };
                Ok((t, None))
            }
            _ => {
                let proof = self.nested(|r| r.proof_from(s, goal, symbol))?;
                Ok((s.proof.concl(proof), Some(proof)))
            }
        }
    }
}
