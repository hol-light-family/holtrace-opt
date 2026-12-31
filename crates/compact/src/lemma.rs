//! Theorems as rules: what the premises are, and how the values of the
//! variables are found. A wrong value makes a rule of the kernel fail or
//! prove something else, so nothing here is trusted.

use crate::format::Family;
use crate::goal::{Goal, Mode, Side};
use crate::order;
use inspect::util::{FastMap, FastSet, NONE};
use inspect::{Proof, Result, Term, Thm, Tm, Ty};
use std::cell::RefCell;
use std::rc::Rc;

/// A theorem that is used as a rule.
pub struct Lemma {
    pub thm: Thm,
    /// its free variables in the order in which they occur first, in the
    /// conclusion and then in the hypotheses
    pub vars: Vec<Tm>,
    index: FastMap<Tm, u32>,
    /// its hypotheses in HOL Light's order, nameless
    pub hyps: Vec<Tm>,
    plans: RefCell<Vec<(Key, Rc<Plan>)>>,
    /// versions of the theorem with the first n antecedents as hypotheses
    opened: RefCell<Vec<(usize, Thm)>>,
}

type Key = (Family, u32, Mode);

/// How to use a lemma for one kind of goal. Computed once.
pub struct Plan {
    /// finds variables in the known part of the goal
    pub goal: Matcher,
    /// the part of the conclusion that a goal is compared with
    pub pattern: Option<(Side, Tm)>,
    /// variables that are written as terms before and after the premises
    pub terms_before: Vec<u32>,
    pub terms_after: Vec<u32>,
    pub premises: Vec<Premise>,
}

/// A premise; [`Plan::premises`] has them in the order in which they are read.
pub struct Premise {
    /// the hypotheses come first, then the antecedents, then the left side
    /// of the equation
    pub index: usize,
    /// what is known of it when it is read, and this part
    pub mode: Mode,
    part: Tm,
    /// the variables of the part
    vars: Vec<u32>,
    /// finds the variables that this premise determines
    pub matcher: Matcher,
}

/// Values for the variables of a lemma, NONE if not known yet.
pub type Values = Vec<Tm>;

/// A pattern that visits only the paths to variables which are not known.
#[derive(Default)]
pub struct Matcher {
    steps: Vec<Step>,
    /// the variables it finds
    pub finds: Vec<u32>,
}

/// Steps refer to earlier ones; the last one is the root.
enum Step {
    Take { var: u32, ty: Ty },
    App { fun: Option<u32>, arg: Option<u32> },
    Under { body: u32 },
}

impl Matcher {
    /// Records what the variables stand for in `t`.
    pub fn run(&self, p: &Proof, t: Tm, values: &mut Values) -> Result<()> {
        match self.steps.last() {
            Some(s) => self.step(p, s, t, values),
            None => Ok(()),
        }
    }
    fn step(&self, p: &Proof, s: &Step, t: Tm, values: &mut Values) -> Result<()> {
        let below = |i: u32, t: Tm, values: &mut Values| self.step(p, &self.steps[i as usize], t, values);
        match (s, p.term(t)) {
            (&Step::Take { var, ty }, _) if p.type_of(t) == ty => values[var as usize] = t,
            (&Step::App { fun, arg }, Term::App { fun: f, arg: x }) => {
                if let Some(i) = fun {
                    below(i, f, values)?;
                }
                if let Some(i) = arg {
                    below(i, x, values)?;
                }
            }
            (&Step::Under { body }, Term::Abs { body: b, .. } | Term::Lam { body: b, .. }) => below(body, b, values)?,
            _ => return Err("a goal or premise does not fit the rule".into()),
        }
        Ok(())
    }
}

/// `op a b` for the constant term `op`.
pub fn dest_binary(p: &Proof, op: Option<Tm>, t: Tm) -> Option<(Tm, Tm)> {
    let Term::App { fun, arg: b } = p.term(t) else { return None };
    let Term::App { fun: f, arg: a } = p.term(fun) else { return None };
    (Some(f) == op).then_some((a, b))
}

/// A premise while a plan is made.
struct Pending {
    index: usize,
    statement: Tm,
    form: Tm,
    vars: Vec<u32>,
    /// the sides of an equation with their variables
    sides: Option<[(Tm, Vec<u32>); 2]>,
}

impl Lemma {
    pub fn new(p: &mut Proof, thm: Thm) -> Lemma {
        let hyps = order::sorted(p, p.hyps_id(thm));
        let form = p.alpha(p.concl(thm));
        let mut vars = vec![];
        let mut index = FastMap::default();
        for t in std::iter::once(form).chain(hyps.iter().copied()) {
            let mut free = vec![];
            p.free_vars(t, &mut free);
            for v in free {
                index.entry(v).or_insert_with(|| {
                    vars.push(v);
                    vars.len() as u32 - 1
                });
            }
        }
        Lemma { thm, vars, index, hyps, plans: RefCell::default(), opened: RefCell::default() }
    }

    pub fn opened(&self, n: usize) -> Option<Thm> {
        self.opened.borrow().iter().find(|x| x.0 == n).map(|x| x.1)
    }
    pub fn set_opened(&self, n: usize, i: Thm) {
        self.opened.borrow_mut().push((n, i));
    }

    pub fn no_values(&self) -> Values {
        vec![NONE; self.vars.len()]
    }

    /// The pairs of INST for these values.
    pub fn substitution(&self, values: &[Tm]) -> Vec<(Tm, Tm)> {
        self.vars.iter().copied().zip(values.iter().copied()).filter(|&(v, t)| t != NONE && t != v).collect()
    }

    fn vars_of(&self, p: &Proof, form: Tm) -> Vec<u32> {
        let mut free = vec![];
        p.free_vars(form, &mut free);
        let mut v: Vec<u32> = free.iter().filter_map(|v| self.index.get(v).copied()).collect();
        v.sort_unstable();
        v
    }

    fn matcher(&self, p: &Proof, form: Tm, known: &mut [bool]) -> Matcher {
        let mut m = Matcher::default();
        self.compile(p, form, known, &mut m, &mut FastSet::default());
        m
    }

    /// The step for the nameless term `t`; None if there is nothing to find.
    fn compile(&self, p: &Proof, t: Tm, known: &mut [bool], m: &mut Matcher, seen: &mut FastSet<Tm>) -> Option<u32> {
        if !p.has_vars(t) {
            return None;
        }
        let step = match p.term(t) {
            Term::Var { ty, .. } => {
                let var = *self.index.get(&t)?;
                if std::mem::replace(&mut known[var as usize], true) {
                    return None;
                }
                m.finds.push(var);
                Step::Take { var, ty }
            }
            Term::App { fun, arg } => {
                if !seen.insert(t) {
                    return None;
                }
                let fun = self.compile(p, fun, known, m, seen);
                let arg = self.compile(p, arg, known, m, seen);
                if fun.is_none() && arg.is_none() {
                    return None;
                }
                Step::App { fun, arg }
            }
            Term::Lam { body, .. } => Step::Under { body: self.compile(p, body, known, m, seen)? },
            _ => return None,
        };
        m.steps.push(step);
        Some(m.steps.len() as u32 - 1)
    }

    /// Is `t` an instance of `pattern`, a part of the conclusion? With the
    /// same bound names, because an instance has those of the lemma.
    pub fn fits(&self, p: &Proof, pattern: Tm, t: Tm) -> bool {
        self.fits_under(p, pattern, t, &mut vec![], &mut self.no_values())
    }

    fn fits_under(&self, p: &Proof, pattern: Tm, t: Tm, bound: &mut Vec<Tm>, values: &mut Values) -> bool {
        if !p.has_vars(pattern) {
            return pattern == t;
        }
        match (p.term(pattern), p.term(t)) {
            (Term::Var { ty, .. }, _) => match self.index.get(&pattern) {
                Some(&i) if !bound.contains(&pattern) => {
                    let value = &mut values[i as usize];
                    if *value == NONE {
                        *value = t;
                    }
                    *value == t && p.type_of(t) == ty
                }
                _ => pattern == t,
            },
            (Term::App { fun: f, arg: x }, Term::App { fun: g, arg: y }) => {
                self.fits_under(p, f, g, bound, values) && self.fits_under(p, x, y, bound, values)
            }
            (Term::Abs { var: v, body: b }, Term::Abs { var: w, body: c }) => {
                bound.push(v);
                let r = v == w && self.fits_under(p, b, c, bound, values);
                bound.pop();
                r
            }
            _ => false,
        }
    }

    /// The plan for a use with this number of premises; None if the theorem
    /// does not have so many.
    pub fn plan(&self, p: &mut Proof, implies: Option<Tm>, family: Family, premises: u32, mode: Mode) -> Option<Rc<Plan>> {
        let key = (family, premises, mode);
        if let Some(x) = self.plans.borrow().iter().find(|x| x.0 == key) {
            return Some(x.1.clone());
        }
        let plan = Rc::new(self.make_plan(p, implies, family, premises, mode)?);
        self.plans.borrow_mut().push((key, plan.clone()));
        Some(plan)
    }

    fn make_plan(&self, p: &mut Proof, implies: Option<Tm>, family: Family, premises: u32, mode: Mode) -> Option<Plan> {
        // take the theorem apart
        let mut statements = if family.hyps { self.hyps.clone() } else { vec![] };
        let antecedents = (premises as usize).checked_sub(statements.len() + family.equation as usize)?;
        let mut concl = p.concl(self.thm);
        for _ in 0..antecedents {
            let (a, b) = dest_binary(p, implies, concl)?;
            statements.push(a);
            concl = b;
        }
        if family.equation {
            let (a, b) = p.dest_eq(concl)?;
            statements.push(a);
            concl = b;
        }

        // what the goal tells
        let mut known = vec![false; self.vars.len()];
        let sides = p.dest_eq(concl);
        let part = match (mode, sides) {
            (Mode::Whole, _) => Some(concl),
            (Mode::Left, Some((l, _))) => Some(l),
            (Mode::Right, Some((_, r))) => Some(r),
            _ => None,
        };
        let goal = match part {
            Some(t) => {
                let t = p.alpha(t);
                self.matcher(p, t, &mut known)
            }
            None => Matcher::default(),
        };
        let pattern = match (mode, sides) {
            (Mode::Right, Some((_, r))) => Some((Side::Right, r)),
            (Mode::Left | Mode::Whole, Some((l, _))) => Some((Side::Left, l)),
            (Mode::Whole, None) => Some((Side::Statement, concl)),
            _ => None,
        };
        let mut terms_before = vec![];
        if family.terms_first {
            terms_before = unknown(&known);
            known.fill(true);
        }

        // the order of the premises
        let mut pending = vec![];
        for (index, statement) in statements.into_iter().enumerate() {
            let form = p.alpha(statement);
            let vars = self.vars_of(p, form);
            let sides = p.dest_eq(statement).map(|(l, r)| {
                [l, r].map(|t| {
                    let form = p.alpha(t);
                    (t, self.vars_of(p, form))
                })
            });
            pending.push(Pending { index, statement, form, vars, sides });
        }
        let mut ordered = vec![];
        while !pending.is_empty() {
            let next = pending.iter().position(|q| q.mode(p, &known) != Mode::Any).unwrap_or(0);
            let q = pending.remove(next);
            let mode = q.mode(p, &known);
            let matcher = self.matcher(p, q.form, &mut known);
            let (part, vars) = match (mode, q.sides) {
                (Mode::Left, Some([l, _])) => l,
                (Mode::Right, Some([_, r])) => r,
                (Mode::Any, _) => (q.statement, vec![]),
                _ => (q.statement, q.vars),
            };
            ordered.push(Premise { index: q.index, mode, part, vars, matcher });
        }
        Some(Plan { goal, pattern, terms_before, terms_after: unknown(&known), premises: ordered })
    }
}

fn unknown(known: &[bool]) -> Vec<u32> {
    (0..known.len() as u32).filter(|&i| !known[i as usize]).collect()
}

impl Pending {
    /// What is known of this premise if these variables are known. A side of
    /// a hypothesis with bound variables is no exact goal.
    fn mode(&self, p: &Proof, known: &[bool]) -> Mode {
        let all = |vars: &[u32]| vars.iter().all(|&i| known[i as usize]);
        if all(&self.vars) {
            return if p.is_named(self.statement) { Mode::Whole } else { Mode::Form };
        }
        match &self.sides {
            Some([(l, v), _]) if all(v) && p.is_named(*l) => Mode::Left,
            Some([_, (r, v)]) if all(v) && p.is_named(*r) => Mode::Right,
            _ => Mode::Any,
        }
    }
}

impl Premise {
    /// What is known of the premise for these values.
    pub fn goal(&self, p: &mut Proof, l: &Lemma, values: &[Tm]) -> Goal {
        let mut th: Vec<(Tm, Tm)> = self.vars.iter().map(|&i| (l.vars[i as usize], values[i as usize])).filter(|&(v, t)| v != t).collect();
        match self.mode {
            Mode::Any => Goal::Any,
            Mode::Left => Goal::Left(p.subst(&th, self.part)),
            Mode::Right => Goal::Right(p.subst(&th, self.part)),
            Mode::Whole => Goal::Whole(p.subst(&th, self.part)),
            Mode::Form => {
                for x in &mut th {
                    x.1 = p.alpha(x.1);
                }
                Goal::Form(p.subst_nameless(&th, self.part))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn premises_are_read_in_the_order_in_which_they_become_known() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let bb = p.fun_ty(b, b);
        let mut var = |s: &str, ty| {
            let n = p.name(s);
            p.var(n, ty)
        };
        let (x, y, f, c) = (var("x", b), var("y", b), var("f", bb), var("c", b));
        let (fx, fy) = (p.app(f, x), p.app(f, y));
        let xy = p.eq(x, y);
        let goal = p.eq(fx, c);
        let (a, i, j) = (p.assume(goal).unwrap(), p.assume(xy).unwrap(), p.assume(fy).unwrap());
        // add the other hypotheses by cuts with trivial equations
        let mut th = a;
        for h in [i, j] {
            let e = p.deduct(h, th).unwrap();
            let e2 = p.eq_mp(e, h).unwrap();
            th = e2;
        }
        let l = Lemma::new(&mut p, th);
        assert_eq!(l.hyps.len(), 3);
        assert_eq!(l.vars, [f, x, c, y]);
        let family = Family { hyps: true, equation: false, terms_first: false };
        let plan = l.plan(&mut p, None, family, 3, Mode::Left).unwrap();
        // The hypotheses are f y, x = y, f x = c in HOL Light's order. The goal
        // tells f x; so x = .. is known on the left, and it gives y.
        let modes: Vec<(usize, Mode)> = plan.premises.iter().map(|q| (q.index, q.mode)).collect();
        assert_eq!(modes, [(1, Mode::Left), (0, Mode::Whole), (2, Mode::Left)]);
        assert!(plan.terms_before.is_empty() && plan.terms_after.is_empty());
        assert_eq!(plan.pattern, Some((Side::Left, fx)));
        let mut values = l.no_values();
        plan.goal.run(&p, fy, &mut values).unwrap();
        assert_eq!(values, [f, y, NONE, NONE]);
        assert!(plan.goal.run(&p, x, &mut values).is_err());
        let g = plan.premises[0].goal(&mut p, &l, &values);
        assert_eq!(g, Goal::Left(y));
        // too few premises
        assert!(l.plan(&mut p, None, family, 2, Mode::Left).is_none());
        // nothing is known: the terms come first
        let family = Family { hyps: false, equation: false, terms_first: true };
        let plan = l.plan(&mut p, None, family, 0, Mode::Any).unwrap();
        assert_eq!(plan.terms_before, [0, 1, 2, 3]);
        assert!(l.fits(&p, fx, fy));
        assert!(!l.fits(&p, xy, fy));
    }
}
