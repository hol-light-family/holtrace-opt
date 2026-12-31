//! New inferences for old theorems.

use inspect::util::FastMap;
use inspect::{Hyps, Proof, Result, Rule, Thm, Tm};
use std::ops::{Deref, DerefMut};

/// Hypotheses and conclusion, up to bound names.
pub type Sequent = (Hyps, Tm);

/// An equation with its proof. If both sides are the same term there is
/// nothing to prove, and `thm` is None.
#[derive(Clone, Copy, Debug)]
pub struct Equation {
    pub from: Tm,
    pub to: Tm,
    pub thm: Option<Thm>,
}

impl Equation {
    pub fn same(t: Tm) -> Self {
        Equation { from: t, to: t, thm: None }
    }
}

/// A growing list of inferences behind an old proof, in the same [`Proof`].
///
/// It dereferences to the proof, for reading and for making terms. The rules
/// leave out steps without effect, and return a theorem that is there already
/// if it has the same sequent. This finds only what the same theory has made:
/// a theorem of another one may need laws that nobody else needs.
///
/// The new inferences are made for one old theorem at a time, the goal. They
/// may use old theorems, but only those before the goal: later ones may
/// depend on it. So for each new inference the number of the newest old
/// theorem below it is kept, and one that is too new for a goal is not used.
pub struct Steps<'a> {
    p: &'a mut Proof,
    /// the old proof is `0..old`
    pub old: Thm,
    goal: Thm,
    /// inferences that may still be made for the goal
    budget: u32,
    sharing: bool,
    /// the theory at work
    theory: usize,
    new: Vec<New>,
    /// new theorems by theory and sequent
    known: FastMap<(usize, Sequent), Thm>,
    /// free variables of theorems that `apply` has used
    variables: FastMap<Thm, Vec<Tm>>,
}

#[derive(Clone, Copy)]
struct New {
    /// the old theorems below this inference are smaller than this
    after: Thm,
    /// part of a law or a rule, which many goals share
    shared: bool,
}

impl Deref for Steps<'_> {
    type Target = Proof;
    fn deref(&self) -> &Proof {
        self.p
    }
}
impl DerefMut for Steps<'_> {
    fn deref_mut(&mut self) -> &mut Proof {
        self.p
    }
}

impl<'a> Steps<'a> {
    pub fn new(p: &'a mut Proof) -> Self {
        let old = p.len();
        Steps {
            p,
            old,
            goal: Thm::MAX,
            budget: u32::MAX,
            sharing: false,
            theory: 0,
            new: vec![],
            known: FastMap::default(),
            variables: FastMap::default(),
        }
    }

    /// From now on inferences are made for the theory with this number.
    pub fn set_theory(&mut self, number: usize) {
        self.theory = number;
    }

    /// From now on inferences are made for the old theorem `goal`, at most
    /// `budget` of them. More, or the use of a theorem that is too new, are
    /// errors.
    pub fn start(&mut self, goal: Thm, budget: u32) {
        (self.goal, self.budget) = (goal, budget);
    }

    /// The old theorem that is being proved again.
    pub fn goal(&self) -> Thm {
        self.goal
    }

    /// Is the budget used up?
    pub fn exhausted(&self) -> bool {
        self.budget == 0
    }

    /// Can `new` stand for the old theorem `i`? It must depend on older
    /// theorems only, have the same conclusion up to bound names, and no
    /// other hypotheses.
    pub fn proves(&mut self, new: Thm, i: Thm) -> bool {
        let ((h, c), (g, d)) = (self.sequent(i), self.sequent(new));
        self.after(new) <= i && c == d && self.hyps_subset(g, h)
    }

    /// Whether the next inferences belong to a law or a rule. They do not
    /// count for the budget. Returns the previous value.
    pub fn set_sharing(&mut self, on: bool) -> bool {
        std::mem::replace(&mut self.sharing, on)
    }

    /// Is the inference a part of a law or a rule?
    pub fn is_shared(&self, i: Thm) -> bool {
        i >= self.old && self.new[(i - self.old) as usize].shared
    }

    /// The old theorems on which `i` depends are smaller than this.
    pub(super) fn after(&self, i: Thm) -> Thm {
        if i < self.old {
            i + 1
        } else {
            self.new[(i - self.old) as usize].after
        }
    }

    // ---- rules ----

    pub fn infer(&mut self, rule: Rule, args: &[u32]) -> Result<Thm> {
        self.infer_after(rule, args, 0)
    }

    /// As `infer`, for terms and types whose definitions are all smaller than
    /// `after`. Only laws bring in constants that the goal does not mention.
    pub fn infer_after(&mut self, rule: Rule, args: &[u32], after: Thm) -> Result<Thm> {
        let next = self.p.len();
        let mut sequent = None;
        let i = self.p.infer_new(rule, args, |_, s| {
            sequent = Some(s);
            self.known.get(&(self.theory, s)).copied().filter(|&j| self.new[(j - self.old) as usize].after <= self.goal)
        })?;
        if i < next {
            return Ok(i);
        }
        let after = self.p.premises(i).iter().map(|&j| self.after(j)).fold(after, Thm::max);
        self.new.push(New { after, shared: self.sharing });
        if after > self.goal {
            return Err("a law needs a definition that comes later".into());
        }
        if let Some(s) = sequent {
            self.known.insert((self.theory, s), i);
        }
        if !self.sharing {
            self.budget = self.budget.saturating_sub(1);
            if self.exhausted() {
                return Err("longer than the old proof".into());
            }
        }
        Ok(i)
    }

    pub fn refl(&mut self, t: Tm) -> Result<Thm> {
        self.infer(Rule::Refl, &[t])
    }

    /// `th` as an equation.
    pub fn equation(&self, th: Thm) -> Result<Equation> {
        let (from, to) = self.dest_eq(self.concl(th)).ok_or("not an equation")?;
        Ok(Equation { from, to, thm: Some(th) })
    }

    /// The assumption `from = to`.
    pub fn assume_eq(&mut self, from: Tm, to: Tm) -> Result<Equation> {
        let t = self.eq(from, to);
        let th = self.infer(Rule::Assume, &[t])?;
        self.equation(th)
    }

    /// From a = b and b = c: a = c.
    pub fn trans(&mut self, a: Equation, b: Equation) -> Result<Equation> {
        let thm = match (a.thm, b.thm) {
            (Some(x), Some(y)) => Some(self.infer(Rule::Trans, &[x, y])?),
            (x, y) => x.or(y),
        };
        Ok(Equation { from: a.from, to: b.to, thm })
    }

    /// From a = b, b = c, .., y = z: a = z.
    pub fn chain(&mut self, equations: &[Equation]) -> Result<Equation> {
        let (first, rest) = equations.split_first().ok_or("no equation")?;
        rest.iter().try_fold(*first, |a, &b| self.trans(a, b))
    }

    /// From a = b: b = a.
    pub fn sym(&mut self, e: Equation) -> Result<Equation> {
        let Some(th) = e.thm else { return Ok(e) };
        // a = b gives (a = a) = (b = a)
        let ty = self.type_of(e.from);
        let eq = self.eq_const(ty);
        let (eq, a) = (self.refl(eq)?, self.refl(e.from)?);
        let th = self.infer(Rule::Comb, &[eq, th])?;
        let th = self.infer(Rule::Comb, &[th, a])?;
        let th = self.infer(Rule::EqMp, &[th, a])?;
        self.equation(th)
    }

    /// From a = b and c = d: op a c = op b d.
    pub fn binary(&mut self, op: Tm, a: Equation, c: Equation) -> Result<Equation> {
        let (f, g) = (self.app(op, a.from), self.app(op, a.to));
        let (from, to) = (self.app(f, c.from), self.app(g, c.to));
        let thm = match (a.thm, c.thm) {
            (None, None) => None,
            (None, Some(c)) => {
                let f = self.refl(f)?;
                Some(self.infer(Rule::Comb, &[f, c])?)
            }
            (Some(a), th) => {
                let op = self.refl(op)?;
                let f = self.infer(Rule::Comb, &[op, a])?;
                let c = match th {
                    Some(th) => th,
                    None => self.refl(c.from)?,
                };
                Some(self.infer(Rule::Comb, &[f, c])?)
            }
        };
        Ok(Equation { from, to, thm })
    }

    /// Uses the theorem `rule` with terms for its variables, and removes the
    /// hypotheses that the premises prove. Pairs without a term, or for other
    /// variables, are ignored, as are premises without a theorem.
    pub fn apply(&mut self, rule: Thm, pairs: &[(Tm, Option<Tm>)], premises: &[Equation]) -> Result<Equation> {
        if !self.variables.contains_key(&rule) {
            let mut v = vec![];
            let concl = self.concl(rule);
            let concl = self.alpha(concl);
            self.free_vars(concl, &mut v);
            for &h in self.hyps(self.hyps_id(rule)) {
                self.free_vars(h, &mut v);
            }
            self.variables.insert(rule, v);
        }
        let variables = &self.variables[&rule];
        let pairs: Vec<_> = pairs.iter().filter(|(v, _)| variables.contains(v)).filter_map(|&(v, t)| Some((v, t?))).collect();
        let premises: Vec<_> = premises.iter().filter_map(|e| e.thm).collect();
        let th = self.use_rule(rule, &pairs, &premises)?;
        self.equation(th)
    }

    /// Uses the theorem `rule` with terms for its variables, and removes the
    /// hypotheses that the premises prove.
    pub fn use_rule(&mut self, rule: Thm, pairs: &[(Tm, Tm)], premises: &[Thm]) -> Result<Thm> {
        let mut args = vec![rule];
        args.extend(pairs.iter().filter(|(v, t)| v != t).flat_map(|&(v, t)| [v, t]));
        let mut th = if args.len() == 1 { rule } else { self.infer(Rule::Inst, &args)? };
        for &premise in premises {
            th = self.cut(premise, th)?;
        }
        Ok(th)
    }

    /// Removes the hypothesis that `premise` proves.
    pub fn cut(&mut self, premise: Thm, th: Thm) -> Result<Thm> {
        let (_, a) = self.sequent(premise);
        if !self.hyps_contain(self.hyps_id(th), a) {
            return Ok(th);
        }
        let e = self.infer(Rule::Deduct, &[premise, th])?;
        self.infer(Rule::EqMp, &[e, premise])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use inspect::util::with_big_stack;

    #[test]
    fn a_new_proof_uses_only_older_theorems() {
        with_big_stack(|| {
            let mut p = Proof::new();
            let [x, y, z] = ["x", "y", "z"].map(|s| {
                let (name, ty) = (p.name(s), p.bool_ty);
                p.var(name, ty)
            });
            let (xy, yz) = (p.eq(x, y), p.eq(y, z));
            let (xy, yz) = (p.assume(xy).unwrap(), p.assume(yz).unwrap());
            let mut s = Steps::new(&mut p);
            let (a, b) = (s.equation(xy).unwrap(), s.equation(yz).unwrap());
            s.start(yz, 100);
            assert!(s.sym(a).is_ok());
            assert!(s.trans(a, b).is_err(), "uses the goal itself");
            assert!(s.trans(a, b).is_err(), "and also at the second attempt");
            s.start(yz + 1, 100);
            assert!(s.trans(a, b).is_ok());
            s.start(yz + 1, 1);
            assert!(s.sym(b).is_err() && s.exhausted(), "costs more than one inference");
        });
    }
}
