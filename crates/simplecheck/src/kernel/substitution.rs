//! Simultaneous substitution with capture avoidance.

use super::{Proof, Result, Term, Thm, Tm, Ty, Type};
use std::collections::{HashMap, HashSet};

impl Proof {
    pub(crate) fn inst(&mut self, th: Thm, pairs: &[(Tm, Tm)]) -> Result<Thm> {
        self.instantiate(th, pairs, false)
    }

    pub(crate) fn instantiate(&mut self, th: Thm, pairs: &[(Tm, Tm)], keep_pairs: bool) -> Result<Thm> {
        if pairs.iter().any(|&(v, t)| !self.is_var(v) || self.type_of(v) != self.type_of(t) || !self.is_named(t)) {
            return Err("INST needs variables and replacements of the same type".into());
        }
        // Later pairs for a variable can affect binder spelling in a trace's
        // ordered INST, even though the first pair determines its replacement.
        let mut seen = HashSet::new();
        let filtered;
        let pairs = if keep_pairs {
            pairs
        } else {
            filtered = pairs.iter().copied().filter(|&(v, _)| seen.insert(v)).collect::<Vec<_>>();
            &filtered
        };
        let mut memo = HashMap::new();
        let c = self.subst_in(pairs, self.concl(th), &mut memo);
        let hs = self.hyps(th).to_vec().into_iter().map(|h| self.subst_in(pairs, h, &mut memo)).collect();
        let hs = self.ordered(hs);
        Ok(self.theorem(hs, c))
    }

    /// Substitutes into a named term or a normal form. The latter takes
    /// normal forms as replacements, with free variables still named.
    pub(crate) fn subst(&mut self, pairs: &[(Tm, Tm)], t: Tm) -> Tm {
        self.subst_in(pairs, t, &mut HashMap::new())
    }

    fn subst_in(&mut self, pairs: &[(Tm, Tm)], t: Tm, memo: &mut HashMap<Tm, Tm>) -> Tm {
        if pairs.is_empty() {
            return t;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let result = match self.term(t) {
            Term::Var { .. } => pairs.iter().find(|&&(v, _)| v == t).map_or(t, |&(_, r)| r),
            Term::App { fun, arg } => {
                let f = self.subst_in(pairs, fun, memo);
                let x = self.subst_in(pairs, arg, memo);
                self.app(f, x)
            }
            Term::Lam { ty, body } => {
                let body = self.subst_in(pairs, body, memo);
                self.lam(ty, body)
            }
            Term::Abs { var, body } => {
                let inside: Vec<_> = pairs.iter().copied().filter(|&(v, _)| v != var).collect();
                let b = self.subst(&inside, body);
                if b == body {
                    t
                } else if inside.iter().any(|&(v, r)| self.free_in(var, r) && self.free_in(v, body)) {
                    let mut fresh = var;
                    while self.free_in(fresh, b) {
                        fresh = self.prime(fresh);
                    }
                    let renaming: Vec<_> = std::iter::once((var, fresh)).chain(inside).collect();
                    let b = self.subst(&renaming, body);
                    self.abs(fresh, b)
                } else {
                    self.abs(var, b)
                }
            }
            _ => t,
        };
        memo.insert(t, result);
        result
    }

    fn prime(&mut self, var: Tm) -> Tm {
        let Term::Var { name, ty } = self.term(var) else { unreachable!() };
        let text = format!("{}'", self.name_str(name));
        let name = self.name(&text);
        self.var(name, ty)
    }

    pub(crate) fn inst_type(&mut self, th: Thm, pairs: &[(Ty, Ty)]) -> Result<Thm> {
        if pairs.iter().any(|&(a, _)| !matches!(self.types.get(a), Type::Var(_))) {
            return Err("INST_TYPE needs type variables on the left".into());
        }
        if pairs.is_empty() {
            return Ok(th);
        }
        let (c, hs) = (self.concl(th), self.hyps(th).to_vec());
        let mut memo = HashMap::new();
        let mut substitute =
            |term| self.retype(pairs, term, &mut vec![], &mut memo).map_err(|_| String::from("unresolved type substitution clash"));
        let c = substitute(c)?;
        let hs = hs.into_iter().map(substitute).collect::<Result<_>>()?;
        let hs = self.ordered(hs);
        Ok(self.theorem(hs, c))
    }

    fn subst_type(&mut self, pairs: &[(Ty, Ty)], ty: Ty) -> Ty {
        match self.types.get(ty).clone() {
            Type::Var(_) => pairs.iter().find(|&&(a, _)| a == ty).map_or(ty, |&(_, y)| y),
            Type::App(op, args) => {
                let args = args.into_iter().map(|arg| self.subst_type(pairs, arg)).collect();
                self.type_app(op, args)
            }
        }
    }

    fn retype_var(&mut self, pairs: &[(Ty, Ty)], var: Tm) -> Tm {
        let Term::Var { name, ty } = self.term(var) else { unreachable!() };
        let ty = self.subst_type(pairs, ty);
        self.var(name, ty)
    }

    /// With a fixed binder environment each node has one result. A clash
    /// names the retyped binder that would capture the variable.
    fn retype(
        &mut self,
        pairs: &[(Ty, Ty)],
        t: Tm,
        binders: &mut Vec<(Tm, Tm)>,
        memo: &mut HashMap<Tm, Tm>,
    ) -> std::result::Result<Tm, Tm> {
        if let Some(&result) = memo.get(&t) {
            return Ok(result);
        }
        let result = match self.term(t) {
            Term::Var { .. } => {
                let new = self.retype_var(pairs, t);
                if binders.iter().rev().find(|&&(_, b)| b == new).is_some_and(|&(a, _)| a != t) {
                    return Err(new);
                }
                new
            }
            Term::Const { name, ty } => {
                let ty = self.subst_type(pairs, ty);
                self.constant_at(name, ty)
            }
            Term::App { fun, arg } => {
                let f = self.retype(pairs, fun, binders, memo)?;
                let x = self.retype(pairs, arg, binders, memo)?;
                self.app(f, x)
            }
            Term::Abs { var, body } => {
                let v = self.retype_var(pairs, var);
                binders.push((var, v));
                let result = self.retype(pairs, body, binders, &mut HashMap::new());
                binders.pop();
                match result {
                    Ok(b) => self.abs(v, b),
                    Err(clash) if clash == v => {
                        let form = self.alpha(body);
                        let forbidden: Vec<_> = self.free_vars(form).into_iter().map(|x| self.retype_var(pairs, x)).collect();
                        let mut fresh = v;
                        while forbidden.contains(&fresh) {
                            fresh = self.prime(fresh);
                        }
                        let Term::Var { name, .. } = self.term(fresh) else { unreachable!() };
                        let old = self.var(name, self.type_of(var));
                        let b = self.subst(&[(var, old)], body);
                        let renamed = self.abs(old, b);
                        self.retype(pairs, renamed, binders, memo)?
                    }
                    Err(clash) => return Err(clash),
                }
            }
            _ => unreachable!("type substitution takes named terms"),
        };
        memo.insert(t, result);
        Ok(result)
    }
}
