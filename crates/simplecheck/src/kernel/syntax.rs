//! Typed syntax shared by both readers. Equal nodes have equal indices.

use super::{Name, Proof, Result, Tm, Ty};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

pub(super) struct Pool<T> {
    rows: Vec<T>,
    indices: HashMap<T, u32>,
}

impl<T: Clone + Eq + Hash> Pool<T> {
    pub fn new() -> Self {
        Self { rows: vec![], indices: HashMap::new() }
    }

    pub fn get(&self, id: u32) -> &T {
        &self.rows[id as usize]
    }

    pub fn intern(&mut self, value: T) -> u32 {
        *self.indices.entry(value).or_insert_with_key(|value| {
            let id = self.rows.len().try_into().expect("syntax table capacity");
            self.rows.push(value.clone());
            id
        })
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Type {
    Var(Name),
    App(Name, Vec<Ty>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Term {
    Const { name: Name, ty: Ty },
    Var { name: Name, ty: Ty },
    App { fun: Tm, arg: Tm },
    Abs { var: Tm, body: Tm },
    // Normal forms used for alpha-comparison and compact hypothesis goals.
    Bound { index: u32, ty: Ty },
    Lam { ty: Ty, body: Tm },
}

impl Proof {
    pub(crate) fn name(&mut self, text: &str) -> Name {
        self.names.intern(text.into())
    }

    pub(super) fn name_str(&self, name: Name) -> &str {
        self.names.get(name)
    }

    pub(crate) fn type_var(&mut self, name: Name) -> Ty {
        self.types.intern(Type::Var(name))
    }

    pub(super) fn type_app(&mut self, name: Name, args: Vec<Ty>) -> Ty {
        self.types.intern(Type::App(name, args))
    }

    pub(crate) fn type_operator(&mut self, name: Name, args: Vec<Ty>) -> Result<Ty> {
        if self.operators.get(&name) != Some(&args.len()) {
            return Err("unknown type operator or wrong arity".into());
        }
        Ok(self.type_app(name, args))
    }

    pub(super) fn fun_ty(&mut self, domain: Ty, range: Ty) -> Ty {
        self.type_app(self.fun_name, vec![domain, range])
    }

    fn function(&self, ty: Ty) -> Option<(Ty, Ty)> {
        match self.types.get(ty) {
            Type::App(name, args) if *name == self.fun_name => Some((args[0], args[1])),
            _ => None,
        }
    }

    pub(crate) fn term(&self, t: Tm) -> Term {
        self.terms.get(t).0
    }

    pub(crate) fn type_of(&self, t: Tm) -> Ty {
        self.terms.get(t).1
    }

    fn node(&mut self, node: Term, ty: Ty) -> Tm {
        let named = match node {
            Term::App { fun, arg } => self.is_named(fun) && self.is_named(arg),
            Term::Abs { body, .. } => self.is_named(body),
            Term::Lam { .. } | Term::Bound { .. } => false,
            _ => true,
        };
        self.terms.intern((node, ty, named))
    }

    pub(crate) fn var(&mut self, name: Name, ty: Ty) -> Tm {
        self.node(Term::Var { name, ty }, ty)
    }

    pub(crate) fn is_var(&self, t: Tm) -> bool {
        matches!(self.term(t), Term::Var { .. })
    }

    pub(super) fn constant_at(&mut self, name: Name, ty: Ty) -> Tm {
        self.node(Term::Const { name, ty }, ty)
    }

    pub(crate) fn constant(&mut self, name: Name, ty: Ty) -> Result<Tm> {
        let pattern = *self.constants.get(&name).ok_or("unknown constant")?;
        if !self.type_matches(pattern, ty, &mut HashMap::new()) {
            return Err("wrong constant type".into());
        }
        Ok(self.constant_at(name, ty))
    }

    fn type_matches(&self, pattern: Ty, ty: Ty, values: &mut HashMap<Ty, Ty>) -> bool {
        match (self.types.get(pattern), self.types.get(ty)) {
            (Type::Var(_), _) => *values.entry(pattern).or_insert(ty) == ty,
            (Type::App(f, a), Type::App(g, b)) => {
                f == g && a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| self.type_matches(x, y, values))
            }
            _ => false,
        }
    }

    pub(crate) fn apply(&mut self, fun: Tm, arg: Tm) -> Result<Tm> {
        if let Some((domain, range)) = self.function(self.type_of(fun)) {
            if domain == self.type_of(arg) {
                return Ok(self.node(Term::App { fun, arg }, range));
            }
        }
        Err("the types of an application do not fit".into())
    }

    pub(super) fn app(&mut self, f: Tm, x: Tm) -> Tm {
        self.apply(f, x).expect("well-typed application")
    }

    pub(crate) fn abs(&mut self, var: Tm, body: Tm) -> Tm {
        let ty = self.fun_ty(self.type_of(var), self.type_of(body));
        self.node(Term::Abs { var, body }, ty)
    }

    pub(super) fn lam(&mut self, ty: Ty, body: Tm) -> Tm {
        let fun = self.fun_ty(ty, self.type_of(body));
        self.node(Term::Lam { ty, body }, fun)
    }

    pub(crate) fn eq_const(&mut self, ty: Ty) -> Tm {
        let right = self.fun_ty(ty, self.bool_ty);
        let eq_ty = self.fun_ty(ty, right);
        self.constant_at(self.eq_name, eq_ty)
    }

    pub(crate) fn equation(&mut self, l: Tm, r: Tm) -> Result<Tm> {
        if self.type_of(l) != self.type_of(r) {
            return Err("the types of an equation do not fit".into());
        }
        Ok(self.eq(l, r))
    }

    pub(crate) fn eq(&mut self, l: Tm, r: Tm) -> Tm {
        let eq = self.eq_const(self.type_of(l));
        let left = self.app(eq, l);
        self.app(left, r)
    }

    pub(crate) fn dest_app(&self, t: Tm) -> Result<(Tm, Tm)> {
        match self.term(t) {
            Term::App { fun, arg } => Ok((fun, arg)),
            _ => Err("expected an application".into()),
        }
    }

    pub(crate) fn dest_abs(&self, t: Tm) -> Result<(Tm, Tm)> {
        match self.term(t) {
            Term::Abs { var, body } => Ok((var, body)),
            _ => Err("expected an abstraction".into()),
        }
    }

    pub(crate) fn binary(&self, t: Tm) -> Result<(Tm, Tm, Tm)> {
        let (f, r) = self.dest_app(t)?;
        let (op, l) = self.dest_app(f)?;
        Ok((op, l, r))
    }

    pub(crate) fn dest_eq(&self, t: Tm) -> Option<(Tm, Tm)> {
        if let Term::App { fun, arg: r } = self.term(t) {
            if let Term::App { fun: op, arg: l } = self.term(fun) {
                if matches!(self.term(op), Term::Const { name, .. } if name == self.eq_name) {
                    return Some((l, r));
                }
            }
        }
        None
    }

    pub(crate) fn sides(&self, t: Tm) -> Result<(Tm, Tm)> {
        self.dest_eq(t).ok_or_else(|| "expected an equation".into())
    }

    /// Forget binder names. Normalize the body before closing over its variable.
    pub(crate) fn alpha(&mut self, t: Tm) -> Tm {
        if let Some(&form) = self.forms.get(&t) {
            return form;
        }
        let form = match self.term(t) {
            Term::App { fun, arg } => {
                let fun = self.alpha(fun);
                let arg = self.alpha(arg);
                self.app(fun, arg)
            }
            Term::Abs { var, body } => {
                let body = self.alpha(body);
                let body = self.close(var, body, 0, &mut HashMap::new());
                self.lam(self.type_of(var), body)
            }
            _ => t,
        };
        self.forms.insert(t, form);
        self.forms.insert(form, form);
        form
    }

    fn close(&mut self, var: Tm, t: Tm, depth: u32, memo: &mut HashMap<(Tm, u32), Tm>) -> Tm {
        if let Some(&result) = memo.get(&(t, depth)) {
            return result;
        }
        let result = match self.term(t) {
            Term::Var { ty, .. } if t == var => self.node(Term::Bound { index: depth, ty }, ty),
            Term::App { fun, arg } => {
                let f = self.close(var, fun, depth, memo);
                let x = self.close(var, arg, depth, memo);
                self.app(f, x)
            }
            Term::Lam { ty, body } => {
                let b = self.close(var, body, depth + 1, memo);
                self.lam(ty, b)
            }
            _ => t,
        };
        memo.insert((t, depth), result);
        result
    }

    pub(crate) fn alpha_eq(&mut self, a: Tm, b: Tm) -> bool {
        a == b || self.alpha(a) == self.alpha(b)
    }

    pub(crate) fn is_named(&self, t: Tm) -> bool {
        self.terms.get(t).2
    }

    /// Free variables of a normal form, in order of first occurrence.
    pub(crate) fn free_vars(&self, t: Tm) -> Vec<Tm> {
        let (mut vars, mut work, mut seen) = (vec![], vec![t], HashSet::new());
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.term(t) {
                Term::Var { .. } => vars.push(t),
                Term::App { fun, arg } => work.extend([arg, fun]),
                Term::Lam { body, .. } => work.push(body),
                _ => {}
            }
        }
        vars
    }

    pub(super) fn free_in(&mut self, v: Tm, t: Tm) -> bool {
        let form = self.alpha(t);
        self.free_vars(form).contains(&v)
    }

    pub(super) fn type_vars(&self, ty: Ty, vars: &mut HashSet<Ty>) {
        match self.types.get(ty) {
            Type::Var(_) => {
                vars.insert(ty);
            }
            Type::App(_, args) => args.iter().for_each(|&ty| self.type_vars(ty, vars)),
        }
    }

    pub(super) fn term_type_vars(&self, t: Tm) -> HashSet<Ty> {
        let (mut vars, mut work, mut seen) = (HashSet::new(), vec![t], HashSet::new());
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            self.type_vars(self.type_of(t), &mut vars);
            match self.term(t) {
                Term::App { fun, arg } => work.extend([arg, fun]),
                Term::Abs { var, body } => work.extend([var, body]),
                _ => {}
            }
        }
        vars
    }

    /// HOL orders hypotheses by their normal forms.
    pub(super) fn compare(&self, a: Tm, b: Tm) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        use Term::*;
        match (self.term(a), self.term(b)) {
            (Const { name: m, ty: s }, Const { name: n, ty: t }) | (Var { name: m, ty: s }, Var { name: n, ty: t }) => {
                self.name_str(m).cmp(self.name_str(n)).then_with(|| self.compare_types(s, t))
            }
            (Bound { index: i, ty: s }, Bound { index: j, ty: t }) => i.cmp(&j).then_with(|| self.compare_types(s, t)),
            (App { fun: f, arg: x }, App { fun: g, arg: y }) => self.compare(f, g).then_with(|| self.compare(x, y)),
            (Lam { ty: s, body: u }, Lam { ty: t, body: v }) => self.compare_types(s, t).then_with(|| self.compare(u, v)),
            (x, y) => {
                let rank = |t| match t {
                    Const { .. } => 0,
                    Bound { .. } => 1,
                    Var { .. } => 2,
                    App { .. } => 3,
                    Lam { .. } | Abs { .. } => 4,
                };
                rank(x).cmp(&rank(y))
            }
        }
    }

    fn compare_types(&self, a: Ty, b: Ty) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        match (self.types.get(a), self.types.get(b)) {
            (Type::Var(m), Type::Var(n)) => self.name_str(*m).cmp(self.name_str(*n)),
            (Type::Var(_), _) => Ordering::Less,
            (_, Type::Var(_)) => Ordering::Greater,
            (Type::App(m, xs), Type::App(n, ys)) => self.name_str(*m).cmp(self.name_str(*n)).then_with(|| {
                xs.iter().zip(ys).map(|(&x, &y)| self.compare_types(x, y)).find(|c| c.is_ne()).unwrap_or_else(|| xs.len().cmp(&ys.len()))
            }),
        }
    }
}
