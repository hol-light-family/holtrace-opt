//! The HOL rules of inference and the declarations that extend the signature.

mod substitution;
mod syntax;

use std::collections::{HashMap, HashSet};
use syntax::{Pool, Type};

pub(crate) use syntax::Term;

pub(crate) type Name = u32;
pub(crate) type Ty = u32;
pub(crate) type Tm = u32;
pub type Thm = u32;
pub type Result<T> = std::result::Result<T, String>;

struct Theorem {
    hypotheses: Vec<Tm>,
    conclusion: Tm,
}

pub struct Proof {
    names: Pool<String>,
    types: Pool<Type>,
    terms: Pool<(Term, Ty, bool)>,
    forms: HashMap<Tm, Tm>,
    constants: HashMap<Name, Ty>,
    operators: HashMap<Name, usize>,
    fun_name: Name,
    eq_name: Name,
    bool_ty: Ty,
    theorems: Vec<Theorem>,
    declarations: Vec<(char, Thm)>,
}

impl Proof {
    pub(crate) fn new() -> Self {
        let mut names = Pool::new();
        let bool_name = names.intern("bool".into());
        let fun_name = names.intern("fun".into());
        let ind_name = names.intern("ind".into());
        let eq_name = names.intern("=".into());
        let select_name = names.intern("@".into());
        let mut types = Pool::new();
        let bool_ty = types.intern(Type::App(bool_name, vec![]));
        let mut proof = Self {
            names,
            types,
            terms: Pool::new(),
            forms: HashMap::new(),
            constants: HashMap::new(),
            operators: HashMap::from([(bool_name, 0), (fun_name, 2), (ind_name, 0)]),
            fun_name,
            eq_name,
            bool_ty,
            theorems: vec![],
            declarations: vec![],
        };
        let a = proof.name("A");
        let a = proof.type_var(a);
        let predicate = proof.fun_ty(a, bool_ty);
        let eq = proof.fun_ty(a, predicate);
        let select = proof.fun_ty(predicate, a);
        proof.constants.extend([(eq_name, eq), (select_name, select)]);
        proof
    }

    pub fn declarations(&self) -> &[(char, Thm)] {
        &self.declarations
    }

    pub(crate) fn concl(&self, th: Thm) -> Tm {
        self.theorems[th as usize].conclusion
    }

    pub(crate) fn hyps(&self, th: Thm) -> &[Tm] {
        &self.theorems[th as usize].hypotheses
    }

    /// Compact goals from hypotheses use their normal forms.
    pub(crate) fn forms_of_hyps(&mut self, th: Thm) -> Vec<Tm> {
        self.hyps(th).to_vec().into_iter().map(|t| self.alpha(t)).collect()
    }

    fn theorem(&mut self, hypotheses: Vec<Tm>, conclusion: Tm) -> Thm {
        let th = self.theorems.len().try_into().expect("theorem table capacity");
        self.theorems.push(Theorem { hypotheses, conclusion });
        th
    }

    fn declaration(&mut self, tag: char, conclusion: Tm) -> Thm {
        let th = self.theorem(vec![], conclusion);
        self.declarations.push((tag, th));
        th
    }

    /// Order by alpha-equivalence and keep the first spelling of each hypothesis.
    fn ordered(&mut self, hyps: Vec<Tm>) -> Vec<Tm> {
        if hyps.len() < 2 {
            return hyps;
        }
        let mut forms: Vec<_> = hyps.into_iter().map(|t| (self.alpha(t), t)).collect();
        forms.sort_by(|&(a, _), &(b, _)| self.compare(a, b));
        forms.dedup_by_key(|entry| entry.0);
        forms.into_iter().map(|(_, t)| t).collect()
    }

    fn combine(&mut self, a: Thm, b: Thm, conclusion: Tm) -> Thm {
        let hypotheses = self.ordered([self.hyps(a), self.hyps(b)].concat());
        self.theorem(hypotheses, conclusion)
    }

    pub(crate) fn refl(&mut self, t: Tm) -> Result<Thm> {
        let c = self.eq(t, t);
        Ok(self.theorem(vec![], c))
    }

    pub(crate) fn assume(&mut self, t: Tm) -> Result<Thm> {
        if self.type_of(t) != self.bool_ty {
            return Err("ASSUME requires a proposition".into());
        }
        Ok(self.theorem(vec![t], t))
    }

    pub(crate) fn beta(&mut self, t: Tm) -> Result<Thm> {
        let (fun, arg) = self.dest_app(t)?;
        let (var, body) = self.dest_abs(fun)?;
        if var != arg {
            return Err("BETA requires an application to the bound variable".into());
        }
        let c = self.eq(t, body);
        Ok(self.theorem(vec![], c))
    }

    pub(crate) fn trans(&mut self, a: Thm, b: Thm) -> Result<Thm> {
        let (l, m) = self.sides(self.concl(a))?;
        let (n, r) = self.sides(self.concl(b))?;
        if !self.alpha_eq(m, n) {
            return Err("TRANS has different middle terms".into());
        }
        let c = self.eq(l, r);
        Ok(self.combine(a, b, c))
    }

    pub(crate) fn eq_mp(&mut self, eq: Thm, th: Thm) -> Result<Thm> {
        let (l, r) = self.sides(self.concl(eq))?;
        if self.type_of(l) != self.bool_ty || !self.alpha_eq(l, self.concl(th)) {
            return Err("EQ_MP has a different left side".into());
        }
        Ok(self.combine(eq, th, r))
    }

    pub(crate) fn mk_comb(&mut self, a: Thm, b: Thm) -> Result<Thm> {
        let (f, g) = self.sides(self.concl(a))?;
        let (x, y) = self.sides(self.concl(b))?;
        let l = self.apply(f, x)?;
        let r = self.apply(g, y)?;
        let c = self.eq(l, r);
        Ok(self.combine(a, b, c))
    }

    pub(crate) fn mk_abs(&mut self, v: Tm, th: Thm) -> Result<Thm> {
        let (l, r) = self.sides(self.concl(th))?;
        let hyps = self.hyps(th).to_vec();
        if !self.is_var(v) || hyps.iter().any(|&h| self.free_in(v, h)) {
            return Err("ABS needs a variable free in none of the hypotheses".into());
        }
        let l = self.abs(v, l);
        let r = self.abs(v, r);
        let c = self.eq(l, r);
        Ok(self.theorem(hyps, c))
    }

    pub(crate) fn deduct(&mut self, a: Thm, b: Thm) -> Result<Thm> {
        let p = self.concl(a);
        let q = self.concl(b);
        let mut hyps = self.hyps(a).to_vec();
        hyps.retain(|&h| !self.alpha_eq(h, q));
        let mut other = self.hyps(b).to_vec();
        other.retain(|&h| !self.alpha_eq(h, p));
        hyps.extend(other);
        let hyps = self.ordered(hyps);
        let c = self.eq(p, q);
        Ok(self.theorem(hyps, c))
    }

    pub(crate) fn axiom(&mut self, t: Tm) -> Result<Thm> {
        if self.type_of(t) != self.bool_ty {
            return Err("an axiom must be a proposition".into());
        }
        Ok(self.declaration('X', t))
    }

    pub(crate) fn define(&mut self, term: Tm, declared_name: &str) -> Result<Thm> {
        let (l, r) = self.sides(term)?;
        let Term::Var { name, ty } = self.term(l) else { return Err("expected a variable on the left of the definition".into()) };
        if self.name_str(name) != declared_name || self.constants.contains_key(&name) {
            return Err("definition needs a fresh constant with the stated name".into());
        }
        let form = self.alpha(r);
        if !self.free_vars(form).is_empty() {
            return Err("definition uses a free variable".into());
        }
        let mut allowed = HashSet::new();
        self.type_vars(ty, &mut allowed);
        if !self.term_type_vars(r).is_subset(&allowed) {
            return Err("definition uses a type variable absent from the constant's type".into());
        }
        self.constants.insert(name, ty);
        let constant = self.constant_at(name, ty);
        let conclusion = self.eq(constant, r);
        Ok(self.declaration('C', conclusion))
    }

    pub(crate) fn type_def(&mut self, ty: Ty, pred: Tm, existence: Thm, names: &str) -> Result<(Thm, Thm)> {
        let names: Vec<_> = names.split(']').collect();
        let &["", type_name, abs_name, rep_name, ref parameters @ .., ""] = names.as_slice() else {
            return Err("wrong name fields for a type definition".into());
        };
        let (op, abs, rep) = (self.name(type_name), self.name(abs_name), self.name(rep_name));
        if abs == rep || self.constants.contains_key(&abs) || self.constants.contains_key(&rep) || self.operators.contains_key(&op) {
            return Err("type definition requires fresh names".into());
        }
        let (p, witness) = self.dest_app(self.concl(existence))?;
        if p != pred || !self.hyps(existence).is_empty() || self.type_of(witness) != ty {
            return Err("type definition needs an unconditional witness for the predicate".into());
        }
        let form = self.alpha(pred);
        if !self.free_vars(form).is_empty() {
            return Err("the type predicate uses a free variable".into());
        }
        let parameter_name = |ty| match self.types.get(ty) {
            Type::Var(n) => self.name_str(*n),
            _ => unreachable!(),
        };
        let mut vars: Vec<_> = self.term_type_vars(pred).into_iter().collect();
        vars.sort_by_key(|&ty| parameter_name(ty));
        if !vars.iter().map(|&ty| parameter_name(ty)).eq(parameters.iter().copied()) {
            return Err("expected the predicate's type variables in name order".into());
        }

        self.operators.insert(op, vars.len());
        let new_ty = self.type_app(op, vars);
        let to = self.fun_ty(ty, new_ty);
        let from = self.fun_ty(new_ty, ty);
        self.constants.extend([(abs, to), (rep, from)]);
        let abs = self.constant_at(abs, to);
        let rep = self.constant_at(rep, from);
        let a = self.name("a");
        let r = self.name("r");
        let a = self.var(a, new_ty);
        let r = self.var(r, ty);
        // abs (rep a) = a
        let ra = self.app(rep, a);
        let ara = self.app(abs, ra);
        let first = self.eq(ara, a);
        // pred r = (rep (abs r) = r)
        let ar = self.app(abs, r);
        let rar = self.app(rep, ar);
        let pr = self.app(pred, r);
        let eq = self.eq(rar, r);
        let second = self.eq(pr, eq);
        Ok((self.declaration('A', first), self.theorem(vec![], second)))
    }

    pub fn show_thm(&self, th: Thm, limit: usize) -> String {
        let mut text = String::from("[");
        for (i, &t) in self.hyps(th).iter().enumerate() {
            if i != 0 {
                text.push_str("; ");
            }
            self.show(t, &mut text, limit);
            if text.len() >= limit {
                break;
            }
        }
        text.push_str("] |- ");
        self.show(self.concl(th), &mut text, limit);
        if text.len() >= limit {
            text.push_str("...");
        }
        text
    }

    fn show(&self, term: Tm, text: &mut String, limit: usize) {
        if text.len() >= limit {
            return;
        }
        if let Some((l, r)) = self.dest_eq(term) {
            text.push('(');
            self.show(l, text, limit);
            text.push_str(" = ");
            self.show(r, text, limit);
            text.push(')');
            return;
        }
        match self.term(term) {
            Term::Const { name, .. } | Term::Var { name, .. } => text.push_str(self.name_str(name)),
            Term::App { fun, arg } => {
                text.push('(');
                self.show(fun, text, limit);
                text.push(' ');
                self.show(arg, text, limit);
                text.push(')');
            }
            Term::Abs { var, body } => {
                text.push_str("(\\");
                self.show(var, text, limit);
                text.push_str(". ");
                self.show(body, text, limit);
                text.push(')');
            }
            Term::Lam { .. } | Term::Bound { .. } => unreachable!("a printed term has names"),
        }
    }
}
