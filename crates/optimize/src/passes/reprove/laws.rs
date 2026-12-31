//! The laws that new proofs start from.

use super::steps::Steps;
use crate::trace::read::read;
use inspect::util::FastMap;
use inspect::{Proof, Result, Rule, Term, Thm, Tm, Ty, Type};
use std::cell::RefCell;
use std::rc::Rc;

/// The recorded proofs of the laws. `laws.ml` says how to make them.
const RECORDED: &[u8] = include_bytes!("laws.50");

/// The laws, as a proof of their own from which they can be copied. Only laws
/// that are used get copied, and each one once: a clone knows the same copies.
///
/// A copy never adds an axiom or a definition: the target must have the
/// same one, else the law is not available. So a pass that uses laws makes
/// no new assumptions, and a proof without real numbers gets no laws about
/// them.
#[derive(Clone)]
pub struct Laws(Rc<RefCell<Copies>>);

struct Copies {
    from: Proof,
    named: FastMap<String, Thm>,
    /// what has been copied; None if it is not available
    types: FastMap<Ty, Option<Copied>>,
    terms: FastMap<Tm, Option<Copied>>,
    thms: FastMap<Thm, Option<Thm>>,
    /// the axioms and definitions of the target by conclusion
    given: FastMap<(Rule, Tm), Thm>,
}

/// A type or a term of the target.
#[derive(Clone, Copy)]
struct Copied {
    id: u32,
    /// the definitions it needs are smaller than this
    after: Thm,
}

impl Laws {
    pub fn new(s: &mut Steps) -> Result<Laws> {
        let (from, outline) = read(RECORDED)?;
        let named = outline.named.into_iter().map(|(i, s)| (s, i)).collect();
        let mut given = FastMap::default();
        for i in (0..s.old).filter(|&i| is_given(s.rule(i))).collect::<Vec<_>>() {
            let concl = s.concl(i);
            given.entry((s.rule(i), s.alpha(concl))).or_insert(i);
        }
        let (types, terms, thms) = Default::default();
        Ok(Laws(Rc::new(RefCell::new(Copies { from, named, types, terms, thms, given }))))
    }

    /// The law with this name, as a theorem of the target.
    pub fn get(&self, s: &mut Steps, name: &str) -> Result<Thm> {
        let mut copies = self.0.borrow_mut();
        let i = copies.find(name)?;
        copies.thm(s, i).ok_or_else(|| format!("the law {name} does not hold here").into())
    }

    /// What this law says, as a term of the target. This makes no inferences.
    pub fn statement(&self, s: &mut Steps, name: &str) -> Result<Tm> {
        let mut copies = self.0.borrow_mut();
        let i = copies.find(name)?;
        let concl = copies.from.concl(i);
        let t = copies.term(s, concl).ok_or_else(|| format!("no constants for the law {name}"))?;
        Ok(t.id)
    }
}

impl Copies {
    fn find(&self, name: &str) -> Result<Thm> {
        Ok(*self.named.get(name).ok_or_else(|| format!("no law {name}"))?)
    }

    fn ty(&mut self, s: &mut Steps, y: Ty) -> Option<Copied> {
        if let Some(&c) = self.types.get(&y) {
            return c;
        }
        let c = self.copy_type(s, y);
        self.types.insert(y, c);
        c
    }

    fn copy_type(&mut self, s: &mut Steps, y: Ty) -> Option<Copied> {
        match self.from.ty(y) {
            Type::Var(name) => {
                let name = s.name(self.from.name_str(name));
                Some(Copied { id: s.type_var(name), after: 0 })
            }
            Type::App(name, args) => {
                let (name, args) = (s.name(self.from.name_str(name)), args.to_vec());
                let args = args.into_iter().map(|a| self.ty(s, a)).collect::<Option<Vec<_>>>()?;
                let ids: Vec<Ty> = args.iter().map(|a| a.id).collect();
                let id = s.type_operator(name, &ids).ok()?;
                let after = s.type_definition_of(name).map_or(0, |d| d + 1);
                Some(Copied { id, after: args.iter().map(|a| a.after).fold(after, Thm::max) })
            }
        }
    }

    fn term(&mut self, s: &mut Steps, t: Tm) -> Option<Copied> {
        if let Some(&c) = self.terms.get(&t) {
            return c;
        }
        let c = self.copy_term(s, t);
        self.terms.insert(t, c);
        c
    }

    fn copy_term(&mut self, s: &mut Steps, t: Tm) -> Option<Copied> {
        match self.from.term(t) {
            Term::Var { name, ty } => {
                let (name, ty) = (s.name(self.from.name_str(name)), self.ty(s, ty)?);
                Some(Copied { id: s.var(name, ty.id), after: ty.after })
            }
            Term::Const { name, ty } => {
                let (name, ty) = (s.name(self.from.name_str(name)), self.ty(s, ty)?);
                let id = s.constant(name, ty.id).ok()?;
                Some(Copied { id, after: s.definition_of(name).map_or(0, |d| d + 1).max(ty.after) })
            }
            Term::App { fun, arg } => {
                let (f, x) = (self.term(s, fun)?, self.term(s, arg)?);
                s.app_fits(f.id, x.id).then(|| Copied { id: s.app(f.id, x.id), after: f.after.max(x.after) })
            }
            Term::Abs { var, body } => {
                let (v, b) = (self.term(s, var)?, self.term(s, body)?);
                Some(Copied { id: s.abs(v.id, b.id), after: v.after.max(b.after) })
            }
            Term::Bound { .. } | Term::Lam { .. } => None,
        }
    }

    fn thm(&mut self, s: &mut Steps, i: Thm) -> Option<Thm> {
        if let Some(&c) = self.thms.get(&i) {
            return c;
        }
        let c = self.copy_thm(s, i);
        self.thms.insert(i, c);
        c
    }

    fn copy_thm(&mut self, s: &mut Steps, i: Thm) -> Option<Thm> {
        let rule = self.from.rule(i);
        if is_given(rule) {
            let concl = self.term(s, self.from.concl(i))?.id;
            let found = self.given.get(&(rule, s.alpha(concl))).copied();
            let found = found.or_else(|| renamed(s, concl));
            // the second theorem of a type definition follows from the first
            if found.is_some() || rule != Rule::TypeDefRep {
                return found;
            }
        }
        let premises = self.from.premises(i).to_vec();
        let mut args = premises.into_iter().map(|j| self.thm(s, j)).collect::<Option<Vec<_>>>()?;
        let mut after = 0;
        for t in self.from.term_args(i).to_vec() {
            let t = self.term(s, t)?;
            after = after.max(t.after);
            args.push(t.id);
        }
        for y in self.from.type_args(i).to_vec() {
            let y = self.ty(s, y)?;
            after = after.max(y.after);
            args.push(y.id);
        }
        if rule == Rule::Abs {
            // the only rule with the premise at the end
            args.reverse();
        }
        s.infer_after(rule, &args, after).ok()
    }
}

/// The definition `c = t` from the one of the target, if that has other names
/// for its type variables. HOL Light invents names for types that a
/// definition leaves open, and they differ from session to session.
fn renamed(s: &mut Steps, equation: Tm) -> Option<Thm> {
    let (c, _) = s.dest_eq(equation)?;
    let Term::Const { name, ty } = s.term(c) else { return None };
    let given = s.definition_of(name).filter(|&d| d < s.old)?;
    let (c, _) = s.dest_eq(s.concl(given))?;
    let mut types = vec![];
    if !s.type_match(s.type_of(c), ty, &mut types) {
        return None;
    }
    let args: Vec<u32> = std::iter::once(given).chain(types.into_iter().flat_map(|(a, b)| [a, b])).collect();
    let th = s.infer(Rule::InstType, &args).ok()?;
    let concl = s.concl(th);
    s.alpha_eq(concl, equation).then_some(th)
}

/// A proof with all definitions that the laws need.
#[cfg(test)]
pub fn library() -> (Proof, crate::outline::Outline) {
    read(RECORDED).unwrap()
}

/// Axioms, definitions, and what comes with a type definition.
pub fn is_given(rule: Rule) -> bool {
    rule.is_fixed()
}
