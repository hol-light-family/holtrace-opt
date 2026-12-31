//! Gives bound variables distinct names before INST_TYPE has to rename them.
//!
//! With `A := num`, the term `\x:A. \x:num. (x:A) = c` has two variables that
//! become equal, and INST_TYPE has to rename one. A claim states the result
//! with these names, and checkers compare it exactly. They don't all choose
//! the same name if several binders are involved. So for a trace with claims,
//! this rewrites the premise first: from `|- p`, REFL and EQ_MP give `|- p'`,
//! which has other bound names, and then there is nothing to rename.
//!
//! Without claims nobody sees the names, and the two lines are not needed.
//! Hypotheses stay as they are.
//!
//! Sound because it only adds inferences. Cost: linear in the terms of the
//! INST_TYPE lines, and a substitution for each binder that gets a new name.

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::pipeline::State;
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::{FastMap, FastSet};
use inspect::{Name, Proof, Result, Rule, Term, Thm, Tm};

/// Not in the list of passes: it makes a proof longer.
pub struct Distinct;

impl Pass for Distinct {
    fn name(&self) -> &'static str {
        "distinct"
    }
    fn about(&self) -> &'static str {
        "gives bound variables distinct names where INST_TYPE would rename them"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let (new, counts) = Rebuild::new(p).finish(&mut Names, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// The proof for a file with claims: `s`, or if it needs that, a longer one.
pub fn ready_for_claims(mut s: State, threads: usize) -> Result<State> {
    if !is_needed(&s.proof) {
        return Ok(s);
    }
    let mut cx = Context::new(&Distinct);
    cx.threads = threads;
    s.apply(&Distinct, &mut cx)
}

/// Does INST_TYPE rename a bound variable somewhere in the proof?
pub fn is_needed(p: &Proof) -> bool {
    (0..p.len()).any(|i| p.rule(i) == Rule::InstType && renames(p, p.premises(i)[0], i))
}

/// Has the conclusion of `new`, an instance of `old`, other bound names?
fn renames(p: &Proof, old: Thm, new: Thm) -> bool {
    let mut seen = FastSet::default();
    let mut todo = vec![(p.concl(old), p.concl(new))];
    while let Some((s, t)) = todo.pop() {
        if s == t || !seen.insert((s, t)) {
            continue;
        }
        match (p.term(s), p.term(t)) {
            (Term::App { fun: f, arg: x }, Term::App { fun: g, arg: y }) => todo.extend([(f, g), (x, y)]),
            (Term::Abs { var: v, body: b }, Term::Abs { var: w, body: c }) => {
                if name(p, v) != name(p, w) {
                    return true;
                }
                todo.push((b, c));
            }
            _ => {}
        }
    }
    false
}

fn name(p: &Proof, v: Tm) -> Name {
    match p.term(v) {
        Term::Var { name, .. } => name,
        _ => unreachable!("not a variable"),
    }
}

struct Names;

impl Rewrite for Names {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        if r.p.rule(i) != Rule::InstType {
            return Ok(None);
        }
        let th = r.image(self, r.p.premises(i)[0])?;
        let pairs = r.p.pairs(i);
        let new = r.inst_type(th, &pairs)?;
        if new == th || !renames(r.p, th, new) {
            return Ok(Some(new));
        }
        r.counts.add("INST_TYPE that renamed variables");
        let t = Binders::of(r.p, r.p.concl(th)).rename(r.p, r.p.concl(th));
        let same = r.infer_again(Rule::Refl, &[t])?;
        let th = r.infer_again(Rule::EqMp, &[same, th])?;
        let args: Vec<u32> = std::iter::once(th).chain(pairs.into_iter().flat_map(|(v, y)| [v, y])).collect();
        r.infer_again(Rule::InstType, &args).map(Some)
    }
}

/// New names for the bound variables of a term.
struct Binders {
    /// those that share their name with a variable of another type
    names: FastMap<Tm, Tm>,
    done: FastMap<Tm, Tm>,
}

impl Binders {
    fn of(p: &mut Proof, t: Tm) -> Self {
        // all variables, with those that only stand at a binder
        let (mut vars, mut bound) = (vec![], vec![]);
        let mut seen = FastSet::default();
        let mut todo = vec![t];
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match p.term(t) {
                Term::App { fun, arg } => todo.extend([arg, fun]),
                Term::Abs { var, body } => {
                    bound.push(var);
                    todo.extend([body, var]);
                }
                Term::Var { .. } => vars.push(t),
                _ => {}
            }
        }
        let mut used: FastMap<Name, u32> = FastMap::default();
        vars.iter().for_each(|&v| *used.entry(name(p, v)).or_default() += 1);
        let mut names = FastMap::default();
        for v in bound {
            if used[&name(p, v)] < 2 || names.contains_key(&v) {
                continue;
            }
            let mut new = v;
            while used.contains_key(&name(p, new)) {
                new = p.primed(new);
            }
            used.insert(name(p, new), 1);
            names.insert(v, new);
        }
        Binders { names, done: FastMap::default() }
    }

    fn rename(&mut self, p: &mut Proof, t: Tm) -> Tm {
        if let Some(&new) = self.done.get(&t) {
            return new;
        }
        let new = match p.term(t) {
            Term::App { fun, arg } => {
                let (f, x) = (self.rename(p, fun), self.rename(p, arg));
                p.app(f, x)
            }
            Term::Abs { var, body } => {
                // a new name occurs nowhere else, so nothing is captured
                let (v, body) = match self.names.get(&var) {
                    Some(&v) => (v, p.subst(&[(var, v)], body)),
                    None => (var, body),
                };
                let body = self.rename(p, body);
                p.abs(v, body)
            }
            _ => t,
        };
        self.done.insert(t, new);
        new
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{assert_same_theorems, fuzz};

    #[test]
    fn random_proofs_keep_their_theorems() {
        fuzz(&Distinct, 0..1000, 150, 5000);
    }

    /// `\x:A. \x:B. (x:A) = x`, with `B := A`.
    #[test]
    fn two_types_with_one_name() {
        let mut p = Proof::new();
        let [a, b] = ["A", "B"].map(|n| {
            let n = p.name(n);
            p.type_var(n)
        });
        let x = p.name("x");
        let (v, w) = (p.var(x, a), p.var(x, b));
        let t = p.eq(v, v);
        let inner = p.abs(w, t);
        let t = p.abs(v, inner);
        let th = p.refl(t).unwrap();
        let th = p.inst_type(th, &[(b, a)]).unwrap();
        let o = Outline { named: vec![(th, "T".into())], ..Outline::default() };
        let s = State::new(&p, &o).unwrap();
        assert!(is_needed(&s.proof));
        let new = ready_for_claims(s.clone(), 1).unwrap();
        assert!(!is_needed(&new.proof));
        assert_eq!(new.proof.len(), ready_for_claims(new.clone(), 1).unwrap().proof.len());
        assert_same_theorems(&s, &new);
    }
}
