//! Reduces functions of several variables in one step.
//!
//! `BETA` takes a variable as the argument. For `(\x y z. b) s t u`, HOL
//! Light reduces and instantiates one variable at a time:
//!
//! ```text
//! (\x y z. b) x = (\y z. b)             INST x := s, then MK_COMB with t
//! (\y z. b[s]) y = (\z. b[s])           INST y := t, then MK_COMB with u
//! (\z. b[s, t]) z = b[s, t]             INST z := u
//! ```
//!
//! Each line has a body that was written nowhere before, so n variables cost
//! n copies of the body. Here all arguments come first, and one theorem
//! `(\x y z. b) x y z = b`, which has the terms of the function itself, is
//! instantiated once. It also serves other uses of the function.
//!
//! The same happens to both sides of a congruence. From `|- f = g` for two
//! such functions, `|- f s = g t` follows, both sides are reduced, `|- f' u =
//! g' v` follows, and so on. This pass applies `|- f = g` to all arguments,
//! and then reduces both sides once.
//!
//! To find these chains, it compares statements: a *step* is a theorem that
//! follows from an application `|- f s = g t` and says the same with one or
//! both sides reduced at the head. It doesn't matter how it was derived.
//!
//! Cost: one substitution for each application of an abstraction that is
//! reduced, as for the kernel.

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::FastMap;
use inspect::{Proof, Result, Rule, Term, Thm, Tm};
use std::collections::hash_map::Entry;

pub struct Beta;

impl Pass for Beta {
    fn name(&self) -> &'static str {
        "beta"
    }
    fn about(&self) -> &'static str {
        "reduces functions of several variables in one step; helps proofs about datatypes with many constructors and decoders"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let steps = find_steps(p);
        let mut builder = Builder { steps, pending: FastMap::default(), general: FastMap::default() };
        let (new, counts) = Rebuild::new(p).finish(&mut builder, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum From {
    /// `f s = f s`
    Refl,
    /// this MK_COMB
    Comb(Thm),
}

/// A theorem that is `from` with the left, the right or both sides reduced.
#[derive(Clone, Copy)]
struct Step {
    from: From,
    left: bool,
    right: bool,
    /// the number of steps up to here
    depth: u32,
}

/// The sides of an equation, nameless.
fn equation(p: &mut Proof, i: Thm) -> Option<(Tm, Tm)> {
    let (_, c) = p.sequent(i);
    p.dest_eq(c)
}

/// The result of reducing `t` at the head once.
fn reduct(p: &mut Proof, t: Tm) -> Option<Tm> {
    let Term::App { fun, arg } = p.term(t) else { return None };
    let Term::Lam { body, .. } = p.term(fun) else { return None };
    Some(p.open(body, arg))
}

fn is_redex(p: &Proof, t: Tm) -> bool {
    matches!(p.term(t), Term::App { fun, .. } if matches!(p.term(fun), Term::Lam { .. }))
}

fn find_steps(p: &mut Proof) -> FastMap<Thm, Step> {
    let mut steps: FastMap<Thm, Step> = FastMap::default();
    for i in 0..p.len() {
        let Some((l, r)) = equation(p, i) else { continue };
        let is_beta = match p.rule(i) {
            Rule::Beta => true,
            Rule::Inst => p.rule(p.premises(i)[0]) == Rule::Beta,
            _ => false,
        };
        if is_beta {
            steps.insert(i, Step { from: From::Refl, left: false, right: true, depth: 1 });
            continue;
        }
        if !matches!(p.rule(i), Rule::Trans | Rule::EqMp) {
            continue;
        }
        for k in 0..2 {
            let j = p.premises(i)[k];
            // the premise is an application, or already has one side reduced
            let (comb, left, right) = match steps.get(&j) {
                Some(&Step { from: From::Comb(c), left, right, .. }) if left != right => (c, left, right),
                _ if p.rule(j) == Rule::Comb => (j, false, false),
                _ => continue,
            };
            let Some((l0, r0)) = equation(p, j) else { continue };
            if p.hyps_id(i) != p.hyps_id(j) || p.type_of(l0) != p.type_of(l) || (l0, r0) == (l, r) {
                continue;
            }
            if l0 != l && (left || !is_redex(p, l0) || reduct(p, l0) != Some(l))
                || r0 != r && (right || !is_redex(p, r0) || reduct(p, r0) != Some(r))
            {
                continue;
            }
            let depth = 1 + steps.get(&p.premises(comb)[0]).map_or(0, |s| s.depth);
            steps.insert(i, Step { from: From::Comb(comb), left: left || l0 != l, right: right || r0 != r, depth });
            break;
        }
    }
    steps
}

/// `th` is an equation; its sides have `args` arguments that belong to a
/// chain, and what the chain says has `left` and `right` of them reduced.
#[derive(Clone, Copy)]
struct Pending {
    th: Thm,
    args: u32,
    left: u32,
    right: u32,
}

struct Builder {
    steps: FastMap<Thm, Step>,
    pending: FastMap<Thm, Pending>,
    /// `f x y z = b` for an abstraction and a number of arguments, with the
    /// variables
    general: FastMap<(Tm, u32), (Thm, Vec<Tm>)>,
}

impl Rewrite for Builder {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        if self.steps.get(&i).is_none_or(|s| s.depth < 2) {
            return Ok(None);
        }
        let Pending { th, args, left, right } = self.pending(r, i)?;
        let (l, t) = equation(r.p, th).ok_or("BETA: no equation")?;
        let right = self.reduce(r, t, args, right)?;
        let left = self.reduce(r, l, args, left)?;
        let th = r.trans(th, right)?;
        let left = r.sym(left)?;
        r.counts.add("chains of BETA");
        r.trans(left, th).map(Some)
    }
}

impl Builder {
    fn pending(&mut self, r: &mut Rebuild, i: Thm) -> Result<Pending> {
        if let Some(&s) = self.pending.get(&i) {
            return Ok(s);
        }
        let step = self.steps[&i];
        let new = match step.from {
            From::Refl => {
                let (l, _) = equation(r.p, i).ok_or("BETA: no equation")?;
                let l = r.p.named(l);
                Pending { th: r.infer(Rule::Refl, &[l])?, args: 1, left: 0, right: 1 }
            }
            From::Comb(c) => {
                let (f, x) = (r.p.premises(c)[0], r.p.premises(c)[1]);
                let x = r.image(self, x)?;
                // a side can only go on if all its arguments are reduced
                let fits = |s: &Pending| (!step.left || s.left == s.args) && (!step.right || s.right == s.args);
                let before = match self.steps.contains_key(&f) {
                    true => Some(self.pending(r, f)?).filter(fits),
                    false => None,
                };
                let before = match before {
                    Some(s) => s,
                    None => Pending { th: r.image(self, f)?, args: 0, left: 0, right: 0 },
                };
                Pending {
                    th: r.infer(Rule::Comb, &[before.th, x])?,
                    args: before.args + 1,
                    left: before.left + step.left as u32,
                    right: before.right + step.right as u32,
                }
            }
        };
        self.pending.insert(i, new);
        Ok(new)
    }

    /// `|- t = t'`, where t is an abstraction with `args` arguments, and t'
    /// has the first n of them reduced.
    fn reduce(&mut self, r: &mut Rebuild, t: Tm, args: u32, n: u32) -> Result<Thm> {
        let mut f = t;
        let mut xs = vec![];
        for _ in 0..if n == 0 { 0 } else { args } {
            let Term::App { fun, arg } = r.p.term(f) else { return Err("BETA: an argument is missing".into()) };
            xs.push(r.p.named(arg));
            f = fun;
        }
        xs.reverse();
        if n == 0 {
            let t = r.p.named(t);
            return r.infer(Rule::Refl, &[t]);
        }
        let (th, vars) = match self.general.entry((f, n)) {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => e.insert(general(r, f, n)?),
        };
        let pairs: Vec<(Tm, Tm)> = vars.iter().copied().zip(xs.iter().copied()).collect();
        let mut th = r.inst(*th, &pairs)?;
        for &x in &xs[n as usize..] {
            let x = r.infer(Rule::Refl, &[x])?;
            th = r.infer(Rule::Comb, &[th, x])?;
        }
        Ok(th)
    }
}

/// `|- f x1 .. xn = b` for `f = \x1 .. xn. b`, and the variables.
fn general(r: &mut Rebuild, f: Tm, n: u32) -> Result<(Thm, Vec<Tm>)> {
    let mut vars: Vec<Tm> = vec![];
    let mut th: Option<Thm> = None;
    let mut rest = r.p.named(f);
    for _ in 0..n {
        let Term::Abs { var, body } = r.p.term(rest) else { return Err("BETA: an abstraction is missing".into()) };
        let mut v = var;
        while vars.contains(&v) || r.p.is_free(v, f) {
            v = r.p.primed(v);
        }
        if v != var {
            let nameless = r.p.alpha(rest);
            let Term::Lam { body, .. } = r.p.term(nameless) else { return Err("BETA: an abstraction is missing".into()) };
            let b = r.p.open(body, v);
            rest = r.p.named(b);
        } else {
            rest = body;
        }
        let g = r.p.abs(v, rest);
        let redex = r.p.app(g, v);
        let beta = r.infer(Rule::Beta, &[redex])?;
        th = Some(match th {
            None => beta,
            Some(th) => {
                let x = r.infer(Rule::Refl, &[v])?;
                let th = r.infer(Rule::Comb, &[th, x])?;
                r.infer(Rule::Trans, &[th, beta])?
            }
        });
        vars.push(v);
    }
    Ok((th.ok_or("BETA: no argument")?, vars))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{count, fuzz, run};

    #[test]
    fn keeps_random_proofs_right() {
        fuzz(&Beta, 0..3000, 150, 0);
    }

    /// (\x y. x) p q = p, one argument after the other
    #[test]
    fn reduces_two_arguments_at_once() {
        for names in [["x", "y"], ["x", "x"], ["y", "x"]] {
            let mut p = Proof::new();
            let b = p.bool_ty;
            let [x, y, s, t] = [names[0], names[1], "y", "x"].map(|s| {
                let n = p.name(s);
                p.var(n, b)
            });
            let g = p.abs(y, x);
            let f = p.abs(x, g);
            let redex = p.app(f, x);
            let one = p.beta(redex).unwrap();
            let one = p.inst(one, &[(x, s)]).unwrap();
            let refl = p.refl(t).unwrap();
            let one = p.mk_comb(one, refl).unwrap();
            let (_, right) = p.dest_eq(p.concl(one)).unwrap();
            let right = p.named(right);
            let Term::App { fun, .. } = p.term(right) else { panic!() };
            let Term::Abs { var, .. } = p.term(fun) else { panic!() };
            let redex = p.app(fun, var);
            let two = p.beta(redex).unwrap();
            let two = p.inst(two, &[(var, t)]).unwrap();
            let th = p.trans(one, two).unwrap();
            let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
            let (before, after) = run(&Beta, &mut Context::new(&Beta), &p, &o);
            assert!(count(&before.proof, Rule::Inst) >= 1 && count(&after.proof, Rule::Inst) <= 1);
        }
    }
}
