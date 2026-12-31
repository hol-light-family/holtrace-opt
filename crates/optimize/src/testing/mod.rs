//! Proofs for the tests of the passes: random ones, and a check that a pass
//! keeps what a proof proves.

pub mod logic;

use crate::outline::{Copier, Outline};
use crate::pass::{Context, Pass};
use crate::pipeline::State;
use crate::random::Random;
use inspect::{Proof, Result, Rule, Term, Thm, Tm, Ty};

/// A proof made of about `n` random inferences about a few equations and
/// propositions, with a constant and a type definition. The last theorem and
/// a few others are named.
pub fn random_proof(seed: u64, n: usize) -> (Proof, Outline) {
    let mut g = Generator::new(seed);
    while (g.p.len() as usize) < n {
        g.step();
    }
    let mut named = vec![(g.p.len() - 1, "last".to_owned())];
    for i in 0..4 {
        named.push((g.any_theorem(), format!("thm{i}")));
    }
    (g.p, Outline { named, ..Outline::default() })
}

/// A random element.
fn pick<T: Copy>(random: &mut Random, v: &[T]) -> T {
    v[random.below(v.len() as u32) as usize]
}

struct Generator {
    p: Proof,
    random: Random,
    /// terms to start from, and types for them
    terms: Vec<Tm>,
    vars: Vec<Tm>,
    alpha: Ty,
}

impl Generator {
    fn new(seed: u64) -> Self {
        let mut p = Proof::new();
        let name = p.name("A");
        let alpha = p.type_var(name);
        let bool_ty = p.bool_ty;
        let mut vars = vec![];
        let (fun, pred, conn) = (p.fun_ty(alpha, alpha), p.fun_ty(alpha, bool_ty), p.fun_ty(bool_ty, bool_ty));
        for (s, ty) in [("p", bool_ty), ("q", bool_ty), ("x", alpha), ("y", alpha), ("f", fun), ("P", pred), ("c", conn), ("x", bool_ty)] {
            let n = p.name(s);
            vars.push(p.var(n, ty));
        }
        let mut terms = vars.clone();
        // id = \x. x
        let id = p.name("id");
        let id = p.var(id, fun);
        let body = p.abs(vars[2], vars[2]);
        let eq = p.eq(id, body);
        let def = p.define(eq).unwrap();
        terms.push(p.dest_eq(p.concl(def)).unwrap().0);
        // a type like bool, by |- (\p. p = p) q
        let (v, w) = (vars[0], vars[1]);
        let same = p.eq(v, v);
        let pred = p.abs(v, same);
        let t = p.app(pred, v);
        let beta = p.beta(t).unwrap();
        let beta = p.inst(beta, &[(v, w)]).unwrap();
        let refl = p.refl(w).unwrap();
        let goal = p.app(pred, w);
        let goal = p.refl(goal).unwrap();
        let eq = p.name("=");
        let boolean = p.fun_ty(bool_ty, bool_ty);
        let boolean = p.fun_ty(bool_ty, boolean);
        let eq = p.constant(eq, boolean).unwrap();
        let eq = p.refl(eq).unwrap();
        // from |- P q = (q = q) to |- (q = q) = P q
        let th = p.mk_comb(eq, beta).unwrap();
        let th = p.mk_comb(th, goal).unwrap();
        let th = p.eq_mp(th, goal).unwrap();
        let th = p.eq_mp(th, refl).unwrap();
        let td = p.type_def(bool_ty, pred, th, "]two]mk_two]dest_two]").unwrap();
        p.type_def_rep(td).unwrap();
        Generator { p, random: Random::new(seed), terms, vars, alpha }
    }

    fn any_theorem(&mut self) -> Thm {
        self.random.below(self.p.len())
    }

    /// A theorem for which `fits` holds, if there is one.
    fn some_theorem(&mut self, mut fits: impl FnMut(&mut Proof, Thm) -> bool) -> Option<Thm> {
        let (n, start) = (self.p.len(), self.any_theorem());
        (0..n).map(|j| (start + j) % n).find(|&i| fits(&mut self.p, i))
    }

    fn term_of(&mut self, ty: Ty) -> Tm {
        let v: Vec<Tm> = self.terms.iter().copied().filter(|&t| self.p.type_of(t) == ty).collect();
        if v.is_empty() {
            let n = self.p.name("z");
            return self.p.var(n, ty);
        }
        pick(&mut self.random, &v)
    }

    fn grow_terms(&mut self) {
        let f = pick(&mut self.random, &self.terms);
        let new = match self.p.dest_fun(self.p.type_of(f)) {
            Some((d, _)) if self.random.coin() => {
                let x = self.term_of(d);
                self.p.app(f, x)
            }
            _ if self.random.coin() => {
                let v = pick(&mut self.random, &self.vars);
                self.p.abs(v, f)
            }
            _ => {
                let x = self.term_of(self.p.type_of(f));
                self.p.eq(f, x)
            }
        };
        if self.p.tree_size(new) < 40 && self.terms.len() < 60 {
            self.terms.push(new);
        }
    }

    fn step(&mut self) {
        self.grow_terms();
        let t = pick(&mut self.random, &self.terms);
        let a = self.any_theorem();
        let eq = self.p.dest_eq(self.p.concl(a));
        let _: Option<Result<Thm>> = match self.random.below(16) {
            0 => Some(self.p.refl(t)),
            1 | 2 => {
                let t = self.term_of(self.p.bool_ty);
                Some(self.p.assume(t))
            }
            3 => {
                let v = pick(&mut self.random, &self.vars);
                let f = self.p.abs(v, t);
                let t = self.p.app(f, v);
                Some(self.p.beta(t))
            }
            4 | 5 => eq
                .and_then(|(l, _)| {
                    self.some_theorem(|p, b| {
                        let c = p.concl(b);
                        p.alpha_eq(l, c)
                    })
                })
                .map(|b| self.p.eq_mp(a, b)),
            6 => eq
                .and_then(|(_, r)| self.some_theorem(|p, b| p.dest_eq(p.concl(b)).is_some_and(|(m, _)| p.alpha_eq(r, m))))
                .map(|b| self.p.trans(a, b)),
            7 => eq
                .and_then(|(f, _)| self.some_theorem(|p, b| p.dest_eq(p.concl(b)).is_some_and(|(x, _)| p.app_fits(f, x))))
                .map(|b| self.p.mk_comb(a, b)),
            8 => {
                let v = pick(&mut self.random, &self.vars);
                Some(self.p.mk_abs(v, a))
            }
            9 => {
                let b = self.any_theorem();
                Some(self.p.deduct(a, b))
            }
            10 => {
                let v = pick(&mut self.random, &self.vars);
                let t = self.term_of(self.p.type_of(v));
                (self.p.tree_size(self.p.concl(a)) < 200).then(|| self.p.inst(a, &[(v, t)]))
            }
            11 => {
                let ty = if self.random.coin() { self.p.bool_ty } else { self.p.fun_ty(self.alpha, self.alpha) };
                Some(self.p.inst_type(a, &[(self.alpha, ty)]))
            }
            12 | 13 => eq.map(|(l, r)| self.conv(a, l, r)),
            // a cut
            _ => {
                let c = self.p.sequent(a).1;
                self.some_theorem(|p, b| p.hyps_contain(p.hyps_id(b), c)).map(|b| {
                    let eq = self.p.deduct(a, b)?;
                    self.p.eq_mp(eq, a)
                })
            }
        };
    }
}

impl Generator {
    /// `a: l = r` with other sides, as `CONV_RULE` and `SYM` do it.
    fn conv(&mut self, a: Thm, l: Tm, r: Tm) -> Result<Thm> {
        let (left, right) = (self.equation_from(l)?, self.equation_from(r)?);
        let eq = self.p.eq_const(self.p.type_of(l));
        let eq = self.p.refl(eq)?;
        let l = self.p.refl(l)?;
        if self.random.coin() {
            // l = r and l = l give r = l
            let e = self.p.mk_comb(eq, a)?;
            let e = self.p.mk_comb(e, l)?;
            return self.p.eq_mp(e, l);
        }
        let e = self.p.mk_comb(eq, left)?;
        let e = self.p.mk_comb(e, right)?;
        self.p.eq_mp(e, a)
    }

    /// A theorem `t = ..`, trivial if there is no other.
    fn equation_from(&mut self, t: Tm) -> Result<Thm> {
        match self.some_theorem(|p, i| p.dest_eq(p.concl(i)).is_some_and(|(l, _)| p.alpha_eq(l, t))) {
            Some(i) if self.random.coin() => Ok(i),
            _ => self.p.refl(t),
        }
    }
}

/// Runs a pass with its default options on the needed part of a proof and
/// checks that it still proves the named theorems, word for word. Returns
/// the numbers of inferences before and after; the second does not count
/// those that put back hypotheses which the pass found to be useless.
pub fn check(pass: &dyn Pass, p: &Proof, o: &Outline) -> (Thm, Thm) {
    let (before, after) = run(pass, &mut Context::new(pass), p, o);
    (before.proof.len(), after.proof.len())
}

/// As [`check`], with options; returns both proofs.
pub fn run(pass: &dyn Pass, cx: &mut Context, p: &Proof, o: &Outline) -> (State, State) {
    let before = State::new(p, o).unwrap();
    let mut work = before.clone();
    let new = pass.run(&mut work.proof, &work.outline, cx).unwrap();
    let after = State::new(&work.proof, &new).unwrap();
    let repaired = before.clone().apply(pass, cx).unwrap();
    assert_same_theorems(&before, &repaired);
    (before, after)
}

/// Runs a pass on a small proof: `f` proves theorems from variables x, y, z
/// of type A. Every rule makes a new step, also if it proves nothing new.
pub fn run_on(pass: &dyn Pass, f: impl FnOnce(&mut Proof, [Tm; 3]) -> Result<Vec<Thm>>) -> (State, State) {
    let mut p = Proof::new();
    let a = p.name("A");
    let a = p.type_var(a);
    let vars = ["x", "y", "z"].map(|s| {
        let n = p.name(s);
        p.var(n, a)
    });
    let results = f(&mut p, vars).unwrap();
    let named = results.into_iter().enumerate().map(|(k, th)| (th, format!("result {k}"))).collect();
    run(pass, &mut Context::new(pass), &p, &Outline { named, ..Outline::default() })
}

/// `a = b |- a = b`
pub fn assume_eq(p: &mut Proof, a: Tm, b: Tm) -> Result<Thm> {
    let eq = p.eq(a, b);
    p.assume(eq)
}

/// The cut of `lemma: |- a` with `th: a |- c`.
pub fn cut(p: &mut Proof, lemma: Thm, th: Thm) -> Result<Thm> {
    let eq = p.deduct(lemma, th)?;
    p.eq_mp(eq, lemma)
}

/// Runs a pass on many random proofs. None may get longer by more than
/// `extra`, the size of lemmas that only pay off in larger proofs.
pub fn fuzz(pass: &dyn Pass, seeds: std::ops::Range<u64>, size: usize, extra: Thm) {
    fuzz_on(pass, seeds, |seed| random_proof(seed, size), extra)
}

/// The same for proofs made by another function.
pub fn fuzz_on(pass: &dyn Pass, seeds: std::ops::Range<u64>, proof: impl Fn(u64) -> (Proof, Outline), extra: Thm) {
    for seed in seeds {
        let (p, o) = proof(seed);
        let (before, after) = check(pass, &p, &o);
        assert!(after <= before + extra, "seed {seed}: {before} -> {after}");
    }
}

/// Do two states have the same named theorems, with the same bound names?
pub fn assert_same_theorems(a: &State, b: &State) {
    let mut to = a.proof.clone();
    to.wake(1);
    let mut c = Copier::into(&b.proof, to);
    assert_eq!(a.outline.named.len(), b.outline.named.len());
    for ((i, name), (j, other)) in a.outline.named.iter().zip(&b.outline.named) {
        assert_eq!(name, other);
        let concl = c.term(b.proof.concl(*j)).unwrap();
        assert_eq!(concl, a.proof.concl(*i), "{name}: {} became {}", a.proof.show_thm(*i, 200), b.proof.show_thm(*j, 200));
        let hyps: Vec<Tm> = b.proof.hyps(b.proof.hyps_id(*j)).iter().map(|&h| translate_nameless(&mut c, &b.proof, h)).collect();
        assert_eq!(c.to.hyps_of(&hyps), a.proof.hyps_id(*i), "{name}: other hypotheses");
    }
}

fn translate_nameless(c: &mut Copier, from: &Proof, t: Tm) -> Tm {
    match from.term(t) {
        Term::App { fun, arg } => {
            let (f, x) = (translate_nameless(c, from, fun), translate_nameless(c, from, arg));
            c.to.app(f, x)
        }
        Term::Lam { ty, body } => {
            let (y, b) = (c.ty(ty).unwrap(), translate_nameless(c, from, body));
            c.to.lam(y, b)
        }
        Term::Bound { index, ty } => {
            let y = c.ty(ty).unwrap();
            c.to.bound(index, y)
        }
        _ => c.term(t).unwrap(),
    }
}

/// The number of inferences by a rule, for tests about what a pass removes.
pub fn count(p: &Proof, rule: Rule) -> usize {
    (0..p.len()).filter(|&i| p.rule(i) == rule).count()
}

#[test]
fn random_proofs_use_all_rules() {
    let (p, _) = random_proof(1, 400);
    for r in
        [Rule::Refl, Rule::Assume, Rule::Beta, Rule::EqMp, Rule::Trans, Rule::Comb, Rule::Abs, Rule::Deduct, Rule::Inst, Rule::InstType]
    {
        assert!(count(&p, r) > 0, "{r:?} is missing");
    }
}

#[test]
fn copying_keeps_theorems_and_drops_steps_without_effect() {
    let tidy = &crate::passes::tidy::Tidy;
    fuzz(tidy, 0..300, 120, 0);
    // TRANS and EQ_MP with REFL, INST x := x, and a cut that nobody needs
    let (_, after) = run_on(tidy, |p, [x, y, z]| {
        let (th, same) = (assume_eq(p, x, y)?, p.refl(x)?);
        let th = p.trans(same, th)?;
        let same = p.refl(p.concl(th))?;
        let th = p.eq_mp(same, th)?;
        let th = p.infer(Rule::Inst, &[th, x, x])?;
        let lemma = p.refl(z)?;
        Ok(vec![cut(p, lemma, th)?])
    });
    assert_eq!((after.proof.len(), count(&after.proof, Rule::Assume)), (1, 1));
}
