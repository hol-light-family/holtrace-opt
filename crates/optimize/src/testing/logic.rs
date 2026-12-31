//! Proofs in natural deduction for the tests: the derived rules of HOL
//! Light's `bool.ml`, step by step as they are there, and random proofs
//! made of them.

use super::pick;
use crate::analysis::{Lemmas, Logic, Shape};
use crate::outline::Outline;
use crate::random::Random;
use inspect::{Name, Proof, Term, Thm, Tm, Ty};

/// The lemmas in `bool.ml` with their proofs, pruned from a trace of HOL
/// Light. Each is named after its [`Shape`].
pub fn bool_lemmas() -> (Proof, Outline) {
    crate::trace::read::read(include_bytes!("bool.50")).unwrap()
}

/// A proof under construction with the derived rules. They panic if they do
/// not apply.
pub struct Deduction {
    pub p: Proof,
    pub logic: Logic,
    lemmas: Lemmas,
}

impl Default for Deduction {
    fn default() -> Self {
        Self::from(bool_lemmas().0)
    }
}

impl Deduction {
    /// With another name for the constant T.
    pub fn with_truth(name: &str) -> Self {
        let mut text = include_str!("bool.50").to_owned();
        for line in ["d#T", "C!T", "c%T"] {
            assert!(text.contains(&format!("\n{line}\n")));
            text = text.replace(&format!("\n{line}\n"), &format!("\n{}{name}\n", &line[..2]));
        }
        Self::from(crate::trace::read::read(text.as_bytes()).unwrap().0)
    }

    fn from(mut p: Proof) -> Self {
        let logic = Logic::new(&mut p);
        let lemmas = Lemmas::new(&mut p, &logic);
        Deduction { p, logic, lemmas }
    }
}

impl Deduction {
    pub fn concl(&self, th: Thm) -> Tm {
        self.p.concl(th)
    }

    pub fn lemma(&self, shape: Shape) -> Thm {
        self.lemmas.get(shape).unwrap().thm
    }

    /// A lemma with these terms for its variables, and the types to match.
    fn instance(&mut self, shape: Shape, terms: &[Tm]) -> Thm {
        let l = self.lemmas.get(shape).unwrap().clone();
        let mut types = vec![];
        for (&v, &t) in l.vars.iter().zip(terms) {
            assert!(self.p.type_match(self.p.type_of(v), self.p.type_of(t), &mut types));
        }
        types.retain(|x| x.0 != x.1);
        let mut th = l.thm;
        if !types.is_empty() {
            th = self.p.inst_type(th, &types).unwrap();
        }
        let pairs: Vec<_> = l.vars.iter().zip(terms).map(|(&v, &t)| (self.p.subst_types(&types, v), t)).collect();
        self.p.inst(th, &pairs).unwrap()
    }

    /// `PROVE_HYP`
    pub fn cut(&mut self, lemma: Thm, th: Thm) -> Thm {
        let e = self.p.deduct(lemma, th).unwrap();
        self.p.eq_mp(e, lemma).unwrap()
    }
    pub fn mp(&mut self, imp: Thm, th: Thm) -> Thm {
        let (a, b) = self.p.dest_binary(self.concl(imp), self.logic.implies).unwrap();
        let e = self.instance(Shape::Mp, &[a, b]);
        let e = self.cut(th, e);
        self.p.eq_mp(e, imp).unwrap()
    }
    pub fn undisch(&mut self, imp: Thm) -> Thm {
        let (a, _) = self.p.dest_binary(self.concl(imp), self.logic.implies).unwrap();
        let a = self.p.assume(a).unwrap();
        self.mp(imp, a)
    }
    pub fn conj(&mut self, a: Thm, b: Thm) -> Thm {
        let e = self.instance(Shape::Conj, &[self.concl(a), self.concl(b)]);
        let e = self.cut(a, e);
        self.p.eq_mp(e, b).unwrap()
    }
    pub fn conjunct1(&mut self, th: Thm) -> Thm {
        let (a, b) = self.p.dest_binary(self.concl(th), self.logic.and).unwrap();
        let l = self.instance(Shape::Conjunct1, &[a, b]);
        self.cut(th, l)
    }
    pub fn conjunct2(&mut self, th: Thm) -> Thm {
        let (a, b) = self.p.dest_binary(self.concl(th), self.logic.and).unwrap();
        let l = self.instance(Shape::Conjunct2, &[a, b]);
        self.cut(th, l)
    }
    pub fn disch(&mut self, a: Tm, th: Thm) -> Thm {
        let assumed = self.p.assume(a).unwrap();
        let both = self.conj(assumed, th);
        let first = self.p.assume(self.concl(both)).unwrap();
        let first = self.conjunct1(first);
        let e = self.p.deduct(both, first).unwrap();
        let l = self.instance(Shape::Disch, &[a, self.concl(th)]);
        self.p.eq_mp(l, e).unwrap()
    }
    pub fn eqt_intro(&mut self, th: Thm) -> Thm {
        let e = self.instance(Shape::EqtIntro, &[self.concl(th)]);
        self.p.eq_mp(e, th).unwrap()
    }
    /// `v` must not be free in the hypotheses.
    pub fn gen(&mut self, v: Tm, th: Thm) -> Thm {
        let pred = self.p.abs(v, self.p.concl(th));
        let e = self.eqt_intro(th);
        let e = self.p.mk_abs(v, e).unwrap();
        let l = self.instance(Shape::Gen, &[pred]);
        self.p.eq_mp(l, e).unwrap()
    }
    pub fn spec(&mut self, t: Tm, all: Thm) -> Thm {
        let pred = self.p.dest_unary(self.concl(all), self.logic.forall).unwrap();
        let l = self.instance(Shape::Spec, &[pred, t]);
        let th = self.mp(l, all);
        let beta = self.beta_conv(pred, t);
        self.p.eq_mp(beta, th).unwrap()
    }
    pub fn not_elim(&mut self, th: Thm) -> Thm {
        let a = self.p.dest_unary(self.concl(th), self.logic.not).unwrap();
        let e = self.instance(Shape::NotElim, &[a]);
        self.p.eq_mp(e, th).unwrap()
    }
    /// From `|- p ==> F`.
    pub fn not_intro(&mut self, th: Thm) -> Thm {
        let (a, _) = self.p.dest_binary(self.concl(th), self.logic.implies).unwrap();
        let e = self.instance(Shape::NotIntro, &[a]);
        self.p.eq_mp(e, th).unwrap()
    }
    /// From `|- p ==> q` and `|- q ==> p`.
    pub fn imp_antisym(&mut self, a: Thm, b: Thm) -> Thm {
        let (x, y) = self.p.dest_binary(self.concl(a), self.logic.implies).unwrap();
        let both = self.conj(a, b);
        let e = self.instance(Shape::ImpAntisym, &[x, y]);
        self.p.eq_mp(e, both).unwrap()
    }
    /// `|- ?x. b`, for `pred: \x. b`, from `|- b[t/x]`.
    pub fn exists(&mut self, pred: Tm, t: Tm, th: Thm) -> Thm {
        let l = self.instance(Shape::Exists, &[pred, t]);
        let beta = self.beta_conv(pred, t);
        let beta = self.sym(beta);
        let th = self.p.eq_mp(beta, th).unwrap();
        self.cut(th, l)
    }
    /// From `|- ?x. P x` and `P v |- q`.
    pub fn choose(&mut self, v: Tm, ex: Thm, th: Thm) -> Thm {
        let pred = self.p.dest_unary(self.concl(ex), self.logic.exists).unwrap();
        let redex = self.p.app(pred, v);
        let beta = self.beta_conv(pred, v);
        let fact = self.p.assume(redex).unwrap();
        let fact = self.p.eq_mp(beta, fact).unwrap();
        let imp = self.disch(self.concl(fact), th);
        let th = self.mp(imp, fact);
        let imp = self.disch(redex, th);
        let all = self.gen(v, imp);
        let l = self.instance(Shape::Choose, &[pred, self.concl(th)]);
        let l = self.mp(l, all);
        self.mp(l, ex)
    }

    /// `|- (\x. b) t = b[t/x]`, by an instance of `BETA`.
    pub fn beta_conv(&mut self, f: Tm, t: Tm) -> Thm {
        let Term::Abs { var, .. } = self.p.term(f) else { panic!("no abstraction") };
        let redex = self.p.app(f, var);
        let beta = self.p.beta(redex).unwrap();
        self.p.inst(beta, &[(var, t)]).unwrap()
    }
    pub fn sym(&mut self, th: Thm) -> Thm {
        let (l, _) = self.p.dest_eq(self.concl(th)).unwrap();
        let eq = self.p.eq_const(self.p.type_of(l));
        let (eq, refl) = (self.p.refl(eq).unwrap(), self.p.refl(l).unwrap());
        let e = self.p.mk_comb(eq, th).unwrap();
        let e = self.p.mk_comb(e, refl).unwrap();
        self.p.eq_mp(e, refl).unwrap()
    }
    /// `|- op a l = op a r` for `eq: |- l = r`; `op a` may be anything.
    pub fn below(&mut self, f: Tm, eq: Thm) -> Thm {
        let f = self.p.refl(f).unwrap();
        self.p.mk_comb(f, eq).unwrap()
    }
}

/// A proof with about `n` steps in natural deduction. The last theorem and a
/// few others are named.
pub fn random_deduction(seed: u64, n: usize) -> (Proof, Outline) {
    let mut g = Generator::new(seed);
    while g.theorems.len() < n {
        g.step();
    }
    let mut named = vec![(*g.theorems.last().unwrap(), "last".to_owned())];
    for i in 0..4 {
        named.push((pick(&mut g.random, &g.theorems), format!("thm{i}")));
    }
    (g.d.p, Outline { named, ..Outline::default() })
}

struct Generator {
    d: Deduction,
    random: Random,
    theorems: Vec<Thm>,
    /// variables for elements and for propositions
    vars: Vec<Tm>,
    /// variables for predicates and relations
    preds: Vec<Tm>,
    alpha: Ty,
}

impl Generator {
    fn new(seed: u64) -> Self {
        let mut d = Deduction::default();
        let p = &mut d.p;
        let a = p.name("A");
        let alpha = p.type_var(a);
        let pred = p.fun_ty(alpha, p.bool_ty);
        let rel = p.fun_ty(alpha, pred);
        let bool_ty = p.bool_ty;
        let mut var = |s: &str, ty| {
            let n = p.name(s);
            p.var(n, ty)
        };
        let vars = vec![var("x", alpha), var("y", alpha), var("x'", alpha), var("p", bool_ty), var("q", bool_ty), var("x", bool_ty)];
        let preds = vec![var("P", pred), var("Q", pred), var("R", rel)];
        Generator { d, random: Random::new(seed), theorems: vec![], vars, preds, alpha }
    }

    fn var_of(&mut self, ty: Ty) -> Tm {
        let v: Vec<Tm> = self.vars.iter().copied().filter(|&v| self.d.p.type_of(v) == ty).collect();
        pick(&mut self.random, &v)
    }

    fn formula(&mut self, depth: u32) -> Tm {
        let (l, bool_ty) = (self.d.logic, self.d.p.bool_ty);
        match if depth == 0 { self.random.below(2) } else { self.random.below(9) } {
            0 => self.var_of(bool_ty),
            1 => {
                let mut t = pick(&mut self.random, &self.preds);
                while self.d.p.type_of(t) != bool_ty {
                    let x = self.var_of(self.alpha);
                    t = self.d.p.app(t, x);
                }
                t
            }
            2 | 3 => {
                let (a, b) = (self.formula(depth - 1), self.formula(depth - 1));
                l.and(&mut self.d.p, a, b).unwrap()
            }
            4 | 5 => {
                let (a, b) = (self.formula(depth - 1), self.formula(depth - 1));
                l.implies(&mut self.d.p, a, b).unwrap()
            }
            6 => {
                let a = self.formula(depth - 1);
                l.not(&mut self.d.p, a).unwrap()
            }
            k => {
                let (v, body) = (pick(&mut self.random, &self.vars), self.formula(depth - 1));
                let pred = self.d.p.abs(v, body);
                l.quantifier(&mut self.d.p, if k == 7 { l.forall } else { l.exists }, pred).unwrap()
            }
        }
    }

    /// A theorem for which `fits` gives something, if there is one.
    fn some<T>(&mut self, mut fits: impl FnMut(&Proof, Tm) -> Option<T>) -> Option<(Thm, T)> {
        let n = self.theorems.len();
        let start = self.random.below(n.max(1) as u32) as usize;
        (0..n).map(|k| self.theorems[(start + k) % n]).find_map(|i| Some((i, fits(&self.d.p, self.d.concl(i))?)))
    }

    /// A theorem with this conclusion, assumed if there is none.
    fn proof_of(&mut self, t: Tm) -> Thm {
        let t = self.d.p.alpha(t);
        let found = self.theorems.iter().copied().find(|&i| self.d.p.sequent(i).1 == t);
        let t = self.d.p.named(t);
        found.unwrap_or_else(|| self.d.p.assume(t).unwrap())
    }

    fn free_in_hyps(&self, v: Tm, th: Thm) -> bool {
        let p = &self.d.p;
        p.hyps(p.hyps_id(th)).iter().any(|&h| p.is_free(v, h))
    }

    fn step(&mut self) {
        let l = self.d.logic;
        if self.theorems.len() < 4 {
            let t = self.formula(3);
            let th = self.d.p.assume(t).unwrap();
            self.theorems.push(th);
            return;
        }
        let any = pick(&mut self.random, &self.theorems);
        let binary = |op: Name| move |p: &Proof, t: Tm| p.dest_binary(t, op);
        let unary = |op: Name| move |p: &Proof, t: Tm| p.dest_unary(t, op);
        let new = match self.random.below(18) {
            0 => {
                let t = self.formula(3);
                Some(self.d.p.assume(t).unwrap())
            }
            1 | 2 => {
                let b = pick(&mut self.random, &self.theorems);
                Some(self.d.conj(any, b))
            }
            3 => self.some(binary(l.and)).map(|(th, _)| self.d.conjunct1(th)),
            4 => self.some(binary(l.and)).map(|(th, _)| self.d.conjunct2(th)),
            5 | 6 => {
                let hyps = self.d.p.hyps(self.d.p.hyps_id(any)).to_vec();
                let a = if hyps.is_empty() { self.formula(1) } else { pick(&mut self.random, &hyps) };
                let a = self.d.p.named(a);
                Some(self.d.disch(a, any))
            }
            7 | 8 => self.some(binary(l.implies)).map(|(imp, (a, _))| {
                let th = self.proof_of(a);
                self.d.mp(imp, th)
            }),
            9 | 10 => {
                let v = pick(&mut self.random, &self.vars);
                (!self.free_in_hyps(v, any)).then(|| self.d.gen(v, any))
            }
            11 | 12 => self.some(unary(l.forall)).map(|(all, pred)| {
                let ty = self.d.p.dest_fun(self.d.p.type_of(pred)).unwrap().0;
                let t = if ty == self.d.p.bool_ty { self.formula(1) } else { self.var_of(ty) };
                self.d.spec(t, all)
            }),
            13 => match self.some(unary(l.not)) {
                Some((th, _)) if self.random.coin() => Some(self.d.not_elim(th)),
                _ => {
                    self.some(|p, t| p.dest_binary(t, l.implies).filter(|x| p.is_const(x.1, l.falsity))).map(|(th, _)| self.d.not_intro(th))
                }
            },
            14 => {
                let v = pick(&mut self.random, &self.vars);
                let pred = self.d.p.abs(v, self.d.p.concl(any));
                Some(self.d.exists(pred, v, any))
            }
            15 => self.some(unary(l.exists)).and_then(|(ex, pred)| self.choose(ex, pred, any)),
            16 => {
                let b = pick(&mut self.random, &self.theorems);
                let (x, y) = (self.d.disch(self.d.concl(b), any), self.d.disch(self.d.concl(any), b));
                Some(self.d.imp_antisym(y, x))
            }
            _ => self.rewrite(any),
        };
        // statements must not grow without bound
        if let Some(th) = new.filter(|&th| self.d.p.tree_size(self.d.concl(th)) < 200) {
            self.theorems.push(th);
        }
    }

    /// From `|- ?x. P x` and `any: |- q`: `|- ?x. P x /\ q`, by `CHOOSE`.
    fn choose(&mut self, ex: Thm, pred: Tm, any: Thm) -> Option<Thm> {
        let Term::Abs { var, .. } = self.d.p.term(pred) else { return None };
        if self.d.p.is_free(var, self.d.concl(any)) || self.free_in_hyps(var, any) || self.free_in_hyps(var, ex) {
            return None;
        }
        let beta = self.d.beta_conv(pred, var);
        let (_, body) = self.d.p.dest_eq(self.d.concl(beta)).unwrap();
        let th = self.d.p.assume(body).unwrap();
        let th = self.d.conj(th, any);
        let goal = self.d.p.abs(var, self.d.p.concl(th));
        let th = self.d.exists(goal, var, th);
        Some(self.d.choose(var, ex, th))
    }

    /// Rewrites the last part of a conclusion by some equation.
    fn rewrite(&mut self, any: Thm) -> Option<Thm> {
        let l = self.d.logic;
        let c = self.d.concl(any);
        let Term::App { fun, arg } = self.d.p.term(c) else { return None };
        let quantified = [l.forall, l.exists].into_iter().any(|q| self.d.p.is_const(fun, q));
        let (var, part) = match self.d.p.term(arg) {
            Term::Abs { var, body } if quantified => (Some(var), body),
            _ if self.d.p.type_of(arg) == self.d.p.bool_ty => (None, arg),
            _ => return None,
        };
        // |- part = (part /\ T), or its other direction from an equation
        let eq = match self.some(|p, t| p.dest_eq(t).filter(|x| x.0 == part)) {
            Some((eq, _)) => eq,
            None => {
                let truth = self.d.lemma(Shape::Truth);
                let th = self.d.p.assume(part).unwrap();
                let both = self.d.conj(th, truth);
                let first = self.d.p.assume(self.d.concl(both)).unwrap();
                let first = self.d.conjunct1(first);
                let eq = self.d.p.deduct(first, both).unwrap();
                if self.random.coin() {
                    eq
                } else {
                    let back = self.d.sym(eq);
                    self.d.sym(back)
                }
            }
        };
        let eq = match var {
            Some(v) if self.free_in_hyps(v, eq) => return None,
            Some(v) => self.d.p.mk_abs(v, eq).unwrap(),
            None => eq,
        };
        let eq = self.d.below(fun, eq);
        Some(self.d.p.eq_mp(eq, any).unwrap())
    }
}

#[test]
fn random_deductions_use_all_rules() {
    let (mut p, o) = random_deduction(3, 200);
    let logic = Logic::new(&mut p);
    let lemmas = Lemmas::new(&mut p, &logic);
    let used = |s: Shape| (0..p.len()).filter(|&i| lemmas.is(i, s)).count();
    for s in [Shape::Mp, Shape::Conj, Shape::Conjunct1, Shape::Disch, Shape::Spec, Shape::Gen, Shape::Exists, Shape::Choose, Shape::NotElim]
    {
        assert!(used(s) > 1, "{s:?} is missing");
    }
    assert_eq!(o.named.len(), 5);
}
