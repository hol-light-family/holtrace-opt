//! Integration tests for term operations and inference rules.

use inspect::{Proof, Rule, Term, Tm, Ty};

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        (self.0 >> 33) as usize % n
    }
    fn of<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len())]
    }
}

struct Pool {
    p: Proof,
    r: Random,
    tyvars: Vec<Ty>,
    types: Vec<Ty>,
    vars: Vec<Tm>,
    terms: Vec<Tm>,
}

impl Pool {
    /// Few names at few types, so that capture and clashes are frequent.
    fn new(seed: u64) -> Pool {
        let mut p = Proof::new();
        let mut r = Random(seed * 7919 + 1);
        let tyvars: Vec<Ty> = ["A", "B"]
            .iter()
            .map(|s| {
                let n = p.name(s);
                p.type_var(n)
            })
            .collect();
        let mut types = vec![tyvars[0], tyvars[1], p.bool_ty];
        for i in 0..2 {
            types.push(p.fun_ty(types[i], types[1 - i]));
        }
        let mut vars = vec![];
        for s in ["x", "x'", "y"] {
            let n = p.name(s);
            for &y in &types {
                vars.push(p.var(n, y));
            }
        }
        let mut terms = vars.clone();
        while terms.len() < 60 {
            let t = r.of(&terms);
            let u = r.of(&terms);
            let v = r.of(&vars);
            let new = match r.below(4) {
                0 if p.app_fits(t, u) => p.app(t, u),
                1 if p.type_of(t) == p.type_of(u) => p.eq(t, u),
                _ => p.abs(v, t),
            };
            if p.tree_size(new) < 60 {
                terms.push(new);
            }
        }
        Pool { p, r, tyvars, types, vars, terms }
    }
    fn of_type(&mut self, y: Ty) -> Tm {
        let v: Vec<Tm> = self.terms.iter().copied().filter(|&t| self.p.type_of(t) == y).collect();
        self.r.of(&v)
    }
}

#[test]
fn named_and_nameless_substitution_agree() {
    for seed in 0..300 {
        let mut g = Pool::new(seed);
        for _ in 0..40 {
            let t = g.r.of(&g.terms.clone());
            let pairs: Vec<(Tm, Tm)> = (0..1 + g.r.below(3))
                .map(|_| {
                    let v = g.r.of(&g.vars);
                    (v, g.of_type(g.p.type_of(v)))
                })
                .collect();
            let s = g.p.subst(&pairs, t);
            // the nameless version gives the same alpha class
            let nameless: Vec<_> = pairs.iter().map(|&(v, s)| (v, g.p.alpha(s))).collect();
            let a = g.p.alpha(t);
            let a = g.p.subst_nameless(&nameless, a);
            assert_eq!(a, g.p.alpha(s), "seed {seed}");
        }
    }
}

#[test]
fn named_and_nameless_type_instantiation_agree() {
    for seed in 0..300 {
        let mut g = Pool::new(seed);
        for _ in 0..40 {
            let t = g.r.of(&g.terms.clone());
            let pairs: Vec<(Ty, Ty)> = (0..1 + g.r.below(2)).map(|_| (g.r.of(&g.tyvars), g.r.of(&g.types))).collect();
            let s = g.p.subst_types(&pairs, t);
            let a = g.p.alpha(t);
            let a = g.p.subst_types_nameless(&pairs, a);
            assert_eq!(a, g.p.alpha(s), "seed {seed}");
        }
    }
}

#[test]
fn alpha_conversion_and_free_variables_agree() {
    for seed in 0..300 {
        let mut g = Pool::new(seed);
        for &t in &g.terms.clone() {
            let u = g.r.of(&g.terms.clone());
            let a = g.p.alpha(t);
            let b = g.p.alpha(u);
            assert_eq!(g.p.alpha_eq(t, u), a == b);
            let n = g.p.named(a);
            assert_eq!(g.p.alpha(n), a);
            let mut free = vec![];
            g.p.free_vars(a, &mut free);
            // names add bound variables, and lose no free one
            let mut mentioned = vec![];
            g.p.mentioned_vars(t, &mut mentioned);
            assert!(free.iter().all(|v| mentioned.contains(v)));
            for &v in &g.vars {
                let present = free.contains(&v);
                assert_eq!((g.p.is_free(v, t), g.p.is_free(v, a)), (present, present));
            }
            // renaming the bound variable of an abstraction by hand
            if let Term::Lam { body, .. } = g.p.term(a) {
                let Term::Abs { var, body: b } = g.p.term(t) else { panic!() };
                let opened = g.p.open(body, var);
                assert_eq!(opened, g.p.alpha(b));
                assert_eq!(g.p.close(var, opened), a);
            }
        }
    }
}

#[test]
fn rules_refuse_what_they_must() {
    let mut p = Proof::new();
    let (x, y) = (p.name("x"), p.name("y"));
    let (x, y) = (p.var(x, p.bool_ty), p.var(y, p.bool_ty));
    let xy = p.eq(x, y);
    let hyp = p.assume(xy).unwrap();
    assert!(p.mk_abs(x, hyp).is_err(), "variable free in a hypothesis");
    assert!(p.mk_abs(xy, hyp).is_err(), "not a variable");
    let r = p.refl(x).unwrap();
    assert!(p.eq_mp(hyp, r).is_err());
    assert!(p.trans(hyp, hyp).is_err());
    assert!(p.mk_comb(hyp, r).is_err(), "bool is no function");
    assert!(p.inst(r, &[(xy, x)]).is_err());
    let f = p.abs(x, y);
    assert!(p.beta(f).is_err());
    let t = p.app(f, y);
    assert!(p.beta(t).is_err(), "only the bound variable itself");
    let l = p.alpha(f);
    assert!(p.refl(l).is_err(), "nameless terms are no arguments");
    assert!(p.assume(f).is_err(), "not a proposition");
    assert!(p.infer(Rule::Axiom, &[x]).is_err());
    assert!(p.infer(Rule::Refl, &[]).is_err());
    assert!(p.infer(Rule::Inst, &[]).is_err());
}

#[test]
fn definitions_are_checked() {
    let mut p = Proof::new();
    let b = p.bool_ty;
    let (c, x) = (p.name("c"), p.name("x"));
    let (cv, xv) = (p.var(c, b), p.var(x, b));
    let open = p.eq(cv, xv);
    assert!(p.define(open).is_err(), "not closed");
    // c = ((\x:A. x) = (\x. x)) has a type variable that c has not
    let a = p.name("A");
    let a = p.type_var(a);
    let v = p.var(x, a);
    let id = p.abs(v, v);
    let e = p.eq(id, id);
    let bad = p.eq(cv, e);
    assert!(p.define(bad).is_err(), "type variables");
    let id = p.abs(xv, xv);
    let e = p.eq(id, id);
    let good = p.eq(cv, e);
    assert!(p.constant(c, b).is_err());
    let mut q = p.clone();
    assert!(q.temporarily(|q| q.define(good).unwrap()).is_err(), "definitions stay");
    let n = p.len();
    p.temporarily(|p| p.refl(good).unwrap()).unwrap();
    assert_eq!(p.len(), n);
    p.define(good).unwrap();
    assert!(p.constant(c, b).is_ok());
    assert!(p.define(good).is_err(), "defined twice");
}

/// HOL Light's `vsubst` looks at the type of every pair before it uses the
/// first pair for a variable.
#[test]
fn inst_checks_the_pairs_it_leaves_out() {
    let mut p = Proof::new();
    let a = p.name("A");
    let a = p.type_var(a);
    let [x, y, z] = ["x", "y", "z"].map(|n| p.name(n));
    let (x, y, z) = (p.var(x, p.bool_ty), p.var(y, p.bool_ty), p.var(z, a));
    let th = p.assume(x).unwrap();
    assert!(p.inst(th, &[(x, z), (x, y)]).is_err());
    assert!(p.inst(th, &[(x, y), (x, z)]).is_err(), "x:bool := z:A in the second pair");
}

/// `INST [x:=z; x:=y]` on `|- (\y. y = x) = (\y. y = x)`: only the first pair
/// counts, but because of the second one HOL Light renames y.
#[test]
fn inst_as_given_can_rename_for_a_later_pair() {
    let mut renamed = 0;
    for seed in 0..300 {
        let mut g = Pool::new(seed);
        for _ in 0..40 {
            // below a binder v that the body mentions, a pair that is left out
            // replaces x by v
            let (t, v, x) = (g.r.of(&g.terms.clone()), g.r.of(&g.vars), g.r.of(&g.vars));
            if g.p.type_of(v) != g.p.type_of(x) {
                continue;
            }
            let e = g.p.eq(v, x);
            let (e, t) = (g.p.eq(e, e), g.p.eq(t, t));
            let t = g.p.eq(e, t);
            let t = g.p.abs(v, t);
            let th = g.p.refl(t).unwrap();
            let args = [th, x, g.of_type(g.p.type_of(x)), x, v];
            let first = g.p.infer(Rule::Inst, &args).unwrap();
            let i = g.p.inst_as_given(&args).unwrap();
            renamed += (g.p.concl(i) != g.p.concl(first)) as u32;
        }
    }
    assert!(renamed > 10, "{renamed}");
}

/// INST with the pairs in another order says the same, so `infer_like` may
/// take the result over. With other pairs it may not.
#[test]
fn the_order_of_inst_pairs_makes_no_difference() {
    let mut other = 0;
    for seed in 0..300 {
        let mut g = Pool::new(seed);
        // an equation, with many variables
        let largest = |g: &mut Pool| (0..8).map(|_| g.r.of(&g.terms)).max_by_key(|&t| g.p.tree_size(t)).unwrap();
        let t = largest(&mut g);
        let t = g.p.eq(t, t);
        let th = g.p.assume(t).unwrap();
        let mut vars = vec![g.vars[0]];
        g.p.mentioned_vars(t, &mut vars);
        for _ in 0..20 {
            let mut pairs: Vec<(Tm, Tm)> = vec![];
            for _ in 0..5 {
                let v = g.r.of(&vars);
                if pairs.iter().all(|p| p.0 != v) {
                    pairs.push((v, g.of_type(g.p.type_of(v))));
                }
            }
            let old = g.p.inst(th, &pairs).unwrap();
            let k = g.r.below(pairs.len());
            pairs.rotate_left(k);
            pairs.swap(0, k);
            if g.r.below(3) == 0 {
                pairs[k].1 = g.of_type(g.p.type_of(pairs[k].0));
            }
            let args: Vec<u32> = std::iter::once(th).chain(pairs.iter().flat_map(|p| [p.0, p.1])).collect();
            let new = g.p.infer_like(old, Rule::Inst, &args, |_, _| None).unwrap();
            let derived = g.p.infer(Rule::Inst, &args).unwrap();
            assert_eq!((g.p.hyps_id(new), g.p.concl(new)), (g.p.hyps_id(derived), g.p.concl(derived)), "seed {seed}");
            assert_eq!(g.p.args(new), args);
            other += (g.p.concl(new) != g.p.concl(old)) as u32;
        }
    }
    assert!(other > 500, "{other}");
}
