//! Tests of the parts on small terms, then of the whole pass.

use super::cost::Weights;
use super::cover::CoverOptions;
use super::generalise::Generaliser;
use super::index::{Index, Query};
use super::occurrences::Occurrences;
use super::rules::Rules;
use super::tools::*;
use super::tree::{InstanceTree, Needed, Pool, Tables};
use super::unify::*;
use super::*;
use crate::testing::{assert_same_theorems, assume_eq, count, cut, random_proof, run};
use crate::trace::write::statement_size;
use inspect::{Rule, Tm, Ty};

/// Names and types for small proofs.
struct Small {
    p: Proof,
    a: Ty,
}

impl Small {
    fn new() -> Self {
        let mut p = Proof::new();
        let n = p.name("A");
        let a = p.type_var(n);
        Small { p, a }
    }
    fn var(&mut self, s: &str, ty: Ty) -> Tm {
        let n = self.p.name(s);
        self.p.var(n, ty)
    }
    fn outline(&self, named: &[Thm]) -> Outline {
        Outline { named: named.iter().map(|&i| (i, format!("thm{i}"))).collect(), ..Outline::default() }
    }
}

/// Functions f, g and variables on type A, and metavariables.
struct Terms {
    s: Small,
    m: Metas,
    f: Tm,
    g: Tm,
}

impl Terms {
    fn new() -> Self {
        let mut s = Small::new();
        let m = Metas::new(&mut s.p);
        let fun = s.p.fun_ty(s.a, s.a);
        let fun2 = s.p.fun_ty(s.a, fun);
        let (f, g) = (s.var("f", fun2), s.var("g", fun));
        Terms { s, m, f, g }
    }
    fn meta(&mut self, i: u32) -> Tm {
        self.m.var(&mut self.s.p, i, self.s.a)
    }
    fn var(&mut self, s: &str) -> Tm {
        self.s.var(s, self.s.a)
    }
    fn f(&mut self, x: Tm, y: Tm) -> Tm {
        let fx = self.s.p.app(self.f, x);
        self.s.p.app(fx, y)
    }
    fn g(&mut self, x: Tm) -> Tm {
        self.s.p.app(self.g, x)
    }
}

#[test]
fn unification_keeps_the_sides_apart() {
    // f ?0 (g ?0) on one side and f (g ?1) ?0 on the other
    let mut t = Terms::new();
    let (m0, m1) = (t.meta(0), t.meta(1));
    let (g0, g1) = (t.g(m0), t.g(m1));
    let (a, b) = (t.f(m0, g0), t.f(g1, m0));
    let mut u = Unifier::default();
    u.start([1, 2, 0]);
    u.unify(&t.s.p, t.m, on(FIRST, a), on(SECOND, b)).unwrap();
    u.number(&mut t.s.p, t.m, &[on(FIRST, a)], [&[m0], &[m0, m1]], 100).unwrap();
    let r = u.resolve(&mut t.s.p, t.m, on(FIRST, a)).unwrap();
    // f (g ?0) (g (g ?0)), and ?0 comes from ?1 of the second side
    let gg = t.g(g0);
    assert_eq!(r, t.f(g0, gg));
    assert_eq!(u.origins, [Origin { side: SECOND, index: 1 }]);
}

#[test]
fn the_larger_premise_keeps_its_numbers() {
    // f (f ?0 ?1) (f ?2 ?2) on one side, where ?1 is bound to g ?0 of the other
    let mut t = Terms::new();
    let m = [0, 1, 2].map(|i| t.meta(i));
    let (l, r) = (t.f(m[0], m[1]), t.f(m[2], m[2]));
    let (a, b) = (t.f(l, r), t.g(m[0]));
    let mut u = Unifier::default();
    u.start([3, 1, 0]);
    u.unify(&t.s.p, t.m, on(FIRST, m[1]), on(SECOND, b)).unwrap();
    u.number(&mut t.s.p, t.m, &[on(FIRST, a)], [&m, &m[..1]], 100).unwrap();
    // ?0 and ?2 stay, and ?0 of the other side gets the number left
    let g1 = t.g(m[1]);
    let l = t.f(m[0], g1);
    assert_eq!(u.resolve(&mut t.s.p, t.m, on(FIRST, a)).unwrap(), t.f(l, r));
    let from = |side, index| Origin { side, index };
    assert_eq!(u.origins, [from(FIRST, 0), from(SECOND, 0), from(FIRST, 2)]);
    // steps for a, `f l`, l, ?1, `g ?0` and ?0, but none for `f ?0` or r
    assert_eq!(u.budget, 94);
}

#[test]
fn sizes_and_occurrences_are_those_of_the_instance() {
    // TRANS of assumptions: ?0 = ?2, ?2 = ?1 |- ?0 = ?1, at terms with y
    let mut t = Terms::new();
    let v = ["x", "y", "z"].map(|x| t.var(x));
    let (e, f) = (t.s.p.eq(v[0], v[1]), t.s.p.eq(v[1], v[2]));
    let (e, f) = (t.s.p.assume(e).unwrap(), t.s.p.assume(f).unwrap());
    let th = t.s.p.trans(e, f).unwrap();
    let mut r = Rules::new(&mut t.s.p);
    let c = Classes::build(&mut t.s.p, &mut r, &[2; 3], Select::All, Limits::default());
    let k = c.of(th);
    let gy = t.g(v[1]);
    let values = [t.f(gy, gy), t.f(v[1], v[0]), gy];
    r.subst.start_with(&t.s.p, c.vars(k), &values);
    let mut size = 0.0;
    for x in std::iter::once(c.class(k).general).chain(c.hyps(k).iter().copied()) {
        let x = r.subst.apply(&mut t.s.p, x);
        size += t.s.p.tree_size(x) as f64;
    }
    let mut o = Occurrences::default();
    assert_eq!(o.size(&t.s.p, &c, k, &values), size);
    // every metavariable occurs twice
    assert_eq!(o.count(&t.s.p, &c, k, &values, &[v[1], v[0], v[2]]), (size, vec![8.0, 2.0, 0.0]));
}

#[test]
fn unification_reports_a_clash() {
    let mut t = Terms::new();
    let (x, y) = (t.var("x"), t.var("y"));
    let (a, b) = (t.g(x), t.g(y));
    let mut u = Unifier::default();
    u.start([0, 0, 0]);
    assert!(u.unify(&t.s.p, t.m, on(FIRST, a), on(SECOND, b)).is_err());
    // a metavariable takes terms of its own type only
    u.start([1, 0, 0]);
    let m0 = t.meta(0);
    assert!(u.unify(&t.s.p, t.m, on(FIRST, m0), on(SECOND, t.g)).is_err());
}

#[test]
fn generalisation_uses_a_metavariable_again_for_equal_columns() {
    // (f (g x) x, y) and (f (g y) y, y) give (f (g ?0) ?0, y)
    let mut t = Terms::new();
    let (x, y, m0) = (t.var("x"), t.var("y"), t.meta(0));
    let (gx, gy, g0) = (t.g(x), t.g(y), t.g(m0));
    let (a, b, c) = (t.f(gx, x), t.f(gy, y), t.f(g0, m0));
    let (mut g, mut loose) = (Generaliser::default(), Loose::default());
    let r = g.run(&mut t.s.p, t.m, &mut loose, &[&[a, y], &[b, y]], 100).unwrap();
    assert_eq!(r.patterns, [c, y]);
    assert_eq!(g.values(&t.s.p, t.m, &mut loose, &r, &[b, y]), Some(vec![y]));
    assert_eq!(g.values(&t.s.p, t.m, &mut loose, &r, &[a, x]), None);
}

#[test]
fn index_finds_instances_only() {
    // f x y for closed terms x = \v. v and y = \v. (\w. w) v
    let mut s = Small::new();
    let (a, fun) = (s.a, s.p.fun_ty(s.a, s.a));
    let ty = s.p.fun_ty(fun, s.a);
    let ty = s.p.fun_ty(fun, ty);
    let v = s.p.bound(0, a);
    let x = s.p.lam(a, v);
    let y = s.p.app(x, v);
    let y = s.p.lam(a, y);
    let (f, m0, m1) = (s.var("f", ty), s.var("m0", fun), s.var("m1", fun));
    let mut apply = |a, b| {
        let g = s.p.app(f, a);
        s.p.app(g, b)
    };
    let statements = [apply(m0, m0), apply(m0, m1), apply(x, m0), apply(y, m0)];
    let queries = [apply(x, y), apply(y, y)];
    let mut index = Index::default();
    for &x in &statements {
        index.insert(&s.p, 2, x, 1);
    }
    // the mask or the group does not fit
    index.insert(&s.p, 2, statements[1], 2);
    index.insert(&s.p, 3, statements[1], 0);
    let mut loose = Loose::default();
    let mut ask = |q| {
        assert!(loose.closed(&s.p, q));
        let mut query = Query::default();
        query.start(q, 5, 1000);
        let mut found = vec![];
        assert!(index.search(&s.p, &loose, 2, &mut query, &mut |i, v| {
            found.push((i, v[1..].to_vec()));
            false
        }));
        found.sort();
        found
    };
    assert_eq!(ask(queries[0]), [(1, vec![x, y]), (2, vec![y])]);
    assert_eq!(ask(queries[1]), [(0, vec![y]), (1, vec![y, y]), (3, vec![y])]);
}

#[test]
fn common_arguments_are_given_once() {
    // twenty instances (big, x_i): one INST for `big`, then one for each
    let mut t = Terms::new();
    let mut p = Pool::default();
    let a = t.s.a;
    let root = [p.var(&mut t.s.p, 0, a), p.var(&mut t.s.p, 1, a), p.var(&mut t.s.p, 2, a)];
    let y = t.var("y");
    let (g, gg) = (t.g(y), t.f(y, y));
    let rows: Vec<Tm> = (0..20).flat_map(|i| [g, gg, t.var(&format!("y{i}"))]).collect();
    let w = Weights::default();
    let needed = Needed { width: 3, rows: &rows, root: &root, fixed: &[], occurrences: &[1.0; 3], size: 10.0, derive: None, weights: &w };
    let tree = InstanceTree::build(&mut t.s.p, &mut p, &mut Tables::default(), needed);
    assert_eq!(tree.nodes.len(), 2);
    assert_eq!(tree.args(1), [g, gg, root[2]]);
    assert!(tree.node_of.iter().all(|&n| n == Some(1)));
}

#[test]
fn classes_have_the_most_general_theorem() {
    // TRANS (ASSUME (x = y)) (ASSUME (y = z)), and the same with y = x
    let mut s = Small::new();
    let a = s.a;
    let (x, y, z) = (s.var("x", a), s.var("y", a), s.var("z", a));
    let mut ends = vec![];
    for (l, m, r) in [(x, y, z), (x, x, y)] {
        let (e, f) = (s.p.eq(l, m), s.p.eq(m, r));
        let (e, f) = (s.p.assume(e).unwrap(), s.p.assume(f).unwrap());
        ends.push(s.p.trans(e, f).unwrap());
    }
    let mut r = Rules::new(&mut s.p);
    let c = Classes::build(&mut s.p, &mut r, &[2; 6], Select::All, Limits::default());
    assert_eq!(c.of(ends[0]), c.of(ends[1]));
    let k = c.of(ends[0]);
    // ?0 = ?2, ?2 = ?1 |- ?0 = ?1, however they are numbered
    assert_eq!((c.vars(k).len(), c.hyps(k).len()), (3, 2));
    for i in ends {
        r.subst.start_with(&s.p, c.vars(k), c.values(i));
        let (hyps, concl) = (r.subst.apply_set(&mut s.p, c.hyps(k)), r.subst.apply(&mut s.p, c.class(k).general));
        assert_eq!(concl, s.p.sequent(i).1);
        assert_eq!(hyps, s.p.hyps(s.p.hyps_id(i)));
    }
}

#[test]
fn another_derivation_of_the_same_schema_is_covered() {
    // |- x = x by REFL; TRANS of two REFL proves the same schema
    let mut s = Small::new();
    let a = s.a;
    let x = s.var("x", a);
    let e = s.p.refl(x).unwrap();
    let f = s.p.trans(e, e).unwrap();
    let mut r = Rules::new(&mut s.p);
    let mut c = Classes::build(&mut s.p, &mut r, &[2; 2], Select::All, Limits::default());
    let covers = Covers::find(&mut s.p, &mut r, &mut c, &CoverOptions::default());
    assert_ne!(c.of(e), c.of(f));
    assert_eq!(covers.representative(c.of(f)), c.of(e));
    assert!(covers.get(c.of(e)).is_none());
}

/// `x = x' |- g (f (.. x)) = g (f (.. x'))` with `depth` MK_COMBs.
fn congruence(s: &mut Small, x: &str, depth: usize) -> Thm {
    let (a, fun) = (s.a, s.p.fun_ty(s.a, s.a));
    let (l, r, f) = (s.var(x, a), s.var(&format!("{x}'"), a), s.var("f", fun));
    let e = s.p.eq(l, r);
    let mut th = s.p.assume(e).unwrap();
    for _ in 0..depth {
        let f = s.p.refl(f).unwrap();
        th = s.p.mk_comb(f, th).unwrap();
    }
    th
}

#[test]
fn a_derivation_that_repeats_is_done_once() {
    let mut s = Small::new();
    let named: Vec<Thm> = ["u", "v", "w", "x", "y", "z"].iter().map(|x| congruence(&mut s, x, 10)).collect();
    let o = s.outline(&named);
    let (before, after) = run(&Lemmas, &mut Context::new(&Lemmas), &s.p, &o);
    // REFL f can be shared or not; the ten MK_COMBs come once, plus an INST
    // for all but one of the six
    assert_eq!(count(&before.proof, Rule::Comb), 60);
    assert_eq!(count(&after.proof, Rule::Comb), 10);
    assert_eq!(count(&after.proof, Rule::Inst), 5);
}

#[test]
fn lemmas_can_be_more_general_than_the_statements() {
    // f (f .. x) for three different functions f
    let mut s = Small::new();
    let fun = s.p.fun_ty(s.a, s.a);
    let mut named = vec![];
    for g in ["f", "g", "h"] {
        let th = congruence(&mut s, "x", 12);
        let (f, g) = (s.var("f", fun), s.var(g, fun));
        named.push(if f == g { th } else { s.p.inst(th, &[(f, g)]).unwrap() });
        // the same again without INST
        let a = s.a;
        let (l, r) = (s.var("p", a), s.var("q", a));
        let e = s.p.eq(l, r);
        let mut th = s.p.assume(e).unwrap();
        for _ in 0..12 {
            let g = s.p.refl(g).unwrap();
            th = s.p.mk_comb(g, th).unwrap();
        }
        named.push(th);
    }
    let o = s.outline(&named);
    let (_, after) = run(&Lemmas, &mut Context::new(&Lemmas), &s.p, &o);
    assert_eq!(count(&after.proof, Rule::Comb), 12);
}

#[test]
fn small_steps_are_not_replaced_by_inst() {
    let mut s = Small::new();
    let named: Vec<Thm> = ["u", "v", "w"].iter().map(|x| congruence(&mut s, x, 1)).collect();
    let o = s.outline(&named);
    let (before, after) = run(&Lemmas, &mut Context::new(&Lemmas), &s.p, &o);
    assert!(after.proof.len() <= before.proof.len());
}

/// `x := pair x x` forty times: the graph of the statement stays small, its
/// tree has 2^40 nodes. The pass has to work on graphs.
#[test]
fn terms_with_exponential_trees_are_no_problem() {
    let mut s = Small::new();
    let a = s.a;
    let ff = s.p.fun_ty(a, a);
    let ff = s.p.fun_ty(a, ff);
    let (x, pair) = (s.var("x", a), s.var("pair", ff));
    let px = s.p.app(pair, x);
    let double = s.p.app(px, x);
    let mut th = congruence(&mut s, "x", 5);
    for _ in 0..40 {
        th = s.p.inst(th, &[(x, double)]).unwrap();
    }
    let o = s.outline(&[th]);
    let mut state = crate::pipeline::State::new(&s.p, &o).unwrap();
    let new = Lemmas.run(&mut state.proof, &state.outline, &mut Context::new(&Lemmas)).unwrap();
    assert_eq!(state.proof.concl(new.named[0].0), state.proof.concl(state.outline.named[0].0));
}

/// `x = c40 |- r`, then `x = c39 |- r` and so on, each from the one before at
/// `pair x x`, and all of it again for `y`. All statements are small. A proof
/// without INST is shorter, but it needs the first of them at a value with
/// 2^40 leaves.
#[test]
fn statements_do_not_grow_much() {
    const N: usize = 40;
    let mut s = Small::new();
    let b = s.p.bool_ty;
    let fun = s.p.fun_ty(b, b);
    let fun = s.p.fun_ty(b, fun);
    let (x, y, r) = (s.var("x", b), s.var("y", b), s.var("r", b));
    // constants, as a theorem about a variable has instances
    let id = s.p.abs(x, x);
    let truth = s.p.eq(id, id);
    let first = s.p.abs(y, x);
    let first = s.p.abs(x, first);
    let mut constants = |name, ty, value| -> Vec<Tm> {
        let one = |k| {
            let c = s.var(&format!("{name}{k}"), ty);
            let e = s.p.eq(c, value);
            let d = s.p.define(e).unwrap();
            s.p.dest_eq(s.p.concl(d)).unwrap().0
        };
        (0..=N).map(one).collect()
    };
    let (c, pairs) = (constants("c", b, truth), constants("pair", fun, first));
    let pair = pairs[N];
    let p = &mut s.p;
    let twice = |p: &mut Proof, f, x| {
        let fx = p.app(f, x);
        p.app(fx, x)
    };
    let axiom = |p: &mut Proof, l, r| {
        let e = p.eq(l, r);
        p.axiom(e).unwrap()
    };
    // for each k: |- pair = pair', |- pair' c c = the next c
    let axioms: Vec<(Thm, Thm)> = (0..N)
        .map(|k| {
            let l = twice(p, pairs[k], c[k]);
            (axiom(p, pair, pairs[k]), axiom(p, l, c[k + 1]))
        })
        .collect();
    let l = p.eq(c[N], c[N]);
    let end = axiom(p, l, r);
    let equal = p.eq_const(b);
    let [equal, last] = [equal, c[N]].map(|t| p.refl(t).unwrap());
    let named = [x, y].map(|x| {
        // x = c40 |- (x = c40) = (c40 = c40), and that is r
        let h = assume_eq(p, x, c[N]).unwrap();
        let e = p.mk_comb(equal, h).unwrap();
        let e = p.mk_comb(e, last).unwrap();
        let e = p.trans(e, end).unwrap();
        let mut th = p.eq_mp(e, h).unwrap();
        for k in (0..N).rev() {
            let xx = twice(p, pair, x);
            th = p.inst(th, &[(x, xx)]).unwrap();
            // x = c |- pair x x = pair' c c, and that is the next c
            let h = assume_eq(p, x, c[k]).unwrap();
            let e = p.mk_comb(axioms[k].0, h).unwrap();
            let e = p.mk_comb(e, h).unwrap();
            let e = p.trans(e, axioms[k].1).unwrap();
            th = cut(p, e, th).unwrap();
        }
        th
    });
    let o = s.outline(&named);
    let (before, after) = run(&Lemmas, &mut Context::new(&Lemmas), &s.p, &o);
    let largest = |p: &Proof| (0..p.len()).map(|i| statement_size(p, i)).max().unwrap();
    assert!(largest(&before.proof) < 50 && count(&before.proof, Rule::Inst) == 2 * N);
    // most of the INST are gone
    assert!(count(&after.proof, Rule::Inst) < N / 5, "{}", count(&after.proof, Rule::Inst));
    // the limit is 10,000 nodes, but the premises of such a line can be larger
    assert!(largest(&after.proof) < 20_000, "{}", largest(&after.proof));
}

/// The estimate can be wrong by a few lines; the caller compares sizes.
#[test]
fn keeps_random_proofs_right() {
    for seed in 0..400 {
        let (p, o) = random_proof(seed, 150);
        for once in [0, 2] {
            let mut cx = Context::new(&Lemmas);
            assert!(cx.set("once", Value::Int(once)));
            let mut before = crate::pipeline::State::new(&p, &o).unwrap();
            let after = before.apply(&Lemmas, &mut cx).unwrap();
            assert_same_theorems(&before, &after);
        }
    }
}

#[test]
fn random_proofs_do_not_get_much_longer() {
    let (mut before, mut after) = (0, 0);
    for seed in 0..300 {
        let (p, o) = random_proof(seed, 400);
        let (b, a) = crate::testing::check(&Lemmas, &p, &o);
        assert!(a <= b + b / 10 + 3, "seed {seed}: {b} -> {a}");
        before += b;
        after += a;
    }
    assert!(after < before, "{before} -> {after}");
}

#[test]
fn threads_do_not_change_the_result() {
    for seed in 0..5 {
        let (p, o) = random_proof(seed, 3000);
        let traces = [1, 3].map(|threads| {
            let mut cx = Context::new(&Lemmas);
            cx.threads = threads;
            let s = crate::pipeline::State::new(&p, &o).unwrap().apply(&Lemmas, &mut cx).unwrap();
            let mut bytes = vec![];
            crate::trace::write::write(&s.proof, &s.outline, None, &mut bytes).unwrap();
            bytes
        });
        assert!(traces[0] == traces[1]);
    }
}
