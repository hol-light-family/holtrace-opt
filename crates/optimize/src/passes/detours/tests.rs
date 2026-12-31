//! Every test compares a proof with a detour with the direct one.

use super::Detours;
use crate::analysis::Shape;
use crate::outline::Outline;
use crate::pass::Context;
use crate::testing::logic::{random_deduction, Deduction};
use crate::testing::{check, fuzz, fuzz_on, run};
use inspect::{Rule, Term, Thm, Tm};

/// The number of steps for a theorem before and after the pass, without the
/// axiom and the definitions, which always stay.
fn steps(d: &Deduction, th: Thm) -> (u32, u32) {
    let o = Outline { named: vec![(th, "goal".into())], ..Outline::default() };
    let (before, after) = check(&Detours, &d.p, &o);
    let definitions = (0..d.p.len()).filter(|&i| d.p.rule(i).is_definition()).count() as u32;
    (before - definitions, after - definitions)
}

/// The pass must make the proof as short as it makes the direct one.
fn assert_finds(d: &Deduction, detour: Thm, direct: Thm) {
    let ((before, after), (_, goal)) = (steps(d, detour), steps(d, direct));
    assert!(before > goal, "there is no detour: {before} steps");
    assert!(after <= goal, "{after} steps instead of {goal}");
}

/// Theorems `p |- p` for propositions with these names and a prime. Without
/// it, the proofs of the lemmas would have theorems like
/// `p, p ==> q |- p /\ q`, too.
fn assume<const N: usize>(d: &mut Deduction, names: [&str; N]) -> [Thm; N] {
    names.map(|s| {
        let s = d.p.name(&format!("{s}'"));
        let t = d.p.var(s, d.p.bool_ty);
        d.p.assume(t).unwrap()
    })
}

/// Variables `x: A` and `P: A -> bool`, with a prime as well.
fn predicate(d: &mut Deduction) -> (Tm, Tm) {
    let [a, x, p] = ["A", "x'", "P'"].map(|s| d.p.name(s));
    let a = d.p.type_var(a);
    let ty = d.p.fun_ty(a, d.p.bool_ty);
    (d.p.var(x, a), d.p.var(p, ty))
}

/// `|- p /\ q`, from the hypotheses `p ==> q` and p.
fn both(d: &mut Deduction, p: Thm, q: Thm) -> Thm {
    let imp = d.disch(d.concl(p), q);
    let imp = d.p.assume(d.concl(imp)).unwrap();
    let q = d.mp(imp, p);
    d.conj(p, q)
}

#[test]
fn keeps_random_proofs_right() {
    fuzz(&Detours, 0..300, 150, 0);
    // a lemma without its hypotheses can cost some steps before it pays off
    fuzz_on(&Detours, 0..300, |seed| random_deduction(seed, 60), 40);
}

#[test]
fn conjunct_of_conj() {
    let mut d = Deduction::default();
    let [p, q] = assume(&mut d, ["p", "q"]);
    let (a, b) = (both(&mut d, p, q), both(&mut d, q, p));
    let th = d.conj(a, b);
    let (first, second) = (d.conjunct1(th), d.conjunct2(th));
    assert_finds(&d, first, a);
    assert_finds(&d, second, b);
}

#[test]
fn mp_of_disch() {
    let mut d = Deduction::default();
    let [p, q] = assume(&mut d, ["p", "q"]);
    let th = both(&mut d, p, q);
    let imp = d.disch(d.concl(p), th);
    let same = d.mp(imp, p);
    assert_finds(&d, same, th);
    // with another proof of p
    let fact = both(&mut d, q, p);
    let fact = d.conjunct2(fact);
    let (detour, direct) = (d.mp(imp, fact), d.cut(fact, th));
    assert_finds(&d, detour, direct);
    // with a premise that `th` does not need
    let [r] = assume(&mut d, ["r"]);
    let imp = d.disch(d.concl(r), th);
    let detour = d.mp(imp, r);
    assert_finds(&d, detour, th);
}

#[test]
fn spec_of_gen() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    let px = d.p.app(pred, x);
    let th = d.p.assume(px).unwrap();
    let th = d.conj(th, th);
    let imp = d.disch(px, th);
    let all = d.gen(x, imp);
    let y = d.p.primed(x);
    let detour = d.spec(y, all);
    let detour = d.undisch(detour);
    let direct = d.p.inst(th, &[(x, y)]).unwrap();
    assert_finds(&d, detour, direct);
}

#[test]
fn not_elim_of_not_intro() {
    let mut d = Deduction::default();
    let [p] = assume(&mut d, ["p"]);
    let concl = d.concl(p);
    let falsity = d.logic.refutes(&mut d.p, concl).unwrap();
    let falsity = d.p.assume(falsity).unwrap();
    let falsity = d.undisch(falsity);
    let imp = d.disch(d.concl(p), falsity);
    let th = d.not_intro(imp);
    let th = d.not_elim(th);
    let th = d.mp(th, p);
    assert_finds(&d, th, falsity);
}

#[test]
fn choose_of_exists() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    let [q] = assume(&mut d, ["q"]);
    let y = d.p.primed(x);
    let (px, py) = (d.p.app(pred, x), d.p.app(pred, y));
    // |- P y from q and q ==> P y
    let fact = d.p.assume(py).unwrap();
    let fact = both(&mut d, q, fact);
    let fact = d.conjunct2(fact);
    let abs = d.p.abs(x, px);
    let ex = d.exists(abs, y, fact);
    // P x |- ?x. P x /\ P x
    let th = d.p.assume(px).unwrap();
    let th = d.conj(th, th);
    let goal = d.p.abs(x, d.p.concl(th));
    let th = d.exists(goal, x, th);
    let detour = d.choose(x, ex, th);
    // the lemmas are about (\x. P x) y, so there are steps from P y and back
    let beta = d.beta_conv(abs, y);
    let there = d.sym(beta);
    let there = d.p.eq_mp(there, fact).unwrap();
    let back = d.p.assume(d.concl(there)).unwrap();
    let back = d.p.eq_mp(beta, back).unwrap();
    let direct = d.p.inst(th, &[(x, y)]).unwrap();
    let direct = d.cut(back, direct);
    let direct = d.cut(there, direct);
    assert_finds(&d, detour, direct);
}

/// `?x. b |- ?x. b`
fn assume_exists(d: &mut Deduction, x: Tm, b: Tm) -> Thm {
    let abs = d.p.abs(x, b);
    let ex = d.logic.quantifier(&mut d.p, d.logic.exists, abs).unwrap();
    d.p.assume(ex).unwrap()
}

/// `|- ?x. b`, from `th: |- b`.
fn exists_at(d: &mut Deduction, x: Tm, th: Thm) -> Thm {
    let abs = d.p.abs(x, d.concl(th));
    d.exists(abs, x, th)
}

#[test]
fn choose_takes_the_choice_operator() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    let px = d.p.app(pred, x);
    let ex = assume_exists(&mut d, x, px);
    // fact: ?x. P x |- (\x. P x) (@x. P x)
    let abs = d.p.abs(x, px);
    let beta = d.beta_conv(abs, x);
    let px = d.p.assume(px).unwrap();
    let there = d.sym(beta);
    let there = d.p.eq_mp(there, px).unwrap();
    let choice = d.lemma(Shape::Select);
    let choice = d.spec(abs, choice);
    let choice = d.spec(x, choice);
    let fact = d.mp(choice, there);
    let fact = d.choose(x, ex, fact);
    let Term::App { arg: chosen, .. } = d.p.term(d.concl(fact)) else { panic!() };
    // (\x. P x) x |- P x
    let back = d.p.assume(d.concl(there)).unwrap();
    let back = d.p.eq_mp(beta, back).unwrap();

    let (mut detour, mut direct) = (fact, fact);
    for q in assume(&mut d, ["q", "r", "s"]) {
        let th = d.conj(px, q);
        let th = exists_at(&mut d, x, th);
        let by_choose = d.choose(x, ex, th);
        detour = d.conj(detour, by_choose);
        let th = d.cut(back, th);
        let th = d.p.inst(th, &[(x, chosen)]).unwrap();
        let by_choice = d.cut(fact, th);
        direct = d.conj(direct, by_choice);
    }
    assert_finds(&d, detour, direct);
}

/// Every witness contains the whole fact, but they do not pile up.
#[test]
fn nested_witnesses_do_not_make_terms_larger() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    let y = d.p.primed(x);
    let vars = [x, y, d.p.primed(y)];
    // b: P x /\ P x' /\ P x'', eight times
    let [a, b, c] = vars.map(|v| {
        let t = d.p.app(pred, v);
        d.p.assume(t).unwrap()
    });
    let b = d.conj(a, b);
    let b = d.conj(b, c);
    let b = (0..3).fold(b, |th, _| d.conj(th, th));
    let mut fact = d.p.assume(d.concl(b)).unwrap();
    let mut th = d.conj(fact, fact);
    for v in vars {
        th = exists_at(&mut d, v, th);
    }
    for v in vars {
        let b = d.concl(fact);
        fact = assume_exists(&mut d, v, b);
        th = d.choose(v, fact, th);
    }
    let o = Outline { named: vec![(th, "goal".into())], ..Outline::default() };
    let (before, after) = run(&Detours, &mut Context::new(&Detours), &d.p, &o);
    let [before, after] = [before.proof, after.proof].map(|p| {
        let largest = |i| p.hyps(p.hyps_id(i)).iter().chain([&p.concl(i)]).map(|&t| p.tree_size(t)).max();
        (0..p.len()).filter_map(largest).max()
    });
    assert!(after <= before, "{before:?} -> {after:?}");
}

#[test]
fn an_instance_of_an_assumption_is_an_assumption() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    let y = d.p.primed(x);
    let (px, py) = (d.p.app(pred, x), d.p.app(pred, y));
    let th = d.p.assume(px).unwrap();
    let imp = d.disch(px, th);
    let all = d.gen(x, imp);
    let detour = d.spec(y, all);
    let detour = d.undisch(detour);
    let direct = d.p.assume(py).unwrap();
    assert_finds(&d, detour, direct);
}

#[test]
fn implications_become_equations() {
    let mut d = Deduction::default();
    let [p, q] = assume(&mut d, ["p", "q"]);
    let (a, b) = (both(&mut d, p, q), both(&mut d, q, p));
    let (a, b) = (d.conjunct2(a), d.conjunct2(b));
    let (there, back) = (d.disch(d.concl(p), a), d.disch(d.concl(q), b));
    let detour = d.imp_antisym(there, back);
    let direct = d.p.deduct(b, a).unwrap();
    assert_finds(&d, detour, direct);
}

#[test]
fn eqt_intro_uses_truth() {
    let mut d = Deduction::default();
    let [p] = assume(&mut d, ["p"]);
    let detour = d.eqt_intro(p);
    let truth = d.lemma(Shape::Truth);
    let direct = d.p.deduct(p, truth).unwrap();
    assert_finds(&d, detour, direct);
}

#[test]
fn mp_goes_through_rewriting() {
    let mut d = Deduction::default();
    let [p, q, r] = assume(&mut d, ["p", "q", "r"]);
    let th = both(&mut d, p, q);
    let imp = d.disch(d.concl(p), th);
    // p /\ q = r
    let eq = d.p.eq(d.p.concl(th), d.p.concl(r));
    let eq = d.p.assume(eq).unwrap();
    let Term::App { fun, .. } = d.p.term(d.concl(imp)) else { unreachable!() };
    let below = d.below(fun, eq);
    let imp = d.p.eq_mp(below, imp).unwrap();
    let detour = d.mp(imp, p);
    let direct = d.p.eq_mp(eq, th).unwrap();
    assert_finds(&d, detour, direct);
    assert_eq!(d.p.rule(direct), Rule::EqMp);
}

#[test]
fn a_lemma_is_taken_apart_once() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    // !x. P x ==> ~~P x
    let px = d.p.app(pred, x);
    let not = d.logic.not(&mut d.p, px).unwrap();
    let not = d.logic.not(&mut d.p, not).unwrap();
    let imp = d.logic.implies(&mut d.p, px, not).unwrap();
    let all = d.p.abs(x, imp);
    let all = d.logic.quantifier(&mut d.p, d.logic.forall, all).unwrap();
    let lemma = d.p.assume(all).unwrap();
    let general = d.spec(x, lemma);
    let general = d.undisch(general);
    let (mut detour, mut direct) = (general, general);
    let mut y = x;
    for _ in 0..5 {
        y = d.p.primed(y);
        let th = d.spec(y, lemma);
        let th = d.undisch(th);
        detour = d.conj(detour, th);
        let th = d.p.inst(general, &[(x, y)]).unwrap();
        direct = d.conj(direct, th);
    }
    assert_finds(&d, detour, direct);
}

/// `|- p1 /\ .. /\ p12`, where each p is a hypothesis.
fn many_facts(d: &mut Deduction) -> (Vec<Thm>, Thm) {
    let facts: Vec<Thm> = (0..12).flat_map(|i| assume(d, [&format!("p{i}")])).collect();
    let all = facts.iter().copied().reduce(|a, b| d.conj(a, b)).unwrap();
    (facts, all)
}

/// Proves each of the facts, which are hypotheses of `th`, from `q /\ fact`.
fn prove_facts(d: &mut Deduction, q: Thm, facts: &[Thm], th: Thm) -> Thm {
    facts.iter().fold(th, |th, &p| {
        let pair = d.conj(q, p);
        let pair = d.p.assume(d.concl(pair)).unwrap();
        let lemma = d.conjunct2(pair);
        d.cut(lemma, th)
    })
}

#[test]
fn clauses_share_the_steps_around_them() {
    let mut d = Deduction::default();
    let (facts, all) = many_facts(&mut d);
    // every clause `p /\ all` has all p as hypotheses
    let clauses: Vec<Thm> = facts.iter().map(|&p| d.conj(p, all)).collect();
    let th = clauses.into_iter().reduce(|a, b| d.conj(b, a)).unwrap();
    // each p is proved once, for all clauses
    let [q] = assume(&mut d, ["q"]);
    let mut th = prove_facts(&mut d, q, &facts, th);
    let mut parts = vec![];
    for _ in 1..facts.len() {
        parts.push(d.conjunct1(th));
        th = d.conjunct2(th);
    }
    let goal = parts.into_iter().fold(th, |a, b| d.conj(a, b));
    let (before, after) = steps(&d, goal);
    assert!(after <= before, "{after} steps instead of {before}");
}

/// The same for a theorem `q ==> clauses` with several uses. If `MP` and
/// `DISCH` cancel, all of them are uses of the clauses.
#[test]
fn clauses_share_the_steps_below_disch() {
    let mut d = Deduction::default();
    let (facts, all) = many_facts(&mut d);
    let [q, r, s, t] = assume(&mut d, ["q", "r", "s", "t"]);
    // q /\ (q /\ all), from an assumption and not by CONJ
    let clauses = d.conj(q, all);
    let clauses = d.conj(q, clauses);
    let clauses = d.disch(d.concl(all), clauses);
    let clauses = d.p.assume(d.concl(clauses)).unwrap();
    let clauses = d.mp(clauses, all);
    let th = prove_facts(&mut d, r, &facts, clauses);
    let imp = d.disch(d.concl(q), th);
    // a clause for q = r, one for s, and one for t
    let clause = |d: &mut Deduction, th, k| match k {
        0 => d.conjunct1(th),
        1 => d.conjunct2(th),
        _ => {
            let th = d.conjunct2(th);
            d.conjunct2(th)
        }
    };
    let (mut detour, mut direct) = (q, q);
    for (k, p) in [r, s, t].into_iter().enumerate() {
        let pair = [(d.concl(q), d.concl(p))];
        let i = d.p.inst(imp, &pair).unwrap();
        let i = d.mp(i, p);
        let i = clause(&mut d, i, k);
        detour = d.conj(detour, i);
        let i = d.p.inst(th, &pair).unwrap();
        let i = clause(&mut d, i, k);
        direct = d.conj(direct, i);
    }
    assert_finds(&d, detour, direct);
}

/// `x: A`, `x: B`, `P x` for the first and `Q x` for the second.
fn two_types(d: &mut Deduction) -> (Tm, Tm, Tm, Tm) {
    let (x, pred) = predicate(d);
    let Term::Var { name, .. } = d.p.term(x) else { unreachable!() };
    let [b, q] = ["B", "Q"].map(|s| d.p.name(s));
    let b = d.p.type_var(b);
    let xb = d.p.var(name, b);
    let ty = d.p.fun_ty(b, d.p.bool_ty);
    let q = d.p.var(q, ty);
    let (px, qx) = (d.p.app(pred, x), d.p.app(q, xb));
    (x, xb, px, qx)
}

/// GEN (x:A), then INST_TYPE [A := B] where `x:B` is free: the generalised
/// variable must be renamed before the types are.
#[test]
fn generalised_variable_meets_another_after_inst_type() {
    let mut d = Deduction::default();
    let (x, xb, px, qx) = two_types(&mut d);
    let (a, b) = (d.p.type_of(x), d.p.type_of(xb));
    let (p, q) = (d.p.assume(px).unwrap(), d.p.assume(qx).unwrap());
    let th = d.conj(p, q);
    let imp = d.disch(px, th);
    let all = d.gen(x, imp);
    let all = d.p.inst_type(all, &[(a, b)]).unwrap();
    let y = d.p.primed(xb);
    let detour = d.spec(y, all);
    let detour = d.undisch(detour);
    let z = d.p.primed(x);
    let direct = d.p.inst(th, &[(x, z)]).unwrap();
    let direct = d.p.inst_type(direct, &[(a, b)]).unwrap();
    assert_eq!(d.p.sequent(direct), d.p.sequent(detour));
    assert_finds(&d, detour, direct);
}

/// INST [x:A := z:A], then INST_TYPE [A := B] where `x:B` is free: the types
/// cannot be done first.
#[test]
fn replaced_variable_meets_another_after_inst_type() {
    let mut d = Deduction::default();
    let (x, xb, px, qx) = two_types(&mut d);
    let (a, b) = (d.p.type_of(x), d.p.type_of(xb));
    let (p, q) = (d.p.assume(px).unwrap(), d.p.assume(qx).unwrap());
    let th = d.conj(p, q);
    let [r] = assume(&mut d, ["r"]);
    let pair = d.conj(th, r);
    let z = d.p.primed(x);
    let step = |d: &mut Deduction, th| {
        let th = d.p.inst(th, &[(x, z)]).unwrap();
        d.p.inst_type(th, &[(a, b)]).unwrap()
    };
    let detour = step(&mut d, pair);
    let detour = d.conjunct1(detour);
    let direct = step(&mut d, th);
    assert_finds(&d, detour, direct);
}

/// From `c /\ (!x. (\z. P z) x)`, assumed: `!x. (\z. P z) x`, and the same
/// with the body reduced by rewriting.
fn rewritten_body(d: &mut Deduction, c: Tm, x: Tm, px: Tm) -> (Thm, Thm, Tm) {
    let z = d.p.primed(x);
    let pz = d.p.subst(&[(x, z)], px);
    let pred = d.p.abs(z, pz);
    let redex = d.p.app(pred, x);
    let all = d.p.abs(x, redex);
    let all = d.logic.quantifier(&mut d.p, d.logic.forall, all).unwrap();
    let both = d.logic.and(&mut d.p, c, all).unwrap();
    let both = d.p.assume(both).unwrap();
    let all = d.conjunct2(both);
    let eq = d.beta_conv(pred, x);
    let eq = d.p.mk_abs(x, eq).unwrap();
    let Term::App { fun, .. } = d.p.term(d.concl(all)) else { unreachable!() };
    let eq = d.below(fun, eq);
    let new = d.p.eq_mp(eq, all).unwrap();
    (all, new, pred)
}

/// `Q x |- !x. P x` with a rewritten body: x is not generic in the theorem.
#[test]
fn spec_of_a_rewritten_body_renames_the_variable() {
    let mut d = Deduction::default();
    let (x, pred) = predicate(&mut d);
    let q = d.p.name("Q");
    let q = d.p.var(q, d.p.type_of(pred));
    let (px, qx) = (d.p.app(pred, x), d.p.app(q, x));
    let (all, new, pred) = rewritten_body(&mut d, qx, x, px);
    let y = d.p.primed(x);
    let y = d.p.primed(y);
    let detour = d.spec(y, new);
    let direct = d.spec(y, all);
    let eq = d.beta_conv(pred, y);
    let direct = d.p.eq_mp(eq, direct).unwrap();
    assert_finds(&d, detour, direct);
}

/// The same, and then INST_TYPE [A := B] where `x: B` is free.
#[test]
fn rewritten_variable_meets_another_after_inst_type() {
    let mut d = Deduction::default();
    let (x, xb, px, qx) = two_types(&mut d);
    let types = [(d.p.type_of(x), d.p.type_of(xb))];
    let (all, new, pred) = rewritten_body(&mut d, qx, x, px);
    let y = d.p.primed(xb);
    let detour = d.p.inst_type(new, &types).unwrap();
    let detour = d.spec(y, detour);
    let direct = d.p.inst_type(all, &types).unwrap();
    let direct = d.spec(y, direct);
    let pred = d.p.subst_types(&types, pred);
    let eq = d.beta_conv(pred, y);
    let direct = d.p.eq_mp(eq, direct).unwrap();
    assert_finds(&d, detour, direct);
}
