//! Facts about the logic of `hol.rs` alone: one lemma for each rule, more
//! hypotheses do no harm, all that is provable is well typed, and a larger
//! theory proves more. Not trusted.
use crate::hol::Theory;
use crate::hol::*;
use crate::trace::syntax_facts::*;
use crate::trace::syntax::*;
use vstd::prelude::*;
verus! {

pub open spec fn instance(g: Ty, t: Ty) -> bool { exists|s: spec_fn(Name) -> Ty| t == #[trigger] subst_ty(s, g) }
pub open spec fn is_free(n: Name, ty: Ty, t: Term) -> bool
    decreases t
{
    match t {
        Term::Free(m, y) => m == n && y == ty,
        Term::App(f, x) => is_free(n, ty, *f) || is_free(n, ty, *x),
        Term::Lam(_, b) => is_free(n, ty, *b),
        _ => false,
    }
}
// ---------------------------------------------------------------- the rules, one by one
// `closed_under_rules` in parts, each hidden, so that the solver sees only those it needs.
/// AXIOM
#[verifier::opaque]
pub open spec fn rule_axiom(T: Theory, P: Judgement) -> bool {
    forall|c: Term| #[trigger] T.axioms.contains(c) ==> P(Set::empty(), c)
}
/// REFL
#[verifier::opaque]
pub open spec fn rule_refl(T: Theory, P: Judgement) -> bool {
    forall|t: Term, ty: Ty| #[trigger] has_type(T, t, ty) ==> P(Set::empty(), eq(ty, t, t))
}
/// TRANS
#[verifier::opaque]
pub open spec fn rule_trans(T: Theory, P: Judgement) -> bool {
    forall|g: Set<Term>, h: Set<Term>, ty: Ty, l: Term, m: Term, r: Term|
        #[trigger] P(g, eq(ty, l, m)) && #[trigger] P(h, eq(ty, m, r)) ==> P(g + h, eq(ty, l, r))
}
/// MK_COMB
#[verifier::opaque]
pub open spec fn rule_mk_comb(T: Theory, P: Judgement) -> bool {
    forall|g: Set<Term>, h: Set<Term>, a: Ty, b: Ty, f: Term, f2: Term, x: Term, x2: Term|
        #[trigger] P(g, eq(fun_ty(a, b), f, f2)) && #[trigger] P(h, eq(a, x, x2)) ==> P(g + h, eq(b, app(f, x), app(f2, x2)))
}
/// ABS
#[verifier::opaque]
pub open spec fn rule_abs(T: Theory, P: Judgement) -> bool {
    forall|h: Set<Term>, n: Name, a: Ty, b: Ty, l: Term, r: Term|
        #[trigger] P(h, eq(b, l, r)) && is_type(T, a) && (forall|p: Term| #[trigger] h.contains(p) ==> !is_free(n, a, p))
        ==> P(h, #[trigger] eq(fun_ty(a, b), lam(n, a, l), lam(n, a, r)))
}
/// BETA
#[verifier::opaque]
pub open spec fn rule_beta(T: Theory, P: Judgement) -> bool {
    forall|n: Name, a: Ty, b: Ty, t: Term|
        is_type(T, a) && #[trigger] has_type(T, t, b) ==> P(Set::empty(), #[trigger] eq(b, app(lam(n, a, t), Term::Free(n, a)), t))
}
/// ASSUME
#[verifier::opaque]
pub open spec fn rule_assume(T: Theory, P: Judgement) -> bool {
    forall|p: Term| #[trigger] has_type(T, p, bool_ty()) ==> P(set![p], p)
}
/// EQ_MP
#[verifier::opaque]
pub open spec fn rule_eq_mp(T: Theory, P: Judgement) -> bool {
    forall|g: Set<Term>, h: Set<Term>, p: Term, q: Term|
        #[trigger] P(g, eq(bool_ty(), p, q)) && #[trigger] P(h, p) ==> P(g + h, q)
}
/// DEDUCT_ANTISYM_RULE
#[verifier::opaque]
pub open spec fn rule_deduct(T: Theory, P: Judgement) -> bool {
    forall|g: Set<Term>, h: Set<Term>, p: Term, q: Term|
        #[trigger] P(g, p) && #[trigger] P(h, q) ==> P(g.remove(q) + h.remove(p), eq(bool_ty(), p, q))
}
/// INST
#[verifier::opaque]
pub open spec fn rule_inst(T: Theory, P: Judgement) -> bool {
    forall|h: Set<Term>, c: Term, s: spec_fn(Name, Ty) -> Term|
        #[trigger] P(h, c) && (forall|n: Name, ty: Ty| is_type(T, ty) ==> has_type(T, #[trigger] s(n, ty), ty))
        ==> P(h.map(|t: Term| subst(s, t)), #[trigger] subst(s, c))
}
/// INST_TYPE
#[verifier::opaque]
pub open spec fn rule_inst_type(T: Theory, P: Judgement) -> bool {
    forall|h: Set<Term>, c: Term, s: spec_fn(Name) -> Ty|
        #[trigger] P(h, c) && (forall|a: Name| is_type(T, #[trigger] s(a)))
        ==> P(h.map(|t: Term| subst_tys(s, t)), #[trigger] subst_tys(s, c))
}
pub open spec fn all_rules(T: Theory, P: Judgement) -> bool {
    &&& rule_axiom(T, P)
    &&& rule_refl(T, P)
    &&& rule_trans(T, P)
    &&& rule_mk_comb(T, P)
    &&& rule_abs(T, P)
    &&& rule_beta(T, P)
    &&& rule_assume(T, P)
    &&& rule_eq_mp(T, P)
    &&& rule_deduct(T, P)
    &&& rule_inst(T, P)
    &&& rule_inst_type(T, P)
}
pub proof fn rules_split(T: Theory, P: Judgement) ensures closed_under_rules(T, P) <==> all_rules(T, P)
{
    assert forall|n: Name, a: Ty, p: Term| #![trigger not_free(n, a, p)] #![trigger is_free(n, a, p)] not_free(n, a, p) == !is_free(n, a, p) by { not_free_is(p, 0, n, a); }
    if closed_under_rules(T, P) {
        assert(rule_axiom(T, P)) by { reveal(closed_under_rules); reveal(rule_axiom); }
        assert(rule_refl(T, P)) by { reveal(closed_under_rules); reveal(rule_refl); }
        assert(rule_trans(T, P)) by { reveal(closed_under_rules); reveal(rule_trans); }
        assert(rule_mk_comb(T, P)) by { reveal(closed_under_rules); reveal(rule_mk_comb); }
        assert(rule_abs(T, P)) by { reveal(closed_under_rules); reveal(rule_abs); }
        assert(rule_beta(T, P)) by { reveal(closed_under_rules); reveal(rule_beta); }
        assert(rule_assume(T, P)) by { reveal(closed_under_rules); reveal(rule_assume); }
        assert(rule_eq_mp(T, P)) by { reveal(closed_under_rules); reveal(rule_eq_mp); }
        assert(rule_deduct(T, P)) by { reveal(closed_under_rules); reveal(rule_deduct); }
        assert(rule_inst(T, P)) by { reveal(closed_under_rules); reveal(rule_inst); }
        assert(rule_inst_type(T, P)) by { reveal(closed_under_rules); reveal(rule_inst_type); }
    }
    if all_rules(T, P) { assert(closed_under_rules(T, P)) by { reveal(closed_under_rules); reveal(rule_axiom); reveal(rule_refl); reveal(rule_trans); reveal(rule_mk_comb); reveal(rule_abs); reveal(rule_beta); reveal(rule_assume); reveal(rule_eq_mp); reveal(rule_deduct); reveal(rule_inst); reveal(rule_inst_type); } }
}

// ---------------------------------------------------------------- the rules, as lemmas
pub proof fn by_axiom(T: Theory, c: Term)
    requires T.axioms.contains(c)
    ensures proves(T, Set::empty(), c)
{ reveal(rule_axiom); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(Set::empty(), c) by { rules_split(T, P);} }
pub proof fn by_refl(T: Theory, t: Term, ty: Ty)
    requires has_type(T, t, ty)
    ensures proves(T, Set::empty(), eq(ty, t, t))
{ reveal(rule_refl); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(Set::empty(), eq(ty, t, t)) by { rules_split(T, P);} }
pub proof fn by_trans(T: Theory, g: Set<Term>, h: Set<Term>, ty: Ty, l: Term, m: Term, r: Term)
    requires proves(T, g, eq(ty, l, m)), proves(T, h, eq(ty, m, r))
    ensures proves(T, g + h, eq(ty, l, r))
{ reveal(rule_trans); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(g + h, eq(ty, l, r)) by { rules_split(T, P); assert(P(g, eq(ty, l, m)) && P(h, eq(ty, m, r))); } }
pub proof fn by_mk_comb(T: Theory, g: Set<Term>, h: Set<Term>, a: Ty, b: Ty, f: Term, f2: Term, x: Term, x2: Term)
    requires proves(T, g, eq(fun_ty(a, b), f, f2)), proves(T, h, eq(a, x, x2))
    ensures proves(T, g + h, eq(b, app(f, x), app(f2, x2)))
{ reveal(rule_mk_comb); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(g + h, eq(b, app(f, x), app(f2, x2))) by { rules_split(T, P); assert(P(g, eq(fun_ty(a, b), f, f2)) && P(h, eq(a, x, x2))); } }
pub proof fn by_abs(T: Theory, h: Set<Term>, n: Name, a: Ty, b: Ty, l: Term, r: Term)
    requires proves(T, h, eq(b, l, r)), is_type(T, a), forall|p: Term| #[trigger] h.contains(p) ==> !is_free(n, a, p)
    ensures proves(T, h, eq(fun_ty(a, b), lam(n, a, l), lam(n, a, r)))
{ reveal(rule_abs); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(h, eq(fun_ty(a, b), lam(n, a, l), lam(n, a, r))) by { rules_split(T, P); assert(P(h, eq(b, l, r))); } }
pub proof fn by_beta(T: Theory, n: Name, a: Ty, b: Ty, t: Term)
    requires is_type(T, a), has_type(T, t, b)
    ensures proves(T, Set::empty(), eq(b, app(lam(n, a, t), Term::Free(n, a)), t))
{ reveal(rule_beta); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(Set::empty(), eq(b, app(lam(n, a, t), Term::Free(n, a)), t)) by { rules_split(T, P); } }
pub proof fn by_assume(T: Theory, p: Term)
    requires has_type(T, p, bool_ty())
    ensures proves(T, set![p], p)
{ reveal(rule_assume); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(set![p], p) by { rules_split(T, P);} }
pub proof fn by_eq_mp(T: Theory, g: Set<Term>, h: Set<Term>, p: Term, q: Term)
    requires proves(T, g, eq(bool_ty(), p, q)), proves(T, h, p)
    ensures proves(T, g + h, q)
{ reveal(rule_eq_mp); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(g + h, q) by { rules_split(T, P); assert(P(g, eq(bool_ty(), p, q)) && P(h, p)); } }
pub proof fn by_deduct(T: Theory, g: Set<Term>, h: Set<Term>, p: Term, q: Term)
    requires proves(T, g, p), proves(T, h, q)
    ensures proves(T, g.remove(q) + h.remove(p), eq(bool_ty(), p, q))
{ reveal(rule_deduct); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(g.remove(q) + h.remove(p), eq(bool_ty(), p, q)) by { rules_split(T, P); assert(P(g, p) && P(h, q)); } }
pub open spec fn good_terms(T: Theory, s: spec_fn(Name, Ty) -> Term) -> bool { forall|n: Name, ty: Ty| is_type(T, ty) ==> has_type(T, #[trigger] s(n, ty), ty) }
pub open spec fn good_types(T: Theory, s: spec_fn(Name) -> Ty) -> bool { forall|a: Name| is_type(T, #[trigger] s(a)) }
pub proof fn by_inst(T: Theory, h: Set<Term>, c: Term, s: spec_fn(Name, Ty) -> Term)
    requires proves(T, h, c), good_terms(T, s)
    ensures proves(T, h.map(|t: Term| subst(s, t)), subst(s, c))
{ reveal(rule_inst); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(h.map(|t: Term| subst(s, t)), subst(s, c)) by { rules_split(T, P); assert(P(h, c)); } }
pub proof fn by_inst_type(T: Theory, h: Set<Term>, c: Term, s: spec_fn(Name) -> Ty)
    requires proves(T, h, c), good_types(T, s)
    ensures proves(T, h.map(|t: Term| subst_tys(s, t)), subst_tys(s, c))
{ reveal(rule_inst_type); assert forall|P: Judgement| #[trigger] closed_under_rules(T, P) implies P(h.map(|t: Term| subst_tys(s, t)), subst_tys(s, c)) by { rules_split(T, P); assert(P(h, c)); } }
pub open spec fn all_bool(T: Theory, h: Set<Term>) -> bool { forall|p: Term| #[trigger] h.contains(p) ==> has_type(T, p, bool_ty()) }

// ---------------------------------------------------------------- a larger theory proves more
pub open spec fn grows(T: Theory, U: Theory) -> bool {
    &&& forall|n: Name| #[trigger] T.tys.dom().contains(n) ==> U.tys.dom().contains(n) && U.tys[n] == T.tys[n]
    &&& forall|n: Name| #[trigger] T.consts.dom().contains(n) ==> U.consts.dom().contains(n) && U.consts[n] == T.consts[n]
    &&& forall|c: Term| #[trigger] T.axioms.contains(c) ==> U.axioms.contains(c)
}
pub proof fn ty_ok_grows(T: Theory, U: Theory, t: Ty)
    requires grows(T, U), is_type(T, t)
    ensures is_type(U, t)
    decreases t
{ if let Ty::App(n, s) = t { assert forall|i: int| 0 <= i < s.len() implies is_type(U, #[trigger] s[i]) by { ty_ok_grows(T, U, s[i]); } } }
pub proof fn typing_grows(T: Theory, U: Theory, env: Seq<Ty>, t: Term)
    requires grows(T, U), typing(T, env, t) is Some
    ensures typing(U, env, t) == typing(T, env, t)
    decreases t
{
    match t {
        Term::Free(_, ty) => ty_ok_grows(T, U, ty),
        Term::Const(_, ty) => ty_ok_grows(T, U, ty),
        Term::App(f, x) => { typing_grows(T, U, env, *f); typing_grows(T, U, env, *x); }
        Term::Lam(y, b) => { ty_ok_grows(T, U, y); typing_grows(T, U, env.push(y), *b); }
        _ => {}
    }
}
// ---------------------------------------------------------------- typing
pub proof fn fun_ok(T: Theory, a: Ty, b: Ty)
    requires T.tys.dom().contains(name("fun")), T.tys[name("fun")] == 2
    ensures is_type(T, fun_ty(a, b)) <==> is_type(T, a) && is_type(T, b)
{
    let s = seq![a, b];
    assert(s[0] == a && s[1] == b);
}
/// What every legal theory satisfies.
pub open spec fn sane(T: Theory) -> bool {
    &&& T.tys.dom().contains(name("fun")) && T.tys[name("fun")] == 2
    &&& T.tys.dom().contains(name("bool")) && T.tys[name("bool")] == 0
    &&& T.consts.dom().contains(name("=")) && T.consts[name("=")] == fun_ty(Ty::Var(name("A")), fun_ty(Ty::Var(name("A")), bool_ty()))
    &&& forall|c: Term| #[trigger] T.axioms.contains(c) ==> has_type(T, c, bool_ty())
}
pub open spec fn envs_ok(T: Theory, env: Seq<Ty>) -> bool { forall|i: int| 0 <= i < env.len() ==> is_type(T, #[trigger] env[i]) }
pub proof fn typing_ok(T: Theory, env: Seq<Ty>, t: Term)
    requires sane(T), envs_ok(T, env), typing(T, env, t) is Some
    ensures is_type(T, typing(T, env, t)->0)
    decreases t
{
    match t {
        Term::App(f, x) => { typing_ok(T, env, *f); typing_ok(T, env, *x); }
        Term::Lam(y, b) => { typing_ok(T, env.push(y), *b); fun_ok(T, y, typing(T, env.push(y), *b)->0); }
        _ => {}
    }
}
pub proof fn ty_subst_fun(s: spec_fn(Name) -> Ty, a: Ty, b: Ty)
    ensures subst_ty(s, fun_ty(a, b)) == fun_ty(subst_ty(s, a), subst_ty(s, b)), subst_ty(s, bool_ty()) == bool_ty()
{
    let l = seq![a, b]; assert(l[0] == a && l[1] == b);
    assert(subst_ty(s, fun_ty(a, b))->App_1 =~= seq![subst_ty(s, a), subst_ty(s, b)]);
    assert(subst_ty(s, bool_ty())->App_1 =~= seq![]);
}
/// An equation is well typed exactly if its sides have the type it names.
pub proof fn eq_typing(T: Theory, env: Seq<Ty>, ty: Ty, l: Term, r: Term)
    requires sane(T), envs_ok(T, env)
    ensures typing(T, env, eq(ty, l, r)) is Some <==> typing(T, env, l) == Some(ty) && typing(T, env, r) == Some(ty),
        typing(T, env, eq(ty, l, r)) is Some ==> typing(T, env, eq(ty, l, r)) == Some(bool_ty())
{
    let q = fun_ty(ty, fun_ty(ty, bool_ty())); let A = Ty::Var(name("A"));
    let s = |a: Name| ty;
    ty_subst_fun(s, A, bool_ty()); ty_subst_fun(s, A, fun_ty(A, bool_ty()));
    assert(subst_ty(s, A) == ty);
    assert(subst_ty(s, T.consts[name("=")]) == q);
    assert(instance(T.consts[name("=")], q));
    fun_ok(T, ty, bool_ty()); fun_ok(T, ty, fun_ty(ty, bool_ty()));
    let c = Term::Const(name("="), q);
    if typing(T, env, l) == Some(ty) { typing_ok(T, env, l); assert(is_type(T, bool_ty())); assert(typing(T, env, c) == Some(q)); }
    assert(q->App_1[0] == ty && q->App_1[1] == fun_ty(ty, bool_ty()));
    assert(fun_ty(ty, bool_ty())->App_1[0] == ty && fun_ty(ty, bool_ty())->App_1[1] == bool_ty());
    let e1 = app(c, l);
    assert(typing(T, env, e1) == if typing(T, env, c) == Some(q) && typing(T, env, l) == Some(ty) { Some(fun_ty(ty, bool_ty())) } else { None::<Ty> });
    assert(eq(ty, l, r) == app(e1, r));
}
pub proof fn typing_bind(T: Theory, env: Seq<Ty>, t: Term, n: Name, ty: Ty)
    requires typing(T, env, t) is Some
    ensures typing(T, seq![ty] + env, bind(t, env.len(), n, ty)) == typing(T, env, t)
    decreases t
{
    match t {
        Term::App(f, x) => { typing_bind(T, env, *f, n, ty); typing_bind(T, env, *x, n, ty); }
        Term::Lam(y, b) => { typing_bind(T, env.push(y), *b, n, ty); assert((seq![ty] + env).push(y) =~= seq![ty] + env.push(y)); }
        _ => {}
    }
}
pub proof fn typing_more_env(T: Theory, pre: Seq<Ty>, env: Seq<Ty>, t: Term)
    requires typing(T, env, t) is Some
    ensures typing(T, pre + env, t) == typing(T, env, t)
    decreases t
{
    match t {
        Term::App(f, x) => { typing_more_env(T, pre, env, *f); typing_more_env(T, pre, env, *x); }
        Term::Lam(y, b) => { typing_more_env(T, pre, env.push(y), *b); assert((pre + env).push(y) =~= pre + env.push(y)); }
        _ => {}
    }
}
pub proof fn typing_subst(T: Theory, env: Seq<Ty>, s: spec_fn(Name, Ty) -> Term, t: Term)
    requires typing(T, env, t) is Some, good_terms(T, s)
    ensures typing(T, env, subst(s, t)) == typing(T, env, t)
    decreases t
{
    match t {
        Term::Free(n, ty) => { assert(has_type(T, s(n, ty), ty)); typing_more_env(T, env, seq![], s(n, ty)); assert(env + Seq::<Ty>::empty() =~= env); }
        Term::App(f, x) => { typing_subst(T, env, s, *f); typing_subst(T, env, s, *x); }
        Term::Lam(y, b) => { typing_subst(T, env.push(y), s, *b); }
        _ => {}
    }
}
pub proof fn ty_ok_subst(T: Theory, s: spec_fn(Name) -> Ty, t: Ty)
    requires is_type(T, t), good_types(T, s)
    ensures is_type(T, subst_ty(s, t))
    decreases t
{ if let Ty::App(n, l) = t { assert forall|i: int| 0 <= i < l.len() implies is_type(T, #[trigger] subst_ty(s, t)->App_1[i]) by { assert(is_type(T, l[i])); ty_ok_subst(T, s, l[i]); } } }
pub proof fn ty_subst_twice(s: spec_fn(Name) -> Ty, r: spec_fn(Name) -> Ty, t: Ty)
    ensures subst_ty(s, subst_ty(r, t)) == subst_ty(|a: Name| subst_ty(s, r(a)), t)
    decreases t
{
    if let Ty::App(n, l) = t {
        let q = |a: Name| subst_ty(s, r(a));
        assert forall|i: int| 0 <= i < l.len() implies subst_ty(s, subst_ty(r, #[trigger] l[i])) == subst_ty(q, l[i]) by { ty_subst_twice(s, r, l[i]); }
        assert(subst_ty(s, subst_ty(r, t))->App_1 =~= subst_ty(q, t)->App_1);
    }
}
pub open spec fn env_subst(s: spec_fn(Name) -> Ty, env: Seq<Ty>) -> Seq<Ty> { env.map_values(|t: Ty| subst_ty(s, t)) }
pub proof fn typing_subst_types(T: Theory, env: Seq<Ty>, s: spec_fn(Name) -> Ty, t: Term)
    requires typing(T, env, t) is Some, good_types(T, s)
    ensures typing(T, env_subst(s, env), subst_tys(s, t)) == Some(subst_ty(s, typing(T, env, t)->0))
    decreases t
{
    match t {
        Term::Free(n, ty) => ty_ok_subst(T, s, ty),
        Term::Bound(_) => {}
        Term::Const(n, ty) => {
            ty_ok_subst(T, s, ty);
            let r = choose|r: spec_fn(Name) -> Ty| ty == #[trigger] subst_ty(r, T.consts[n]);
            ty_subst_twice(s, r, T.consts[n]);
            let q = |a: Name| subst_ty(s, r(a)); assert(subst_ty(s, ty) == subst_ty(q, T.consts[n])); assert(instance(T.consts[n], subst_ty(s, ty)));
        }
        Term::App(f, x) => {
            typing_subst_types(T, env, s, *f); typing_subst_types(T, env, s, *x);
            let g = typing(T, env, *f)->0; let l = g->App_1; let c = typing(T, env, *x)->0;
            assert(typing(T, env, *f) is Some && typing(T, env, *x) is Some); assert(g == fun_ty(c, l[1])); assert(fun_ty(c, l[1])->App_1[0] == c); ty_subst_fun(s, l[0], l[1]);
            let (a, b) = (subst_ty(s, l[0]), subst_ty(s, l[1])); assert(fun_ty(a, b)->App_1[1] == b); assert(fun_ty(a, b)->App_1.len() == 2);
        }
        Term::Lam(y, b) => {
            ty_ok_subst(T, s, y); typing_subst_types(T, env.push(y), s, *b);
            assert(env_subst(s, env.push(y)) =~= env_subst(s, env).push(subst_ty(s, y)));
            ty_subst_fun(s, y, typing(T, env.push(y), *b)->0);
        }
    }
}
// ---------------------------------------------------------------- everything provable is well typed
pub open spec fn well_typed(T: Theory) -> Judgement { |h: Set<Term>, c: Term| all_bool(T, h) && has_type(T, c, bool_ty()) }
proof fn typed_refl(T: Theory)
    requires sane(T)
    ensures rule_refl(T, well_typed(T))
{
    reveal(rule_refl);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|t: Term, ty: Ty| #[trigger] has_type(T, t, ty) implies P(Set::empty(), eq(ty, t, t)) by { eq_typing(T, e, ty, t, t); }
}
proof fn typed_trans(T: Theory)
    requires sane(T)
    ensures rule_trans(T, well_typed(T))
{
    reveal(rule_trans);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|g: Set<Term>, h: Set<Term>, ty: Ty, l: Term, m: Term, r: Term| #[trigger] P(g, eq(ty, l, m)) && #[trigger] P(h, eq(ty, m, r)) implies P(g + h, eq(ty, l, r)) by {
        eq_typing(T, e, ty, l, m); eq_typing(T, e, ty, m, r); eq_typing(T, e, ty, l, r); }
}
proof fn typed_mk_comb(T: Theory)
    requires sane(T)
    ensures rule_mk_comb(T, well_typed(T))
{
    reveal(rule_mk_comb);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|g: Set<Term>, h: Set<Term>, a: Ty, b: Ty, f: Term, f2: Term, x: Term, x2: Term|
        #[trigger] P(g, eq(fun_ty(a, b), f, f2)) && #[trigger] P(h, eq(a, x, x2)) implies P(g + h, eq(b, app(f, x), app(f2, x2))) by {
        eq_typing(T, e, fun_ty(a, b), f, f2); eq_typing(T, e, a, x, x2);
        assert(fun_ty(a, b)->App_1[0] == a && fun_ty(a, b)->App_1[1] == b);
        eq_typing(T, e, b, app(f, x), app(f2, x2)); }
}
proof fn typed_abs(T: Theory)
    requires sane(T)
    ensures rule_abs(T, well_typed(T))
{
    reveal(rule_abs);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|h: Set<Term>, n: Name, a: Ty, b: Ty, l: Term, r: Term|
        #[trigger] P(h, eq(b, l, r)) && is_type(T, a) && (forall|p: Term| #[trigger] h.contains(p) ==> !is_free(n, a, p))
        implies P(h, #[trigger] eq(fun_ty(a, b), lam(n, a, l), lam(n, a, r))) by {
        eq_typing(T, e, b, l, r); lam_typing(T, n, a, l); lam_typing(T, n, a, r); eq_typing(T, e, fun_ty(a, b), lam(n, a, l), lam(n, a, r)); }
}
proof fn typed_beta(T: Theory)
    requires sane(T)
    ensures rule_beta(T, well_typed(T))
{
    reveal(rule_beta);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|n: Name, a: Ty, b: Ty, t: Term| is_type(T, a) && #[trigger] has_type(T, t, b) implies P(Set::empty(), #[trigger] eq(b, app(lam(n, a, t), Term::Free(n, a)), t)) by {
        lam_typing(T, n, a, t); app_typing(T, lam(n, a, t), Term::Free(n, a), a, b); eq_typing(T, e, b, app(lam(n, a, t), Term::Free(n, a)), t); }
}
proof fn typed_eq_mp(T: Theory)
    requires sane(T)
    ensures rule_eq_mp(T, well_typed(T))
{
    reveal(rule_eq_mp);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|g: Set<Term>, h: Set<Term>, p: Term, q: Term| #[trigger] P(g, eq(bool_ty(), p, q)) && #[trigger] P(h, p) implies P(g + h, q) by { eq_typing(T, e, bool_ty(), p, q); }
}
proof fn typed_deduct(T: Theory)
    requires sane(T)
    ensures rule_deduct(T, well_typed(T))
{
    reveal(rule_deduct);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|g: Set<Term>, h: Set<Term>, p: Term, q: Term| #[trigger] P(g, p) && #[trigger] P(h, q) implies P(g.remove(q) + h.remove(p), eq(bool_ty(), p, q)) by { eq_typing(T, e, bool_ty(), p, q); }
}
proof fn typed_inst(T: Theory)
    requires sane(T)
    ensures rule_inst(T, well_typed(T))
{
    reveal(rule_inst);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|h: Set<Term>, c: Term, s: spec_fn(Name, Ty) -> Term|
        #[trigger] P(h, c) && (forall|n: Name, ty: Ty| is_type(T, ty) ==> has_type(T, #[trigger] s(n, ty), ty)) implies P(h.map(|t: Term| subst(s, t)), #[trigger] subst(s, c)) by {
        let f = |t: Term| subst(s, t);
        typing_subst(T, e, s, c);
        assert forall|p: Term| #[trigger] h.map(f).contains(p) implies has_type(T, p, bool_ty()) by { let q = choose|q: Term| h.contains(q) && p == f(q); typing_subst(T, e, s, q); } }
}
proof fn typed_inst_type(T: Theory)
    requires sane(T)
    ensures rule_inst_type(T, well_typed(T))
{
    reveal(rule_inst_type);
    let P = well_typed(T); let e = Seq::<Ty>::empty();
    assert forall|h: Set<Term>, c: Term, s: spec_fn(Name) -> Ty|
        #[trigger] P(h, c) && (forall|a: Name| is_type(T, #[trigger] s(a))) implies P(h.map(|t: Term| subst_tys(s, t)), #[trigger] subst_tys(s, c)) by {
        let f = |t: Term| subst_tys(s, t); assert(env_subst(s, e) =~= e); ty_subst_fun(s, bool_ty(), bool_ty());
        typing_subst_types(T, e, s, c);
        assert forall|p: Term| #[trigger] h.map(f).contains(p) implies has_type(T, p, bool_ty()) by { let q = choose|q: Term| h.contains(q) && p == f(q); typing_subst_types(T, e, s, q); } }
}
pub proof fn typed_closed(T: Theory)
    requires sane(T)
    ensures closed_under_rules(T, well_typed(T))
{
    typed_refl(T);
    typed_trans(T);
    typed_mk_comb(T);
    typed_abs(T);
    typed_beta(T);
    typed_eq_mp(T);
    typed_deduct(T);
    typed_inst(T);
    typed_inst_type(T);
    reveal(rule_axiom); reveal(rule_assume); rules_split(T, well_typed(T));
}
pub proof fn provable_is_typed(T: Theory, h: Set<Term>, c: Term)
    requires sane(T), proves(T, h, c)
    ensures all_bool(T, h), has_type(T, c, bool_ty())
{ typed_closed(T); assert(well_typed(T)(h, c)); }
pub proof fn lam_typing(T: Theory, n: Name, a: Ty, t: Term)
    requires is_type(T, a), typing(T, seq![], t) is Some
    ensures has_type(T, lam(n, a, t), fun_ty(a, typing(T, seq![], t)->0))
{ typing_bind(T, seq![], t, n, a); assert(seq![a] + Seq::<Ty>::empty() =~= Seq::<Ty>::empty().push(a)); }

// ---------------------------------------------------------------- a larger theory proves more
/// s, but the identity outside of the types of T
pub open spec fn within_types(T: Theory, s: spec_fn(Name, Ty) -> Term) -> spec_fn(Name, Ty) -> Term { |n: Name, ty: Ty| if is_type(T, ty) { s(n, ty) } else { Term::Free(n, ty) } }
proof fn subst_within(T: Theory, env: Seq<Ty>, s: spec_fn(Name, Ty) -> Term, t: Term)
    requires typing(T, env, t) is Some
    ensures subst(within_types(T, s), t) == subst(s, t)
    decreases t
{
    match t {
        Term::App(f, x) => { subst_within(T, env, s, *f); subst_within(T, env, s, *x); }
        Term::Lam(y, b) => { subst_within(T, env.push(y), s, *b); }
        _ => {}
    }
}
/// P, restricted to what is well typed in T
spec fn both(T: Theory, P: Judgement) -> Judgement { |h: Set<Term>, c: Term| P(h, c) && well_typed(T)(h, c) }
proof fn grow_simple(T: Theory, U: Theory, P: Judgement)
    requires grows(T, U), sane(T), closed_under_rules(U, P)
    ensures rule_axiom(T, both(T, P)), rule_refl(T, both(T, P)), rule_trans(T, both(T, P)), rule_beta(T, both(T, P)), rule_assume(T, both(T, P)), rule_eq_mp(T, both(T, P)), rule_deduct(T, both(T, P))
{
    typed_closed(T); rules_split(T, well_typed(T)); rules_split(U, P);
    assert forall|t: Term, ty: Ty| #[trigger] has_type(T, t, ty) implies has_type(U, t, ty) by { typing_grows(T, U, seq![], t); }
    assert(rule_axiom(T, both(T, P))) by { reveal(rule_axiom); }
    assert(rule_refl(T, both(T, P))) by { reveal(rule_refl); }
    assert(rule_trans(T, both(T, P))) by { reveal(rule_trans); }
    assert forall|t: Ty| #[trigger] is_type(T, t) implies is_type(U, t) by { ty_ok_grows(T, U, t); }
    assert(rule_beta(T, both(T, P))) by { reveal(rule_beta); }
    assert(rule_assume(T, both(T, P))) by { reveal(rule_assume); }
    assert(rule_eq_mp(T, both(T, P))) by { reveal(rule_eq_mp); }
    assert(rule_deduct(T, both(T, P))) by { reveal(rule_deduct); }
}
proof fn grow_mk_comb(T: Theory, U: Theory, P: Judgement)
    requires grows(T, U), sane(T), closed_under_rules(U, P)
    ensures rule_mk_comb(T, both(T, P))
{ rules_split(U, P); typed_mk_comb(T); reveal(rule_mk_comb); }
proof fn grow_abs(T: Theory, U: Theory, P: Judgement)
    requires grows(T, U), sane(T), closed_under_rules(U, P)
    ensures rule_abs(T, both(T, P))
{
    rules_split(U, P); typed_abs(T); reveal(rule_abs);
    assert forall|t: Ty| #[trigger] is_type(T, t) implies is_type(U, t) by { ty_ok_grows(T, U, t); }
}
proof fn grow_inst(T: Theory, U: Theory, P: Judgement)
    requires grows(T, U), sane(T), closed_under_rules(U, P)
    ensures rule_inst(T, both(T, P))
{
    rules_split(U, P); typed_inst(T); reveal(rule_inst);
    let (Q, W) = (both(T, P), well_typed(T));
    assert forall|h: Set<Term>, c: Term, s: spec_fn(Name, Ty) -> Term|
        #[trigger] Q(h, c) && (forall|n: Name, ty: Ty| is_type(T, ty) ==> has_type(T, #[trigger] s(n, ty), ty)) implies Q(h.map(|t: Term| subst(s, t)), #[trigger] subst(s, c)) by {
        assert(P(h, c) && W(h, c));
        let r = within_types(T, s);
        assert forall|n: Name, ty: Ty| is_type(U, ty) implies has_type(U, #[trigger] r(n, ty), ty) by {
            if is_type(T, ty) { assert(has_type(T, s(n, ty), ty)); typing_grows(T, U, seq![], s(n, ty)); } }
        let (f, g) = (|t: Term| subst(s, t), |t: Term| subst(r, t));
        assert(P(h.map(g), subst(r, c)));
        subst_within(T, seq![], s, c);
        assert forall|p: Term| h.map(f).contains(p) == #[trigger] h.map(g).contains(p) by {
            if h.map(f).contains(p) { let q = choose|q: Term| h.contains(q) && p == f(q); subst_within(T, seq![], s, q); assert(p == g(q)); }
            if h.map(g).contains(p) { let q = choose|q: Term| h.contains(q) && p == g(q); subst_within(T, seq![], s, q); assert(p == f(q)); }
        }
        assert(h.map(f) =~= h.map(g));
        assert(W(h.map(f), subst(s, c)));
    }
}
proof fn grow_inst_type(T: Theory, U: Theory, P: Judgement)
    requires grows(T, U), sane(T), closed_under_rules(U, P)
    ensures rule_inst_type(T, both(T, P))
{
    rules_split(U, P); typed_inst_type(T); reveal(rule_inst_type);
    assert forall|t: Ty| #[trigger] is_type(T, t) implies is_type(U, t) by { ty_ok_grows(T, U, t); }
}
/// Every relation closed under the rules of U is, on the terms of T, closed
/// under the rules of T.
pub proof fn proves_grows(T: Theory, U: Theory, h: Set<Term>, c: Term)
    requires grows(T, U), sane(T), proves(T, h, c)
    ensures proves(U, h, c)
{
    assert forall|P: Judgement| #[trigger] closed_under_rules(U, P) implies P(h, c) by {
        grow_simple(T, U, P); grow_mk_comb(T, U, P); grow_abs(T, U, P); grow_inst(T, U, P); grow_inst_type(T, U, P);
        rules_split(T, both(T, P)); assert(closed_under_rules(T, both(T, P))); assert(both(T, P)(h, c));
    }
}

// ---------------------------------------------------------------- derived rules
pub proof fn by_sym(T: Theory, h: Set<Term>, a: Ty, l: Term, r: Term)
    requires sane(T), proves(T, h, eq(a, l, r))
    ensures proves(T, h, eq(a, r, l))
{
    let e = Set::<Term>::empty(); let q = fun_ty(a, fun_ty(a, bool_ty())); let c = Term::Const(name("="), q);
    provable_is_typed(T, h, eq(a, l, r)); eq_typing(T, seq![], a, l, r); typing_eq_const(T, a, l);
    by_refl(T, c, q); by_refl(T, l, a);
    by_mk_comb(T, e, h, a, fun_ty(a, bool_ty()), c, c, l, r);
    by_mk_comb(T, e + h, e, a, bool_ty(), app(c, l), app(c, r), l, l);
    by_eq_mp(T, e + h + e, e, eq(a, l, l), eq(a, r, l));
    assert(e + h + e + e =~= h);
}
proof fn typing_eq_const(T: Theory, a: Ty, l: Term)
    requires sane(T), has_type(T, l, a)
    ensures has_type(T, Term::Const(name("="), fun_ty(a, fun_ty(a, bool_ty()))), fun_ty(a, fun_ty(a, bool_ty())))
{ reveal_with_fuel(typing, 4); eq_typing(T, seq![], a, l, l); }
proof fn one_more(T: Theory, h: Set<Term>, p: Term, c: Term)
    requires sane(T), proves(T, h, c), has_type(T, p, bool_ty())
    ensures proves(T, h.insert(p), c)
{
    let s = set![p]; let g = h.remove(p) + s.remove(c);
    by_assume(T, p); by_deduct(T, h, s, c, p); by_sym(T, g, bool_ty(), c, p); by_eq_mp(T, g, s, p, c);
    assert(g + s =~= h.insert(p));
}
/// More hypotheses do no harm.
pub proof fn by_more(T: Theory, h: Set<Term>, h2: Set<Term>, c: Term)
    requires sane(T), proves(T, h, c), h.subset_of(h2), all_bool(T, h2)
    ensures proves(T, h2, c)
    decreases h2.difference(h).len()
{
    let d = h2.difference(h);
    if exists|p: Term| #[trigger] d.contains(p) {
        let p = choose|p: Term| #[trigger] d.contains(p); one_more(T, h, p, c);
        assert(h2.difference(h.insert(p)) =~= d.remove(p)); by_more(T, h.insert(p), h2, c);
    } else { assert(h =~= h2) by { assert forall|p: Term| h.contains(p) == h2.contains(p) by { assert(!d.contains(p)); } } }
}

// ---------------------------------------------------------------- what occurs in a term
pub proof fn not_free_is(t: Term, k: nat, n: Name, a: Ty)
    ensures bind(t, k, n, a) == t <==> !is_free(n, a, t)
    decreases t
{
    match t {
        Term::App(f, x) => { not_free_is(*f, k, n, a); not_free_is(*x, k, n, a); }
        Term::Lam(_, u) => not_free_is(*u, k + 1, n, a),
        _ => {}
    }
}
pub proof fn app_typing(T: Theory, f: Term, x: Term, a: Ty, b: Ty)
    requires has_type(T, f, fun_ty(a, b)), has_type(T, x, a)
    ensures has_type(T, app(f, x), b)
{ assert(fun_ty(a, b)->App_1[1] == b); }
}
