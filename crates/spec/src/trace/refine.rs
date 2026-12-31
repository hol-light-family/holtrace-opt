//! Proof that each primitive rule on named terms is a rule of HOL. The translation
//! `nameless` turns the kernel's operations, which rename bound variables, into
//! those of `hol.rs`.
use crate::trace::syntax_facts::*;
use crate::hol::*;
use crate::hol::Theory;
use crate::trace::hol_facts::*;
use crate::trace::syntax::*;
use crate::trace::rules::*;
use vstd::prelude::*;
verus! {

/// The sequent represented by t is derivable in the HOL theory T.
pub open spec fn proved(T: Theory, t: Thm) -> bool { proves(T, hyps(t), nameless(t.c)) }

// ---------------------------------------------------------------- binding, freeness
pub proof fn bind_free(t: Term, k: nat, n: Name, ty: Ty, m: Name, y: Ty)
    ensures is_free(m, y, bind(t, k, n, ty)) <==> is_free(m, y, t) && !(m == n && y == ty)
    decreases t
{
    match t {
        Term::App(f, x) => { bind_free(*f, k, n, ty, m, y); bind_free(*x, k, n, ty, m, y); }
        Term::Lam(_, b) => bind_free(*b, k + 1, n, ty, m, y),
        _ => {}
    }
}
pub proof fn free_same(t: Tm, n: Name, ty: Ty)
    ensures is_free(n, ty, nameless(t)) <==> vfree_in(Tm::Var(n, ty), t)
    decreases t
{
    match t {
        Tm::Comb(f, x) => { free_same(*f, n, ty); free_same(*x, n, ty); }
        Tm::Abs(m, y, b) => { free_same(*b, n, ty); bind_free(nameless(*b), 0, m, y, n, ty); }
        _ => {}
    }
}
pub proof fn free_is_var(v: Tm, t: Tm)
    requires vfree_in(v, t)
    ensures v is Var
    decreases t
{
    match t {
        Tm::Comb(f, x) => if vfree_in(v, *f) { free_is_var(v, *f) } else { free_is_var(v, *x) },
        Tm::Abs(_, _, b) => free_is_var(v, *b),
        _ => {}
    }
}
proof fn bind_miss(t: Term, k: nat, n: Name, ty: Ty)
    requires !is_free(n, ty, t)
    ensures bind(t, k, n, ty) == t
    decreases t
{
    match t {
        Term::App(f, x) => { bind_miss(*f, k, n, ty); bind_miss(*x, k, n, ty); }
        Term::Lam(_, b) => bind_miss(*b, k + 1, n, ty),
        _ => {}
    }
}
proof fn bind_tyvar(a: Name, t: Term, k: nat, n: Name, ty: Ty)
    ensures has_tyvar(a, bind(t, k, n, ty)) || ty_has_var(a, ty) <==> has_tyvar(a, t) || ty_has_var(a, ty)
    decreases t
{
    match t {
        Term::App(f, x) => { bind_tyvar(a, *f, k, n, ty); bind_tyvar(a, *x, k, n, ty); }
        Term::Lam(_, b) => bind_tyvar(a, *b, k + 1, n, ty),
        _ => {}
    }
}
pub proof fn tyvar_same(a: Name, t: Tm)
    ensures has_tyvar(a, nameless(t)) <==> tm_has_tyvar(a, t)
    decreases t
{
    match t {
        Tm::Comb(f, x) => { tyvar_same(a, *f); tyvar_same(a, *x); }
        Tm::Abs(n, ty, b) => { tyvar_same(a, *b); bind_tyvar(a, nameless(*b), 0, n, ty); }
        _ => {}
    }
}

/// Named and nameless predicates give a type definition the same parameters.
pub proof fn type_parameters_same(t: Tm, vars: Seq<Name>)
    ensures crate::trace::state::sorted_tyvars(t, vars) <==> type_parameters(nameless(t), vars)
{
    assert forall|v: Name| #![trigger has_tyvar(v, nameless(t))] #![trigger tm_has_tyvar(v, t)]
        has_tyvar(v, nameless(t)) <==> tm_has_tyvar(v, t)
        by { tyvar_same(v, t); }
}

// ---------------------------------------------------------------- types
/// no loose bound variable from k on
spec fn tight(t: Term, k: nat) -> bool
    decreases t
{
    match t {
        Term::Bound(i) => i < k,
        Term::App(f, x) => tight(*f, k) && tight(*x, k),
        Term::Lam(_, b) => tight(*b, k + 1),
        _ => true,
    }
}
proof fn bind_tight(t: Term, k: nat, n: Name, ty: Ty)
    requires tight(t, k)
    ensures tight(bind(t, k, n, ty), k + 1)
    decreases t
{
    match t {
        Term::App(f, x) => { bind_tight(*f, k, n, ty); bind_tight(*x, k, n, ty); }
        Term::Lam(_, b) => bind_tight(*b, k + 1, n, ty),
        _ => {}
    }
}
proof fn nameless_tight(t: Tm)
    ensures tight(nameless(t), 0)
    decreases t
{
    match t {
        Tm::Comb(f, x) => { nameless_tight(*f); nameless_tight(*x); }
        Tm::Abs(n, ty, b) => { nameless_tight(*b); bind_tight(nameless(*b), 0, n, ty); }
        _ => {}
    }
}
proof fn typing_unbind(T: Theory, env: Seq<Ty>, t: Term, n: Name, ty: Ty)
    requires typing(T, seq![ty] + env, bind(t, env.len(), n, ty)) is Some, tight(t, env.len()), is_type(T, ty)
    ensures typing(T, env, t) is Some
    decreases t
{
    match t {
        Term::App(f, x) => { typing_unbind(T, env, *f, n, ty); typing_unbind(T, env, *x, n, ty); typing_bind(T, env, *f, n, ty); typing_bind(T, env, *x, n, ty); }
        Term::Lam(y, b) => { assert((seq![ty] + env).push(y) =~= seq![ty] + env.push(y)); typing_unbind(T, env.push(y), *b, n, ty); }
        _ => {}
    }
}
pub open spec fn fine(T: Theory, t: Tm) -> bool { typing(T, seq![], nameless(t)) is Some }
pub proof fn abs_fine(T: Theory, n: Name, ty: Ty, b: Tm)
    ensures fine(T, abs(n, ty, b)) <==> is_type(T, ty) && fine(T, b)
{
    let e = Seq::<Ty>::empty(); assert(seq![ty] + e =~= e.push(ty)); nameless_tight(b);
    if fine(T, abs(n, ty, b)) { typing_unbind(T, e, nameless(b), n, ty); }
    if is_type(T, ty) && fine(T, b) { lam_typing(T, n, ty, nameless(b)); }
}
/// The two notions of type agree.
pub proof fn type_same(T: Theory, t: Tm)
    requires fine(T, t)
    ensures has_type(T, nameless(t), type_of(t))
    decreases t
{
    match t {
        Tm::Comb(f, x) => { type_same(T, *f); type_same(T, *x); }
        Tm::Abs(n, ty, b) => { abs_fine(T, n, ty, *b); type_same(T, *b); lam_typing(T, n, ty, nameless(*b)); }
        _ => {}
    }
}
/// A well-typed equation is one of the logic.
pub proof fn eq_shape(T: Theory, c: Tm)
    requires sane(T), is_eq(c), fine(T, c)
    ensures has_type(T, nameless(c), bool_ty()), nameless(c) == eq(type_of(eq_l(c)), nameless(eq_l(c)), nameless(eq_r(c))),
        has_type(T, nameless(eq_l(c)), type_of(eq_l(c))), has_type(T, nameless(eq_r(c)), type_of(eq_l(c))), type_of(eq_r(c)) == type_of(eq_l(c)),
        *c->Comb_0 == comb(Tm::Const(n_eq(), fun_ty(type_of(eq_l(c)), fun_ty(type_of(eq_l(c)), bool_ty()))), eq_l(c))
{
    reveal_with_fuel(nameless, 4); reveal_with_fuel(typing, 4);
    let (l, r) = (eq_l(c), eq_r(c)); let A = Ty::Var(name("A"));
    let q = (*(*c->Comb_0)->Comb_0)->Const_1;
    assert(nameless(c) == app(app(Term::Const(name("="), q), nameless(l)), nameless(r)));
    assert(instance(T.consts[name("=")], q));
    let s = choose|s: spec_fn(Name) -> Ty| q == #[trigger] subst_ty(s, T.consts[name("=")]);
    ty_subst_fun(s, A, bool_ty()); ty_subst_fun(s, A, fun_ty(A, bool_ty()));
    let a = s(name("A")); assert(q == fun_ty(a, fun_ty(a, bool_ty())));
    assert(q->App_1[0] == a && q->App_1[1] == fun_ty(a, bool_ty())); assert(fun_ty(a, bool_ty())->App_1[0] == a);
    assert(typing(T, seq![], nameless(l)) == Some(a));
    type_same(T, l); type_same(T, r);
}
pub proof fn mk_eq_is(l: Tm, r: Tm) ensures nameless(mk_eq(l, r)) == eq(type_of(l), nameless(l), nameless(r)) { reveal_with_fuel(nameless, 4); }

// ---------------------------------------------------------------- the order: 0 means equal but for bound names
proof fn cmp_ty_zero(a: Ty, b: Ty)
    requires cmp_ty(a, b) == 0
    ensures a == b
    decreases a, 1nat, 0int
{
    match (a, b) {
        (Ty::Var(x), Ty::Var(y)) => cmp_name_eq(x, y),
        (Ty::App(m, s), Ty::App(n, t)) => { cmp_name_eq(m, n); cmp_tys_zero(a, s, t, 0); assert(s =~= t); }
        _ => {}
    }
}
proof fn cmp_tys_zero(par: Ty, s: Seq<Ty>, t: Seq<Ty>, i: nat)
    requires cmp_tys(par, s, t, i) == 0, par matches Ty::App(_, s2) && s2 == s, i <= s.len(), i <= t.len()
    ensures s.len() == t.len(), forall|j: int| i <= j < s.len() ==> #[trigger] s[j] == t[j]
    decreases par, 0nat, s.len() - i
{ if i < s.len() && i < t.len() { cmp_ty_zero(s[i as int], t[i as int]); cmp_tys_zero(par, s, t, i + 1); } }

/// Number of binders between the end of bs and v; None if v is not in bs.
pub open spec fn index(bs: Seq<Tm>, v: Tm) -> Option<nat>
    decreases bs.len()
{
    if bs.len() == 0 { None } else if bs.last() == v { Some(0) } else { match index(bs.drop_last(), v) { Some(i) => Some(i + 1), None => None } }
}
/// `nameless`, for a term below the binders bs.
pub open spec fn below(bs: Seq<Tm>, t: Tm) -> Term
    decreases t
{
    match t {
        Tm::Var(n, ty) => match index(bs, t) { Some(i) => Term::Bound(i), None => Term::Free(n, ty) },
        Tm::Const(n, ty) => Term::Const(n, ty),
        Tm::Comb(f, x) => app(below(bs, *f), below(bs, *x)),
        Tm::Abs(n, ty, b) => Term::Lam(ty, Box::new(below(bs.push(Tm::Var(n, ty)), *b))),
    }
}
proof fn index_front(bs: Seq<Tm>, x: Tm, v: Tm)
    ensures index(seq![x] + bs, v) == match index(bs, v) { Some(i) => Some(i), None => if v == x { Some(bs.len()) } else { None } },
        index(bs, v) matches Some(i) ==> i < bs.len()
    decreases bs.len()
{
    let l = seq![x] + bs;
    if bs.len() > 0 { index_front(bs.drop_last(), x, v); assert(l.drop_last() =~= seq![x] + bs.drop_last()); assert(l.last() == bs.last()); }
    else { assert(l.last() == x); assert(l.drop_last() =~= Seq::<Tm>::empty()); assert(index(l.drop_last(), v) is None); }
}
proof fn below_front(bs: Seq<Tm>, n: Name, ty: Ty, t: Tm)
    ensures bind(below(bs, t), bs.len(), n, ty) == below(seq![Tm::Var(n, ty)] + bs, t)
    decreases t
{
    let x = Tm::Var(n, ty);
    match t {
        Tm::Var(..) => index_front(bs, x, t),
        Tm::Const(..) => {}
        Tm::Comb(f, y) => { below_front(bs, n, ty, *f); below_front(bs, n, ty, *y); }
        Tm::Abs(m, y, b) => { let v = Tm::Var(m, y); below_front(bs.push(v), n, ty, *b); assert((seq![x] + bs).push(v) =~= seq![x] + bs.push(v)); }
    }
}
pub proof fn below_none(t: Tm)
    ensures below(seq![], t) == nameless(t)
    decreases t
{
    match t {
        Tm::Comb(f, x) => { below_none(*f); below_none(*x); }
        Tm::Abs(n, ty, b) => { let v = Tm::Var(n, ty); below_none(*b); below_front(seq![], n, ty, *b); assert(seq![v] + Seq::<Tm>::empty() =~= Seq::<Tm>::empty().push(v)); }
        _ => {}
    }
}
spec fn lefts(env: Env) -> Seq<Tm> { env.map_values(|p: (Tm, Tm)| p.0) }
spec fn rights(env: Env) -> Seq<Tm> { env.map_values(|p: (Tm, Tm)| p.1) }
proof fn ordav_zero(env: Env, a: Tm, b: Tm)
    requires ordav(env, a, b) == 0, a is Var, b is Var
    ensures index(lefts(env), a) == index(rights(env), b), index(lefts(env), a) is None ==> a == b
    decreases env.len()
{
    if env.len() == 0 { cmp_name_eq(a->Var_0, b->Var_0); cmp_ty_zero(a->Var_1, b->Var_1); }
    else {
        assert(lefts(env).last() == env.last().0); assert(rights(env).last() == env.last().1);
        assert(lefts(env).drop_last() =~= lefts(env.drop_last())); assert(rights(env).drop_last() =~= rights(env.drop_last()));
        if a != env.last().0 && b != env.last().1 { ordav_zero(env.drop_last(), a, b); }
    }
}
proof fn orda_zero(env: Env, a: Tm, b: Tm)
    requires orda(env, a, b) == 0
    ensures below(lefts(env), a) == below(rights(env), b)
    decreases a
{
    match (a, b) {
        (Tm::Var(..), Tm::Var(..)) => ordav_zero(env, a, b),
        (Tm::Const(m, s), Tm::Const(n, t)) => { cmp_name_eq(m, n); cmp_ty_zero(s, t); }
        (Tm::Comb(s1, t1), Tm::Comb(s2, t2)) => { orda_zero(env, *s1, *s2); orda_zero(env, *t1, *t2); }
        (Tm::Abs(n1, y1, t1), Tm::Abs(n2, y2, t2)) => {
            cmp_ty_zero(y1, y2); let p = (Tm::Var(n1, y1), Tm::Var(n2, y2)); orda_zero(env.push(p), *t1, *t2);
            assert(lefts(env.push(p)) =~= lefts(env).push(p.0)); assert(rights(env.push(p)) =~= rights(env).push(p.1));
        }
        _ => {}
    }
}
/// Alpha-equivalent terms are equal in the logic.
pub proof fn aconv_same(a: Tm, b: Tm)
    requires alphaorder(a, b) == 0
    ensures nameless(a) == nameless(b)
{
    orda_zero(seq![], a, b); below_none(a); below_none(b);
    assert(lefts(seq![]) =~= Seq::<Tm>::empty()); assert(rights(seq![]) =~= Seq::<Tm>::empty());
}

// ---------------------------------------------------------------- hypotheses: lists as sets
pub proof fn hs_in(l: Seq<Tm>, p: Term)
    ensures hs(l).contains(p) <==> exists|i: int| 0 <= i < l.len() && nameless(#[trigger] l[i]) == p
{
    let m = l.map_values(|h: Tm| nameless(h));
    if hs(l).contains(p) { let i = choose|i: int| 0 <= i < m.len() && m[i] == p; assert(nameless(l[i]) == p); }
    if exists|i: int| 0 <= i < l.len() && nameless(#[trigger] l[i]) == p { let i = choose|i: int| 0 <= i < l.len() && nameless(#[trigger] l[i]) == p; assert(m[i] == p); }
}
pub proof fn hs_cons(l: Seq<Tm>)
    requires l.len() > 0
    ensures hs(l) == hs(l.skip(1)).insert(nameless(l[0]))
{
    assert forall|p: Term| #[trigger] hs(l).contains(p) == hs(l.skip(1)).insert(nameless(l[0])).contains(p) by {
        hs_in(l, p); hs_in(l.skip(1), p);
        if hs(l).contains(p) { let i = choose|i: int| 0 <= i < l.len() && nameless(#[trigger] l[i]) == p; if i > 0 { assert(l.skip(1)[i - 1] == l[i]); } }
        if hs(l.skip(1)).contains(p) { let i = choose|i: int| 0 <= i < l.skip(1).len() && nameless(#[trigger] l.skip(1)[i]) == p; assert(l[i + 1] == l.skip(1)[i]); }
    }
    assert(hs(l) =~= hs(l.skip(1)).insert(nameless(l[0])));
}
proof fn hs_put(x: Tm, l: Seq<Tm>) ensures hs(seq![x] + l) == hs(l).insert(nameless(x))
{ let k = seq![x] + l; hs_cons(k); assert(k.skip(1) =~= l); assert(k[0] == x); }
pub proof fn hs_empty(l: Seq<Tm>) requires l.len() == 0 ensures hs(l) == Set::<Term>::empty()
{ assert forall|p: Term| !#[trigger] hs(l).contains(p) by { hs_in(l, p); } assert(hs(l) =~= Set::<Term>::empty()); }

pub proof fn union_same(a: Seq<Tm>, b: Seq<Tm>)
    ensures hs(term_union(a, b)) == hs(a) + hs(b)
    decreases a.len() + b.len()
{
    if a.len() == 0 { hs_empty(a); assert(hs(a) + hs(b) =~= hs(b)); }
    else if b.len() == 0 { hs_empty(b); assert(hs(a) + hs(b) =~= hs(a)); }
    else {
        let c = alphaorder(a[0], b[0]); hs_cons(a); hs_cons(b);
        if c == 0 { aconv_same(a[0], b[0]); union_same(a.skip(1), b.skip(1)); hs_put(a[0], term_union(a.skip(1), b.skip(1))); }
        else if c < 0 { union_same(a.skip(1), b); hs_put(a[0], term_union(a.skip(1), b)); }
        else { union_same(a, b.skip(1)); hs_put(b[0], term_union(a, b.skip(1))); }
        assert(hs(term_union(a, b)) =~= hs(a) + hs(b));
    }
}
proof fn remove_near(t: Tm, l: Seq<Tm>)
    ensures hs(l).remove(nameless(t)).subset_of(hs(term_remove(t, l))), hs(term_remove(t, l)).subset_of(hs(l))
    decreases l.len()
{
    if l.len() > 0 {
        let c = alphaorder(t, l[0]); hs_cons(l);
        if c > 0 { remove_near(t, l.skip(1)); hs_put(l[0], term_remove(t, l.skip(1))); } else if c == 0 { aconv_same(t, l[0]); }
    }
}
pub proof fn image_same(l: Seq<Tm>, m: Seq<Tm>)
    requires l.len() == m.len()
    ensures hs(term_image(l, m)) == hs(m)
    decreases l.len()
{
    if l.len() == 0 { assert(l =~= m); } else {
        image_same(l.skip(1), m.skip(1)); hs_cons(m);
        let t = term_image(l.skip(1), m.skip(1));
        if m[0] == l[0] && t == l.skip(1) { hs_cons(l); } else {
            union_same(seq![m[0]], t); hs_put(m[0], seq![]); assert(seq![m[0]] + Seq::<Tm>::empty() =~= seq![m[0]]); hs_empty(seq![]);
            assert(hs(seq![m[0]]) + hs(t) =~= hs(t).insert(nameless(m[0])));
        }
    }
}

// ---------------------------------------------------------------- INST
/// A substitution of named terms as a substitution in HOL.
pub open spec fn as_fun(th: Subst) -> spec_fn(Name, Ty) -> Term { |n: Name, ty: Ty| nameless(lookup(th, Tm::Var(n, ty))) }
/// v becomes z, all others as in s; z is new. Then binding z after is
/// binding v before.
proof fn bind_subst(s2: spec_fn(Name, Ty) -> Term, s: spec_fn(Name, Ty) -> Term, u: Term, k: nat, n: Name, z: Name, ty: Ty)
    requires s2(n, ty) == Term::Free(z, ty),
        forall|m: Name, y: Ty| #[trigger] is_free(m, y, u) && !(m == n && y == ty) ==> s2(m, y) == s(m, y) && !is_free(z, ty, s(m, y))
    ensures bind(subst(s2, u), k, z, ty) == subst(s, bind(u, k, n, ty))
    decreases u
{
    match u {
        Term::Free(m, y) => { assert(is_free(m, y, u)); if !(m == n && y == ty) { bind_miss(s(m, y), k, z, ty); } }
        Term::App(f, x) => {
            assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, *f) && !(m == n && y == ty) implies s2(m, y) == s(m, y) && !is_free(z, ty, s(m, y)) by { assert(is_free(m, y, u)); }
            assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, *x) && !(m == n && y == ty) implies s2(m, y) == s(m, y) && !is_free(z, ty, s(m, y)) by { assert(is_free(m, y, u)); }
            bind_subst(s2, s, *f, k, n, z, ty); bind_subst(s2, s, *x, k, n, z, ty);
        }
        Term::Lam(_, b) => {
            assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, *b) && !(m == n && y == ty) implies s2(m, y) == s(m, y) && !is_free(z, ty, s(m, y)) by { assert(is_free(m, y, u)); }
            bind_subst(s2, s, *b, k + 1, n, z, ty);
        }
        _ => {}
    }
}
pub open spec fn same_var() -> spec_fn(Name, Ty) -> Term { |n: Name, ty: Ty| Term::Free(n, ty) }
proof fn subst_id(u: Term)
    ensures subst(same_var(), u) == u
    decreases u
{ match u { Term::App(f, x) => { subst_id(*f); subst_id(*x); } Term::Lam(_, b) => subst_id(*b), _ => {} } }
/// If a term does not change, neither do its free variables.
proof fn subst_fix(s: spec_fn(Name, Ty) -> Term, u: Term, m: Name, y: Ty)
    requires subst(s, u) == u, is_free(m, y, u)
    ensures s(m, y) == Term::Free(m, y)
    decreases u
{ match u { Term::App(f, x) => { if is_free(m, y, *f) { subst_fix(s, *f, m, y); } else { subst_fix(s, *x, m, y); } } Term::Lam(_, b) => subst_fix(s, *b, m, y), _ => {} } }
/// Free variables of what is substituted are free in the result.
proof fn subst_free(s: spec_fn(Name, Ty) -> Term, u: Term, m: Name, y: Ty, n: Name, ty: Ty)
    requires is_free(m, y, u), is_free(n, ty, s(m, y))
    ensures is_free(n, ty, subst(s, u))
    decreases u
{ match u { Term::App(f, x) => { if is_free(m, y, *f) { subst_free(s, *f, m, y, n, ty); } else { subst_free(s, *x, m, y, n, ty); } } Term::Lam(_, b) => subst_free(s, *b, m, y, n, ty), _ => {} } }

proof fn lookup_without(th: Subst, v: Tm, w: Tm)
    ensures lookup(without(th, v), w) == if w == v { v } else { lookup(th, w) }
    decreases th.len()
{
    without_in(th, v);
    if w == v { lookup_miss(without(th, v), v); } else if th.len() == 0 { reveal(Seq::filter); } else {
        let t = th.skip(1); lookup_without(t, v, w);
        assert(th =~= seq![th[0]] + t);
        without_front(th[0], t, v);
        let r = without(th, v);
        if th[0].1 != v { assert(r[0] == th[0]); assert(r.skip(1) =~= without(t, v)); }
    }
}
proof fn without_front(p: (Tm, Tm), t: Subst, v: Tm)
    ensures without(seq![p] + t, v) == if p.1 != v { seq![p] + without(t, v) } else { without(t, v) }
    decreases t.len()
{
    let l = seq![p] + t;
    if t.len() == 0 {
        assert(l =~= Seq::<(Tm, Tm)>::empty().push(p)); without_push(seq![], p, v);
        assert(without(seq![], v) =~= Seq::<(Tm, Tm)>::empty()) by { reveal(Seq::filter); }
        assert(t =~= Seq::<(Tm, Tm)>::empty()); assert(seq![p] + Seq::<(Tm, Tm)>::empty() =~= Seq::<(Tm, Tm)>::empty().push(p));
    } else {
        let i = t.drop_last(); let x = t.last();
        without_front(p, i, v); assert(t =~= i.push(x)); assert(l =~= (seq![p] + i).push(x));
        without_push(seq![p] + i, x, v); without_push(i, x, v);
        assert((seq![p] + without(i, v)).push(x) =~= seq![p] + without(i, v).push(x));
    }
}

/// Longest name of a free variable.
pub open spec fn longest(t: Tm) -> nat
    decreases t
{
    match t {
        Tm::Var(n, _) => n.len(),
        Tm::Const(..) => 0,
        Tm::Comb(f, x) => if longest(*f) > longest(*x) { longest(*f) } else { longest(*x) },
        Tm::Abs(_, _, b) => longest(*b),
    }
}
pub proof fn longest_is(t: Tm, n: Name, ty: Ty)
    requires vfree_in(Tm::Var(n, ty), t)
    ensures n.len() <= longest(t)
    decreases t
{ match t { Tm::Comb(f, x) => { if vfree_in(Tm::Var(n, ty), *f) { longest_is(*f, n, ty); } else { longest_is(*x, n, ty); } } Tm::Abs(_, _, b) => longest_is(*b, n, ty), _ => {} } }
proof fn least(avoid: spec_fn(Tm) -> bool, n: Name, ty: Ty, k: nat)
    requires !avoid(Tm::Var(primes(n, k), ty))
    ensures exists|j: nat| is_variant_count(avoid, n, ty, j)
    decreases k
{
    if exists|j: nat| j < k && !avoid(Tm::Var(#[trigger] primes(n, j), ty)) { let j = choose|j: nat| j < k && !avoid(Tm::Var(#[trigger] primes(n, j), ty)); least(avoid, n, ty, j); }
    else { assert(is_variant_count(avoid, n, ty, k)); }
}
/// `variant` finds a name, if the names to avoid are not too long.
pub proof fn variant_new(avoid: spec_fn(Tm) -> bool, n: Name, ty: Ty, max: nat)
    requires forall|m: Name, y: Ty| #[trigger] avoid(Tm::Var(m, y)) ==> m.len() <= max
    ensures !avoid(Tm::Var(variant(avoid, n, ty), ty))
{ primes_len(n, max + 1); least(avoid, n, ty, max + 1); }

/// `vsubst` renames binders where needed; in the logic it is `subst`.
pub proof fn vsubst_same(th: Subst, t: Tm)
    ensures nameless(vsubst(th, t)) == subst(as_fun(th), nameless(t))
    decreases t
{
    match t {
        Tm::Var(..) => {}
        Tm::Const(..) => {}
        Tm::Comb(f, x) => { vsubst_same(th, *f); vsubst_same(th, *x); }
        Tm::Abs(n, ty, b) => {
            let v = Tm::Var(n, ty); let th1 = without(th, v); let s1 = vsubst(th1, *b); let u = nameless(*b);
            let (s, r) = (as_fun(th), as_fun(th1));
            vsubst_same(th1, *b);
            lookup_without(th, v, v);
            assert forall|m: Name, y: Ty| !(m == n && y == ty) implies #[trigger] r(m, y) == s(m, y) by { lookup_without(th, v, Tm::Var(m, y)); }
            if th1.len() == 0 || s1 == *b {
                assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, u) && !(m == n && y == ty) implies same_var()(m, y) == s(m, y) && !is_free(n, ty, s(m, y)) by {
                    if th1.len() > 0 { subst_fix(r, u, m, y); }
                    assert(r(m, y) == Term::Free(m, y));
                }
                bind_subst(same_var(), s, u, 0, n, n, ty); subst_id(u);
            } else if captures(th1, v, *b) {
                let z = variant(free_in(s1), n, ty); let th2 = seq![(Tm::Var(z, ty), v)] + th1; let q = as_fun(th2);
                assert forall|m: Name, y: Ty| #[trigger] free_in(s1)(Tm::Var(m, y)) implies m.len() <= longest(s1) by { longest_is(s1, m, y); }
                variant_new(free_in(s1), n, ty, longest(s1));
                vsubst_same(th2, *b);
                assert(th2[0].1 == v); assert(th2.skip(1) =~= th1);
                assert(q(n, ty) == Term::Free(z, ty));
                assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, u) && !(m == n && y == ty) implies q(m, y) == s(m, y) && !is_free(z, ty, s(m, y)) by {
                    assert(q(m, y) == r(m, y)); assert(r(m, y) == s(m, y));
                    if is_free(z, ty, s(m, y)) { subst_free(r, u, m, y, z, ty); free_same(s1, z, ty); }
                }
                bind_subst(q, s, u, 0, n, z, ty);
            } else {
                assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, u) && !(m == n && y == ty) implies r(m, y) == s(m, y) && !is_free(n, ty, s(m, y)) by {
                    let w = Tm::Var(m, y); free_same(*b, m, y); lookup_in(th1, w); assert(r(m, y) == s(m, y));
                    if lookup(th1, w) != w { let i = choose|i: int| 0 <= i < th1.len() && th1[i].1 == w && lookup(th1, w) == #[trigger] th1[i].0; assert(!vfree_in(v, th1[i].0)); free_same(th1[i].0, n, ty); }
                }
                bind_subst(r, s, u, 0, n, n, ty);
            }
        }
    }
}

// ---------------------------------------------------------------- INST_TYPE
pub open spec fn as_tyfun(th: TySubst) -> spec_fn(Name) -> Ty { |a: Name| ty_lookup(th, a) }
pub proof fn type_subst_same(th: TySubst, t: Ty)
    ensures type_subst(th, t) == subst_ty(as_tyfun(th), t)
    decreases t
{
    if let Ty::App(n, l) = t {
        assert forall|i: int| 0 <= i < l.len() implies type_subst(th, #[trigger] l[i]) == subst_ty(as_tyfun(th), l[i]) by { type_subst_same(th, l[i]); }
        assert(type_subst(th, t)->App_1 =~= subst_ty(as_tyfun(th), t)->App_1);
    }
}
/// No other free variable becomes equal to the bound one: then binding and
/// instantiation commute.
proof fn bind_types(s: spec_fn(Name) -> Ty, u: Term, k: nat, n: Name, ty: Ty)
    requires forall|m: Name, y: Ty| #[trigger] is_free(m, y, u) && !(m == n && y == ty) ==> !(m == n && subst_ty(s, y) == subst_ty(s, ty))
    ensures bind(subst_tys(s, u), k, n, subst_ty(s, ty)) == subst_tys(s, bind(u, k, n, ty))
    decreases u
{
    match u {
        Term::Free(m, y) => { assert(is_free(m, y, u)); }
        Term::App(f, x) => {
            assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, *f) && !(m == n && y == ty) implies !(m == n && subst_ty(s, y) == subst_ty(s, ty)) by { assert(is_free(m, y, u)); }
            assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, *x) && !(m == n && y == ty) implies !(m == n && subst_ty(s, y) == subst_ty(s, ty)) by { assert(is_free(m, y, u)); }
            bind_types(s, *f, k, n, ty); bind_types(s, *x, k, n, ty);
        }
        Term::Lam(_, b) => {
            assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, *b) && !(m == n && y == ty) implies !(m == n && subst_ty(s, y) == subst_ty(s, ty)) by { assert(is_free(m, y, u)); }
            bind_types(s, *b, k + 1, n, ty);
        }
        _ => {}
    }
}
/// w keeps its identity: the innermost binder with its instance is its own.
pub open spec fn kept(env: Env, th: TySubst, n: Name, ty: Ty) -> bool { env_lookup(env, Tm::Var(n, ty), Tm::Var(n, type_subst(th, ty))) == Tm::Var(n, ty) }
proof fn kept_push(env: Env, th: TySubst, n: Name, ty: Ty, m: Name, y: Ty)
    requires kept(env.push((Tm::Var(n, ty), Tm::Var(n, type_subst(th, ty)))), th, m, y), !(m == n && y == ty)
    ensures kept(env, th, m, y), !(m == n && type_subst(th, y) == type_subst(th, ty))
{ let p = (Tm::Var(n, ty), Tm::Var(n, type_subst(th, ty))); assert(env.push(p).last() == p); assert(env.push(p).drop_last() =~= env); }

/// If `inst` returns a term, it is the instance in the sense of the logic.
pub proof fn inst_same(fuel: nat, env: Env, th: TySubst, t: Tm)
    requires inst(fuel, env, th, t) is Ok
    ensures nameless(inst(fuel, env, th, t)->Ok_0) == subst_tys(as_tyfun(th), nameless(t)),
        forall|m: Name, y: Ty| #[trigger] vfree_in(Tm::Var(m, y), t) ==> kept(env, th, m, y)
    decreases fuel
{
    let fu = (fuel - 1) as nat; let s = as_tyfun(th);
    match t {
        Tm::Var(n, ty) => { type_subst_same(th, ty); assert forall|m: Name, y: Ty| #[trigger] vfree_in(Tm::Var(m, y), t) implies kept(env, th, m, y) by { assert(Tm::Var(m, y) == t); } }
        Tm::Const(n, ty) => { type_subst_same(th, ty); }
        Tm::Comb(f, x) => {
            inst_same(fu, env, th, *f); inst_same(fu, env, th, *x);
            assert forall|m: Name, y: Ty| #[trigger] vfree_in(Tm::Var(m, y), t) implies kept(env, th, m, y) by { assert(vfree_in(Tm::Var(m, y), *f) || vfree_in(Tm::Var(m, y), *x)); }
        }
        Tm::Abs(n, ty, b) => {
            let ty2 = type_subst(th, ty); let y2 = Tm::Var(n, ty2); let e = env.push((Tm::Var(n, ty), y2));
            type_subst_same(th, ty);
            if inst(fu, e, th, *b) is Ok {
                inst_same(fu, e, th, *b);
                assert forall|m: Name, y: Ty| #[trigger] vfree_in(Tm::Var(m, y), *b) && !(m == n && y == ty) implies kept(env, th, m, y) && !(m == n && type_subst(th, y) == ty2) by { kept_push(env, th, n, ty, m, y); }
                assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, nameless(*b)) && !(m == n && y == ty) implies !(m == n && subst_ty(s, y) == subst_ty(s, ty)) by { free_same(*b, m, y); type_subst_same(th, y); }
                bind_types(s, nameless(*b), 0, n, ty);
                assert forall|m: Name, y: Ty| #[trigger] vfree_in(Tm::Var(m, y), t) implies kept(env, th, m, y) by { assert(vfree_in(Tm::Var(m, y), *b)); }
            } else {
                let av = inst_free(th, *b); let z = variant(av, n, ty2);
                assert forall|m: Name, y: Ty| #[trigger] av(Tm::Var(m, y)) implies m.len() <= longest(*b) by {
                    let (m2, y3) = choose|m2: Name, y3: Ty| #[trigger] vfree_in(Tm::Var(m2, y3), *b) && Tm::Var(m, y) == Tm::Var(m2, type_subst(th, y3)); longest_is(*b, m2, y3); }
                variant_new(av, n, ty2, longest(*b));
                assert(!vfree_in(Tm::Var(z, ty), *b)) by { if vfree_in(Tm::Var(z, ty), *b) { assert(av(Tm::Var(z, ty2))); } }
                let ren = seq![(Tm::Var(z, ty), Tm::Var(n, ty))]; let q = as_fun(ren); let b1 = vsubst(ren, *b); let u = nameless(*b);
                let e2 = env.push((Tm::Var(z, ty), Tm::Var(z, ty2)));
                inst_same(fu, e2, th, b1);
                vsubst_same(ren, *b);
                assert(ren[0].1 == Tm::Var(n, ty)); assert(q(n, ty) == Term::Free(z, ty));
                assert forall|m: Name, y: Ty| !(m == n && y == ty) implies #[trigger] q(m, y) == Term::Free(m, y) by { lookup_miss(ren, Tm::Var(m, y)); }
                assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, u) && !(m == n && y == ty) implies q(m, y) == same_var()(m, y) && !is_free(z, ty, same_var()(m, y)) by { free_same(*b, m, y); assert(q(m, y) == Term::Free(m, y)); }
                bind_subst(q, same_var(), u, 0, n, z, ty); subst_id(bind(u, 0, n, ty));
                assert forall|m: Name, y: Ty| #[trigger] is_free(m, y, nameless(b1)) && !(m == z && y == ty) implies !(m == z && subst_ty(s, y) == subst_ty(s, ty)) by { free_same(b1, m, y); type_subst_same(th, y); kept_push(env, th, z, ty, m, y); }
                bind_types(s, nameless(b1), 0, z, ty);
                assert forall|m: Name, y: Ty| #[trigger] vfree_in(Tm::Var(m, y), t) implies kept(env, th, m, y) by {
                    free_same(*b, m, y); assert(q(m, y) == Term::Free(m, y)); subst_free(q, u, m, y, m, y); free_same(b1, m, y); kept_push(env, th, z, ty, m, y); }
            }
        }
    }
}

// ---------------------------------------------------------------- soundness of the primitive rules
pub proof fn proved_eq(T: Theory, a: Thm)
    requires sane(T), proved(T, a), is_eq(a.c)
    ensures nameless(a.c) == eq(type_of(eq_l(a.c)), nameless(eq_l(a.c)), nameless(eq_r(a.c))), type_of(eq_r(a.c)) == type_of(eq_l(a.c)),
        has_type(T, nameless(eq_l(a.c)), type_of(eq_l(a.c))), has_type(T, nameless(eq_r(a.c)), type_of(eq_l(a.c))),
        *a.c->Comb_0 == comb(Tm::Const(n_eq(), fun_ty(type_of(eq_l(a.c)), fun_ty(type_of(eq_l(a.c)), bool_ty()))), eq_l(a.c))
{ provable_is_typed(T, hyps(a), nameless(a.c)); eq_shape(T, a.c); }
pub proof fn no_hyps(c: Tm) ensures hyps(Thm { hyps: seq![], c }) == Set::<Term>::empty() { hs_empty(seq![]); }

pub proof fn ok_refl(T: Theory, t: Tm, r: Thm)
    requires sane(T), fine(T, t), refl_result(t, r)
    ensures proved(T, r)
{ type_same(T, t); mk_eq_is(t, t); no_hyps(mk_eq(t, t)); by_refl(T, nameless(t), type_of(t)); }
pub proof fn ok_assume(T: Theory, t: Tm, r: Thm)
    requires sane(T), fine(T, t), assume_result(t, r)
    ensures proved(T, r)
{
    type_same(T, t); by_assume(T, nameless(t)); hs_put(t, seq![]); hs_empty(seq![]);
    assert(seq![t] + Seq::<Tm>::empty() =~= seq![t]); assert(Set::<Term>::empty().insert(nameless(t)) =~= set![nameless(t)]);
}
pub proof fn ok_beta(T: Theory, t: Tm, r: Thm)
    requires sane(T), fine(T, t), beta_result(t, r)
    ensures proved(T, r)
{
    reveal_with_fuel(nameless, 3);
    let f = *t->Comb_0; let x = *t->Comb_1; let (n, ty, b) = (f->Abs_0, f->Abs_1, *f->Abs_2);
    assert(fine(T, f)); assert(f == abs(n, ty, b)); abs_fine(T, n, ty, b);
    type_same(T, t); mk_eq_is(t, b); no_hyps(mk_eq(t, b));
    assert(nameless(t) == app(lam(n, ty, nameless(b)), Term::Free(n, ty)));
    type_same(T, b); by_beta(T, n, ty, type_of(b), nameless(b)); assert(fun_ty(ty, type_of(b))->App_1[1] == type_of(b));
    assert(type_of(f) == fun_ty(ty, type_of(b))); assert(type_of(t) == type_of(b));
}
pub proof fn ok_trans(T: Theory, a: Thm, b: Thm, r: Thm)
    requires sane(T), proved(T, a), proved(T, b), trans_result(a, b, r)
    ensures proved(T, r)
{
    reveal_with_fuel(nameless, 4);
    proved_eq(T, a); proved_eq(T, b); aconv_same(eq_r(a.c), eq_l(b.c)); union_same(a.hyps, b.hyps);
    by_trans(T, hyps(a), hyps(b), type_of(eq_l(a.c)), nameless(eq_l(a.c)), nameless(eq_r(a.c)), nameless(eq_r(b.c)));
}
pub proof fn ok_mk_comb(T: Theory, a: Thm, b: Thm, r: Thm)
    requires sane(T), proved(T, a), proved(T, b), mk_comb_result(a, b, r)
    ensures proved(T, r)
{
    proved_eq(T, a); proved_eq(T, b); union_same(a.hyps, b.hyps);
    let t = type_of(eq_l(a.c)); assert(t->App_1 =~= seq![dom(t), cod(t)]); assert(t == fun_ty(dom(t), cod(t)));
    mk_eq_is(comb(eq_l(a.c), eq_l(b.c)), comb(eq_r(a.c), eq_r(b.c)));
    by_mk_comb(T, hyps(a), hyps(b), dom(t), cod(t), nameless(eq_l(a.c)), nameless(eq_r(a.c)), nameless(eq_l(b.c)), nameless(eq_r(b.c)));
}
pub proof fn ok_abs(T: Theory, v: Tm, a: Thm, r: Thm)
    requires sane(T), fine(T, v), proved(T, a), abs_result(v, a, r)
    ensures proved(T, r)
{
    let (n, ty) = (v->Var_0, v->Var_1); proved_eq(T, a);
    assert forall|p: Term| #[trigger] hyps(a).contains(p) implies !is_free(n, ty, p) by { hs_in(a.hyps, p); let i = choose|i: int| 0 <= i < a.hyps.len() && nameless(#[trigger] a.hyps[i]) == p; free_same(a.hyps[i], n, ty); }
    mk_eq_is(abs(n, ty, eq_l(a.c)), abs(n, ty, eq_r(a.c)));
    by_abs(T, hyps(a), n, ty, type_of(eq_l(a.c)), nameless(eq_l(a.c)), nameless(eq_r(a.c)));
}
pub proof fn ok_eq_mp(T: Theory, a: Thm, b: Thm, r: Thm)
    requires sane(T), proved(T, a), proved(T, b), eq_mp_result(a, b, r)
    ensures proved(T, r)
{
    proved_eq(T, a); aconv_same(eq_l(a.c), b.c); union_same(a.hyps, b.hyps);
    provable_is_typed(T, hyps(b), nameless(b.c));
    by_eq_mp(T, hyps(a), hyps(b), nameless(b.c), nameless(eq_r(a.c)));
}
/// Here the list may keep a hypothesis twice: hence the rule for more hypotheses.
pub proof fn ok_deduct(T: Theory, a: Thm, b: Thm, r: Thm)
    requires sane(T), proved(T, a), proved(T, b), deduct_result(a, b, r)
    ensures proved(T, r)
{
    let (p, q) = (nameless(a.c), nameless(b.c));
    provable_is_typed(T, hyps(a), p); provable_is_typed(T, hyps(b), q); type_same(T, a.c); mk_eq_is(a.c, b.c);
    remove_near(b.c, a.hyps); remove_near(a.c, b.hyps); union_same(term_remove(b.c, a.hyps), term_remove(a.c, b.hyps));
    by_deduct(T, hyps(a), hyps(b), p, q);
    by_more(T, hyps(a).remove(q) + hyps(b).remove(p), hyps(r), nameless(r.c));
}
/// l, with f applied to all members, as sets
pub proof fn hs_map(l: Seq<Tm>, m: Seq<Tm>, f: spec_fn(Term) -> Term)
    requires l.len() == m.len(), forall|i: int| 0 <= i < l.len() ==> nameless(#[trigger] m[i]) == f(nameless(l[i]))
    ensures hs(m) == hs(l).map(f)
{
    assert forall|p: Term| #[trigger] hs(m).contains(p) == hs(l).map(f).contains(p) by {
        hs_in(m, p);
        if hs(m).contains(p) { let i = choose|i: int| 0 <= i < m.len() && nameless(#[trigger] m[i]) == p; hs_in(l, nameless(l[i])); assert(hs(l).contains(nameless(l[i]))); assert(p == f(nameless(l[i]))); }
        if hs(l).map(f).contains(p) { let q = choose|q: Term| hs(l).contains(q) && p == f(q); hs_in(l, q); let i = choose|i: int| 0 <= i < l.len() && nameless(#[trigger] l[i]) == q; assert(nameless(m[i]) == p); }
    }
    assert(hs(m) =~= hs(l).map(f));
}
pub proof fn ok_inst(T: Theory, th: Subst, a: Thm, r: Thm)
    requires sane(T), proved(T, a), forall|i: int| 0 <= i < th.len() ==> fine(T, (#[trigger] th[i]).0), inst_result(th, a, r)
    ensures proved(T, r)
{
    let s = as_fun(th); let m = a.hyps.map_values(|h: Tm| vsubst(th, h));
    assert forall|n: Name, ty: Ty| is_type(T, ty) implies has_type(T, #[trigger] s(n, ty), ty) by {
        let v = Tm::Var(n, ty); lookup_in(th, v);
        if lookup(th, v) != v { let i = choose|i: int| 0 <= i < th.len() && th[i].1 == v && lookup(th, v) == #[trigger] th[i].0; type_same(T, th[i].0); }
    }
    vsubst_same(th, a.c); image_same(a.hyps, m);
    let f = |t: Term| subst(s, t);
    assert forall|i: int| 0 <= i < a.hyps.len() implies nameless(#[trigger] m[i]) == f(nameless(a.hyps[i])) by { vsubst_same(th, a.hyps[i]); }
    hs_map(a.hyps, m, f);
    by_inst(T, hyps(a), nameless(a.c), s);
}
pub proof fn ok_inst_type(T: Theory, th: TySubst, a: Thm, r: Thm)
    requires sane(T), proved(T, a), forall|i: int| 0 <= i < th.len() ==> is_type(T, (#[trigger] th[i]).0), inst_type_result(th, a, r)
    ensures proved(T, r)
{
    let s = as_tyfun(th); let m = a.hyps.map_values(|h: Tm| inst_top(th, h)->Ok_0);
    assert forall|x: Name| is_type(T, #[trigger] s(x)) by { ty_lookup_ok(T, th, x); }
    inst_same(size(a.c), seq![], th, a.c); image_same(a.hyps, m);
    let f = |t: Term| subst_tys(s, t);
    assert forall|i: int| 0 <= i < a.hyps.len() implies nameless(#[trigger] m[i]) == f(nameless(a.hyps[i])) by { assert(inst_top(th, a.hyps[i]) is Ok); inst_same(size(a.hyps[i]), seq![], th, a.hyps[i]); }
    hs_map(a.hyps, m, f);
    by_inst_type(T, hyps(a), nameless(a.c), s);
}
proof fn ty_lookup_ok(T: Theory, th: TySubst, a: Name)
    requires forall|i: int| 0 <= i < th.len() ==> is_type(T, (#[trigger] th[i]).0)
    ensures is_type(T, ty_lookup(th, a))
    decreases th.len()
{ if th.len() > 0 { assert(is_type(T, th[0].0)); assert forall|i: int| 0 <= i < th.skip(1).len() implies is_type(T, (#[trigger] th.skip(1)[i]).0) by { assert(is_type(T, th[i + 1].0)); } ty_lookup_ok(T, th.skip(1), a); } }
}
