//! Facts about `syntax.rs` alone, for example that a substitution for variables
//! that do not occur changes nothing.
use crate::trace::syntax::*;
use vstd::prelude::*;
verus! {

/// The bytes of the fixed names.
pub proof fn names()
    ensures n_bool() =~= seq![98u8, 111, 111, 108], n_fun() =~= seq![102u8, 117, 110], n_ind() =~= seq![105u8, 110, 100], n_eq() =~= seq![61u8],
        n_select() =~= seq![64u8], n_A() =~= seq![65u8], n_a() =~= seq![97u8], n_r() =~= seq![114u8]
{ reveal_strlit("bool"); reveal_strlit("fun"); reveal_strlit("ind"); reveal_strlit("="); reveal_strlit("@"); reveal_strlit("A"); reveal_strlit("a"); reveal_strlit("r"); }

pub proof fn cmp_name_refl(a: Name)
    ensures cmp_name(a, a) == 0
    decreases a.len()
{ if a.len() > 0 { cmp_name_refl(a.skip(1)); } }
pub proof fn cmp_name_eq(a: Name, b: Name)
    ensures cmp_name(a, b) == 0 <==> a == b
    decreases a.len()
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        cmp_name_eq(a.skip(1), b.skip(1));
        if a.skip(1) == b.skip(1) { assert(a =~= seq![a[0]] + a.skip(1)); assert(b =~= seq![b[0]] + b.skip(1)); }
    } else if a.len() == 0 && b.len() == 0 { assert(a =~= b); }
}
pub proof fn cmp_ty_refl(a: Ty)
    ensures cmp_ty(a, a) == 0
    decreases a, 1nat, 0int
{
    match a { Ty::Var(n) => cmp_name_refl(n), Ty::App(n, s) => { cmp_name_refl(n); cmp_tys_refl(a, s, 0); } }
}
proof fn cmp_tys_refl(a: Ty, s: Seq<Ty>, i: nat)
    requires a matches Ty::App(_, s2) && s2 == s, i <= s.len()
    ensures cmp_tys(a, s, s, i) == 0
    decreases a, 0nat, s.len() - i
{ if i < s.len() { cmp_ty_refl(s[i as int]); cmp_tys_refl(a, s, i + 1); } }

pub open spec fn trivial(env: Env) -> bool { forall|i: int| 0 <= i < env.len() ==> (#[trigger] env[i]).0 == env[i].1 }
pub proof fn orda_refl(env: Env, t: Tm)
    requires trivial(env)
    ensures orda(env, t, t) == 0
    decreases t
{
    match t {
        Tm::Var(n, ty) => ordav_refl(env, t),
        Tm::Const(n, ty) => { cmp_name_refl(n); cmp_ty_refl(ty); }
        Tm::Comb(f, x) => { orda_refl(env, *f); orda_refl(env, *x); }
        Tm::Abs(n, ty, b) => { cmp_ty_refl(ty); orda_refl(env.push((Tm::Var(n, ty), Tm::Var(n, ty))), *b); }
    }
}
proof fn ordav_refl(env: Env, t: Tm)
    requires trivial(env), t is Var
    ensures ordav(env, t, t) == 0
    decreases env.len()
{
    if env.len() == 0 { cmp_name_refl(t->Var_0); cmp_ty_refl(t->Var_1); }
    else { assert(env.last() == env[env.len() - 1]); assert(trivial(env.drop_last())) by { assert forall|i: int| 0 <= i < env.drop_last().len() implies (#[trigger] env.drop_last()[i]).0 == env.drop_last()[i].1 by { assert(env[i].0 == env[i].1); } } ordav_refl(env.drop_last(), t); }
}

// ---------------------------------------------------------------- vsubst
/// no variable of the substitution is free in t
pub open spec fn misses(th: Subst, t: Tm) -> bool { forall|i: int| 0 <= i < th.len() ==> !vfree_in((#[trigger] th[i]).1, t) }

pub proof fn lookup_miss(th: Subst, v: Tm)
    requires forall|i: int| 0 <= i < th.len() ==> (#[trigger] th[i]).1 != v
    ensures lookup(th, v) == v
    decreases th.len()
{ if th.len() > 0 { assert(th[0].1 != v); assert forall|i: int| 0 <= i < th.skip(1).len() implies (#[trigger] th.skip(1)[i]).1 != v by { assert(th[i + 1].1 != v); } lookup_miss(th.skip(1), v); } }
pub proof fn lookup_in(th: Subst, v: Tm)
    ensures lookup(th, v) == v || exists|i: int| 0 <= i < th.len() && th[i].1 == v && lookup(th, v) == #[trigger] th[i].0
    decreases th.len()
{
    if th.len() > 0 {
        if th[0].1 == v { assert(lookup(th, v) == th[0].0); }
        else { lookup_in(th.skip(1), v);
            if lookup(th, v) != v { let i = choose|i: int| 0 <= i < th.skip(1).len() && th.skip(1)[i].1 == v && lookup(th.skip(1), v) == #[trigger] th.skip(1)[i].0; assert(th.skip(1)[i] == th[i + 1]); assert(lookup(th, v) == th[i + 1].0); } }
    }
}
pub proof fn without_push(th: Subst, p: (Tm, Tm), v: Tm)
    ensures without(th.push(p), v) == if p.1 != v { without(th, v).push(p) } else { without(th, v) }
{
    reveal(Seq::filter);
    assert(th.push(p).drop_last() =~= th);
}
pub proof fn without_in(th: Subst, v: Tm)
    ensures forall|i: int| 0 <= i < without(th, v).len() ==> (#[trigger] without(th, v)[i]).1 != v && th.contains(without(th, v)[i]),
        (forall|i: int| 0 <= i < th.len() ==> (#[trigger] th[i]).1 != v) ==> without(th, v) == th,
    decreases th.len()
{
    if th.len() == 0 { reveal(Seq::filter); } else {
        let t = th.drop_last();
        assert(th =~= t.push(th.last()));
        without_push(t, th.last(), v);
        without_in(t, v);
        assert forall|i: int| 0 <= i < without(th, v).len() implies (#[trigger] without(th, v)[i]).1 != v && th.contains(without(th, v)[i]) by {
            if i < without(t, v).len() {
                let x = without(t, v)[i];
                assert(x.1 != v && t.contains(x));
                let j = choose|j: int| 0 <= j < t.len() && t[j] == x;
                assert(th[j] == x);
            } else { assert(th[th.len() - 1] == th.last()); }
        }
        if forall|i: int| 0 <= i < th.len() ==> (#[trigger] th[i]).1 != v {
            assert(th[th.len() - 1].1 != v);
            assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).1 != v by { assert(th[i].1 != v); }
        }
    }
}
/// Substituting for variables that do not occur changes nothing.
pub proof fn vsubst_miss(th: Subst, t: Tm)
    requires misses(th, t)
    ensures vsubst(th, t) == t
    decreases t
{
    match t {
        Tm::Var(..) => { assert forall|i: int| 0 <= i < th.len() implies (#[trigger] th[i]).1 != t by { assert(!vfree_in(th[i].1, t)); } lookup_miss(th, t); }
        Tm::Const(..) => {}
        Tm::Comb(f, x) => { assert(misses(th, *f)); assert(misses(th, *x)); vsubst_miss(th, *f); vsubst_miss(th, *x); }
        Tm::Abs(n, ty, s) => {
            let v = Tm::Var(n, ty); let th1 = without(th, v);
            without_in(th, v);
            assert forall|i: int| 0 <= i < th1.len() implies !vfree_in((#[trigger] th1[i]).1, *s) by {
                let j = choose|j: int| 0 <= j < th.len() && th[j] == th1[i]; assert(!vfree_in(th[j].1, t)); }
            vsubst_miss(th1, *s);
        }
    }
}
pub open spec fn renaming(th: Subst) -> bool { forall|i: int| 0 <= i < th.len() ==> (#[trigger] th[i]).0 is Var }
pub proof fn vsubst_size(th: Subst, t: Tm)
    requires renaming(th)
    ensures size(vsubst(th, t)) == size(t)
    decreases t
{
    match t {
        Tm::Var(..) => { lookup_in(th, t); }
        Tm::Const(..) => {}
        Tm::Comb(f, x) => { vsubst_size(th, *f); vsubst_size(th, *x); }
        Tm::Abs(n, ty, s) => {
            let v = Tm::Var(n, ty); let th1 = without(th, v);
            without_in(th, v);
            assert(renaming(th1)) by { assert forall|i: int| 0 <= i < th1.len() implies (#[trigger] th1[i]).0 is Var by { let j = choose|j: int| 0 <= j < th.len() && th[j] == th1[i]; assert(th[j].0 is Var); } }
            vsubst_size(th1, *s);
            let s1 = vsubst(th1, *s);
            let n2 = variant(free_in(s1), n, ty);
            vsubst_size(seq![(Tm::Var(n2, ty), v)] + th1, *s);
        }
    }
}

// ---------------------------------------------------------------- inst
/// inst with enough fuel
pub open spec fn insts(env: Env, th: TySubst, t: Tm) -> IRes { inst(size(t), env, th, t) }

pub proof fn inst_fuel(f: nat, env: Env, th: TySubst, t: Tm)
    requires f >= size(t)
    ensures inst(f, env, th, t) == insts(env, th, t)
    decreases f
{
    let g = size(t);
    let fu = (f - 1) as nat; let gu = (g - 1) as nat;
    match t {
        Tm::Comb(a, b) => {
            inst_fuel(fu, env, th, *a); inst_fuel(fu, env, th, *b);
            if gu < f { inst_fuel(gu, env, th, *a); inst_fuel(gu, env, th, *b); }
        }
        Tm::Abs(n, ty, b) => {
            let ty2 = type_subst(th, ty); let y2 = Tm::Var(n, ty2);
            let e = env.push((Tm::Var(n, ty), y2));
            inst_fuel(fu, e, th, *b); inst_fuel(gu, e, th, *b);
            let z = variant(inst_free(th, *b), n, ty2);
            let th0 = seq![(Tm::Var(z, ty), Tm::Var(n, ty))];
            vsubst_size(th0, *b);
            let e2 = env.push((Tm::Var(z, ty), Tm::Var(z, ty2)));
            inst_fuel(fu, e2, th, vsubst(th0, *b)); inst_fuel(gu, e2, th, vsubst(th0, *b));
        }
        _ => {}
    }
}
pub open spec fn no_tyvars(t: Tm) -> bool { forall|a: Name| !#[trigger] tm_has_tyvar(a, t) }
pub open spec fn ty_no_tyvars(t: Ty) -> bool { forall|a: Name| !#[trigger] ty_has_var(a, t) }
pub proof fn type_subst_id(th: TySubst, t: Ty)
    requires ty_no_tyvars(t)
    ensures type_subst(th, t) == t
    decreases t
{
    match t {
        Ty::Var(a) => { assert(ty_has_var(a, t)); }
        Ty::App(n, s) => {
            assert forall|i: int| 0 <= i < s.len() implies type_subst(th, #[trigger] s[i]) == s[i] by {
                assert forall|a: Name| !#[trigger] ty_has_var(a, s[i]) by { assert(!ty_has_var(a, t)); }
                type_subst_id(th, s[i]);
            }
            assert(type_subst(th, t)->App_1 =~= s);
        }
    }
}
pub proof fn env_lookup_triv(env: Env, d: Tm)
    requires trivial(env)
    ensures env_lookup(env, d, d) == d
    decreases env.len()
{ if env.len() > 0 { assert(env.last() == env[env.len() - 1]); assert(trivial(env.drop_last())) by { assert forall|i: int| 0 <= i < env.drop_last().len() implies (#[trigger] env.drop_last()[i]).0 == env.drop_last()[i].1 by { assert(env[i].0 == env[i].1); } } env_lookup_triv(env.drop_last(), d); } }
/// Without type variables, and outside of changed binders, inst is the identity.
pub proof fn inst_id(f: nat, env: Env, th: TySubst, t: Tm)
    requires no_tyvars(t), trivial(env), f >= size(t)
    ensures inst(f, env, th, t) == IRes::Ok(t)
    decreases f
{
    let fu = (f - 1) as nat;
    match t {
        Tm::Var(n, ty) => { assert(ty_no_tyvars(ty)) by { assert forall|a: Name| !#[trigger] ty_has_var(a, ty) by { assert(!tm_has_tyvar(a, t)); } } type_subst_id(th, ty); env_lookup_triv(env, t); }
        Tm::Const(n, ty) => { assert(ty_no_tyvars(ty)) by { assert forall|a: Name| !#[trigger] ty_has_var(a, ty) by { assert(!tm_has_tyvar(a, t)); } } type_subst_id(th, ty); }
        Tm::Comb(a, b) => {
            assert(no_tyvars(*a)) by { assert forall|n: Name| !#[trigger] tm_has_tyvar(n, *a) by { assert(!tm_has_tyvar(n, t)); } }
            assert(no_tyvars(*b)) by { assert forall|n: Name| !#[trigger] tm_has_tyvar(n, *b) by { assert(!tm_has_tyvar(n, t)); } }
            inst_id(fu, env, th, *a); inst_id(fu, env, th, *b);
        }
        Tm::Abs(n, ty, b) => {
            assert(ty_no_tyvars(ty)) by { assert forall|a: Name| !#[trigger] ty_has_var(a, ty) by { assert(!tm_has_tyvar(a, t)); } }
            assert(no_tyvars(*b)) by { assert forall|n: Name| !#[trigger] tm_has_tyvar(n, *b) by { assert(!tm_has_tyvar(n, t)); } }
            type_subst_id(th, ty);
            inst_id(fu, env.push((Tm::Var(n, ty), Tm::Var(n, ty))), th, *b);
        }
    }
}
pub proof fn primes_len(n: Name, k: nat)
    ensures primes(n, k).len() == n.len() + k
    decreases k
{ if k > 0 { primes_len(n.push(39u8), (k - 1) as nat); } }
pub proof fn primes_step(n: Name, k: nat)
    ensures primes(n, k).push(39u8) == primes(n, k + 1)
    decreases k
{ if k > 0 { primes_step(n.push(39u8), (k - 1) as nat); } else { reveal_with_fuel(primes, 2); } }
pub proof fn variant_is(avoid: spec_fn(Tm) -> bool, n: Name, ty: Ty, k: nat)
    requires is_variant_count(avoid, n, ty, k)
    ensures variant(avoid, n, ty) == primes(n, k)
{
    let j = choose|j: nat| is_variant_count(avoid, n, ty, j);
    if j < k { assert(avoid(Tm::Var(primes(n, j), ty))); }
    if k < j { assert(avoid(Tm::Var(primes(n, k), ty))); }
}
}
