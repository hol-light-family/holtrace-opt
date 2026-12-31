//! The invariant for soundness. `good` says that every table entry is legal in the
//! theory of some declarations. The lemmas show that axioms and definitions keep it.
//! `soundness.rs` applies them to whole traces.
use crate::trace::syntax_facts::*;
use crate::hol::*;
use crate::hol::Theory;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::trace::syntax::*;
use crate::trace::state::*;
use crate::trace::claims::*;
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------- the axioms of a type definition
pub open spec fn abs_rep(abs: Name, rep: Name, b: Ty, a: Ty) -> Term { let x = Term::Free(name("a"), b); eq(b, app(Term::Const(abs, fun_ty(a, b)), app(Term::Const(rep, fun_ty(b, a)), x)), x) }
pub open spec fn rep_abs(abs: Name, rep: Name, b: Ty, a: Ty, p: Term) -> Term {
    let y = Term::Free(name("r"), a);
    eq(bool_ty(), app(p, y), eq(a, app(Term::Const(rep, fun_ty(b, a)), app(Term::Const(abs, fun_ty(a, b)), y)), y))
}

// ---------------------------------------------------------------- legal theories
proof fn ty_subst_id(t: Ty)
    ensures subst_ty(|a: Name| Ty::Var(a), t) == t
    decreases t
{
    let s = |a: Name| Ty::Var(a);
    if let Ty::App(n, l) = t { assert forall|i: int| 0 <= i < l.len() implies subst_ty(s, #[trigger] l[i]) == l[i] by { ty_subst_id(l[i]); } assert(subst_ty(s, t)->App_1 =~= l); }
}
/// A constant at its most general type.
proof fn const_typing(T: Theory, n: Name, ty: Ty)
    requires T.consts.dom().contains(n), T.consts[n] == ty, is_type(T, ty)
    ensures has_type(T, Term::Const(n, ty), ty)
{ ty_subst_id(ty); assert(instance(T.consts[n], ty)); }
pub proof fn extend_ok(T: Theory, d: Decl)
    requires sane(T), allowed(T, d)
    ensures grows(T, extend(T, d)), sane(extend(T, d))
{
    let U = extend(T, d); let e = Seq::<Ty>::empty();
    assert(grows(T, U));
    assert forall|c: Term| #[trigger] T.axioms.contains(c) implies has_type(U, c, bool_ty()) by { typing_grows(T, U, e, c); }
    assert(is_type(U, bool_ty()));
    match d {
        Decl::Axiom(p) => { typing_grows(T, U, e, p); }
        Decl::Const(n, ty, r) => {
            typing_ok(T, e, r); ty_ok_grows(T, U, ty); typing_grows(T, U, e, r); const_typing(U, n, ty);
            let V = Theory { axioms: ISet::empty(), ..U }; same_sig(U, V); eq_typing(V, e, ty, Term::Const(n, ty), r);
        }
        Decl::Type { n: ty, vars, abs, rep, a: rty, p: pred } => {
            let new = new_type(ty, vars);
            assert forall|i: int| 0 <= i < vars.len() implies is_type(U, #[trigger] new->App_1[i]) by {}
            assert(is_type(U, new));
            typing_ok(T, e, pred); fun_ok(T, rty, bool_ty()); ty_ok_grows(T, U, rty); typing_grows(T, U, e, pred);
            fun_ok(U, rty, new); fun_ok(U, new, rty);
            let (to, from) = (Term::Const(abs, fun_ty(rty, new)), Term::Const(rep, fun_ty(new, rty)));
            const_typing(U, abs, fun_ty(rty, new)); const_typing(U, rep, fun_ty(new, rty));
            let (a, r) = (Term::Free(name("a"), new), Term::Free(name("r"), rty));
            assert(has_type(U, a, new)); assert(has_type(U, r, rty));
            let V = Theory { axioms: ISet::empty(), ..U }; same_sig(U, V);
            app_typing(U, from, a, new, rty); app_typing(U, to, app(from, a), rty, new); eq_typing(V, e, new, app(to, app(from, a)), a);
            app_typing(U, to, r, rty, new); app_typing(U, from, app(to, r), new, rty); eq_typing(V, e, rty, app(from, app(to, r)), r);
            app_typing(U, pred, r, rty, bool_ty()); eq_typing(V, e, bool_ty(), app(pred, r), eq(rty, app(from, app(to, r)), r));
        }
    }
}
/// Axioms have no part in typing.
proof fn same_sig(T: Theory, U: Theory)
    requires T.tys == U.tys, T.consts == U.consts
    ensures forall|t: Term| #[trigger] typing(U, seq![], t) == typing(T, seq![], t)
{
    assert forall|t: Term| #[trigger] typing(U, seq![], t) == typing(T, seq![], t) by {
        let (T0, U0) = (Theory { axioms: ISet::empty(), ..T }, Theory { axioms: ISet::empty(), ..U });
        if typing(T, seq![], t) is Some { typing_sig(T, U, seq![], t); } if typing(U, seq![], t) is Some { typing_sig(U, T, seq![], t); }
    }
}
proof fn typing_sig(T: Theory, U: Theory, env: Seq<Ty>, t: Term)
    requires T.tys == U.tys, T.consts == U.consts, typing(T, env, t) is Some
    ensures typing(U, env, t) == typing(T, env, t)
    decreases t
{
    // growth, with the axioms of T taken away first
    match t {
        Term::Free(_, ty) => ty_sig(T, U, ty),
        Term::Const(_, ty) => ty_sig(T, U, ty),
        Term::App(f, x) => { typing_sig(T, U, env, *f); typing_sig(T, U, env, *x); }
        Term::Lam(y, b) => { ty_sig(T, U, y); typing_sig(T, U, env.push(y), *b); }
        _ => {}
    }
}
proof fn ty_sig(T: Theory, U: Theory, t: Ty)
    requires T.tys == U.tys, is_type(T, t)
    ensures is_type(U, t)
    decreases t
{ if let Ty::App(n, s) = t { assert forall|i: int| 0 <= i < s.len() implies is_type(U, #[trigger] s[i]) by { ty_sig(T, U, s[i]); } } }
pub proof fn legal_sane(ds: Seq<Decl>)
    requires legal(ds)
    ensures sane(theory_of(ds))
    decreases ds.len()
{ if ds.len() == 0 { names(); assert(n_bool().len() != n_fun().len()); assert(n_ind().len() == n_fun().len()); assert(n_ind()[0] != n_fun()[0]); assert(n_eq()[0] != n_select()[0]); }
  else { legal_sane(ds.drop_last()); extend_ok(theory_of(ds.drop_last()), ds.last()); } }

// ---------------------------------------------------------------- the invariant of a replay
/// The HOL declaration represented by an axiom or definition in the tables.
pub open spec fn ax_decl(t: Tm) -> Decl { Decl::Axiom(nameless(t)) }
pub open spec fn def_decl(d: (Name, Tm)) -> Decl { Decl::Const(d.0, type_of(eq_r(d.1)), nameless(eq_r(d.1))) }
pub open spec fn def_shape(d: (Name, Tm)) -> bool { d.1 == mk_eq(Tm::Const(d.0, type_of(eq_r(d.1))), eq_r(d.1)) }
pub open spec fn td_new(d: TyDefn) -> Ty { type_of(eq_r(d.ath.c)) }
pub open spec fn td_vars(d: TyDefn) -> Seq<Name> { td_new(d)->App_1.map_values(|t: Ty| t->Var_0) }
pub open spec fn td_pred(d: TyDefn) -> Tm { *eq_l(d.rth.c)->Comb_0 }
pub open spec fn td_rty(d: TyDefn) -> Ty { type_of(*eq_l(d.rth.c)->Comb_1) }
pub open spec fn td_decl(d: TyDefn) -> Decl { Decl::Type { n: d.ty, vars: td_vars(d), abs: d.abs, rep: d.rep, a: td_rty(d), p: nameless(td_pred(d)) } }
pub open spec fn td_shape(d: TyDefn) -> bool { d == tydef_thms(d.ty, d.abs, d.rep, td_pred(d), td_rty(d), td_vars(d)) && type_of(td_pred(d)) == fun_ty(td_rty(d), bool_ty()) }
pub open spec fn shown(s: St, d: Decl) -> bool {
    match d {
        Decl::Axiom(_) => exists|i: int| 0 <= i < s.axioms.len() && d == ax_decl(#[trigger] s.axioms[i]),
        Decl::Const(..) => exists|i: int| 0 <= i < s.defs.len() && d == def_decl(#[trigger] s.defs[i]),
        Decl::Type { .. } => exists|i: int| 0 <= i < s.tydefs.len() && d == td_decl(#[trigger] s.tydefs[i]),
    }
}
pub open spec fn good(s: St, ds: Seq<Decl>) -> bool {
    let T = theory_of(ds);
    &&& legal(ds) && T.tys == s.tycons && T.consts == s.consts
    &&& forall|i: int| 0 <= i < s.tys.len() ==> is_type(T, #[trigger] s.tys[i])
    &&& forall|i: int| 0 <= i < s.tms.len() ==> fine(T, #[trigger] s.tms[i])
    &&& forall|i: int| 0 <= i < s.ths.len() ==> proved(T, #[trigger] s.ths[i])
    &&& forall|i: int| 0 <= i < s.names.len() ==> proved(T, (#[trigger] s.names[i]).1)
    &&& listed(s, ds)
    &&& forall|i: int| 0 <= i < s.tydefs.len() ==> proved(T, (#[trigger] s.tydefs[i]).rth)
}
pub proof fn initial_sound()
    ensures good(init(), Seq::empty()), uniq(init())
{
    assert(theory_of(Seq::empty()) == base());
}

/// The lists of s and the declarations are the same.
pub open spec fn listed(s: St, ds: Seq<Decl>) -> bool {
    &&& forall|d: Decl| #[trigger] ds.contains(d) ==> shown(s, d)
    &&& forall|i: int| 0 <= i < s.axioms.len() ==> ds.contains(ax_decl(#[trigger] s.axioms[i]))
    &&& forall|i: int| 0 <= i < s.defs.len() ==> def_shape(#[trigger] s.defs[i]) && ds.contains(def_decl(s.defs[i]))
    &&& forall|i: int| 0 <= i < s.tydefs.len() ==> td_shape(#[trigger] s.tydefs[i]) && ds.contains(td_decl(s.tydefs[i]))
}
pub open spec fn starts<A>(a: Seq<A>, b: Seq<A>) -> bool { a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i] }
proof fn shown_more(s: St, s2: St, d: Decl)
    requires shown(s, d), starts(s.axioms, s2.axioms), starts(s.defs, s2.defs), starts(s.tydefs, s2.tydefs)
    ensures shown(s2, d)
{
    match d {
        Decl::Axiom(_) => { let i = choose|i: int| 0 <= i < s.axioms.len() && d == ax_decl(#[trigger] s.axioms[i]); assert(s2.axioms[i] == s.axioms[i]); }
        Decl::Const(..) => { let i = choose|i: int| 0 <= i < s.defs.len() && d == def_decl(#[trigger] s.defs[i]); assert(s2.defs[i] == s.defs[i]); }
        Decl::Type { .. } => { let i = choose|i: int| 0 <= i < s.tydefs.len() && d == td_decl(#[trigger] s.tydefs[i]); assert(s2.tydefs[i] == s.tydefs[i]); }
    }
}
/// A new declaration keeps what was true. s2 is s with changes to the
/// signature and to the lists of axioms and definitions.
proof fn declare(s: St, ds: Seq<Decl>, d: Decl, s2: St)
    requires good(s, ds), allowed(theory_of(ds), d), shown(s2, d),
        s2.tys == s.tys, s2.tms == s.tms, s2.ths == s.ths, s2.names == s.names,
        s2.tycons == extend(theory_of(ds), d).tys, s2.consts == extend(theory_of(ds), d).consts,
        starts(s.axioms, s2.axioms), starts(s.defs, s2.defs), starts(s.tydefs, s2.tydefs),
        forall|i: int| s.axioms.len() <= i < s2.axioms.len() ==> ax_decl(#[trigger] s2.axioms[i]) == d,
        forall|i: int| s.defs.len() <= i < s2.defs.len() ==> def_shape(#[trigger] s2.defs[i]) && def_decl(s2.defs[i]) == d,
        forall|i: int| s.tydefs.len() <= i < s2.tydefs.len() ==> td_shape(#[trigger] s2.tydefs[i]) && td_decl(s2.tydefs[i]) == d && proved(extend(theory_of(ds), d), s2.tydefs[i].rth)
    ensures good(s2, ds.push(d)), theory_of(ds.push(d)) == extend(theory_of(ds), d)
{
    let es = ds.push(d); assert(es.drop_last() =~= ds); let (T, U) = (theory_of(ds), theory_of(es));
    legal_sane(ds); extend_ok(T, d);
    assert(es[ds.len() as int] == d); assert(es.contains(d));
    assert forall|x: Decl| #[trigger] ds.contains(x) implies es.contains(x) by { let i = choose|i: int| 0 <= i < ds.len() && ds[i] == x; assert(es[i] == x); }
    assert forall|i: int| 0 <= i < s2.tys.len() implies is_type(U, #[trigger] s2.tys[i]) by { ty_ok_grows(T, U, s.tys[i]); }
    assert forall|i: int| 0 <= i < s2.tms.len() implies fine(U, #[trigger] s2.tms[i]) by { assert(fine(T, s.tms[i])); typing_grows(T, U, seq![], nameless(s.tms[i])); }
    assert forall|i: int| 0 <= i < s2.ths.len() implies proved(U, #[trigger] s2.ths[i]) by { assert(proved(T, s.ths[i])); proves_grows(T, U, hyps(s.ths[i]), nameless(s.ths[i].c)); }
    assert forall|i: int| 0 <= i < s2.names.len() implies proved(U, (#[trigger] s2.names[i]).1) by { assert(proved(T, s.names[i].1)); proves_grows(T, U, hyps(s.names[i].1), nameless(s.names[i].1.c)); }
    assert forall|i: int| 0 <= i < s2.tydefs.len() implies proved(U, (#[trigger] s2.tydefs[i]).rth) by {
        if i < s.tydefs.len() { assert(s2.tydefs[i] == s.tydefs[i]); assert(proved(T, s.tydefs[i].rth)); proves_grows(T, U, hyps(s.tydefs[i].rth), nameless(s.tydefs[i].rth.c)); } }
    assert forall|x: Decl| #[trigger] es.contains(x) implies shown(s2, x) by {
        let i = choose|i: int| 0 <= i < es.len() && es[i] == x;
        if i < ds.len() { assert(ds[i] == x); assert(ds.contains(x)); shown_more(s, s2, x); } }
    assert forall|i: int| 0 <= i < s2.axioms.len() implies es.contains(ax_decl(#[trigger] s2.axioms[i])) by { if i < s.axioms.len() { assert(s2.axioms[i] == s.axioms[i]); assert(ds.contains(ax_decl(s.axioms[i]))); } }
    assert forall|i: int| 0 <= i < s2.defs.len() implies def_shape(#[trigger] s2.defs[i]) && es.contains(def_decl(s2.defs[i])) by { if i < s.defs.len() { assert(s2.defs[i] == s.defs[i]); assert(ds.contains(def_decl(s.defs[i]))); } }
    assert forall|i: int| 0 <= i < s2.tydefs.len() implies td_shape(#[trigger] s2.tydefs[i]) && es.contains(td_decl(s2.tydefs[i])) by { if i < s.tydefs.len() { assert(s2.tydefs[i] == s.tydefs[i]); assert(ds.contains(td_decl(s.tydefs[i]))); } }
}
pub proof fn keep(s: St, ds: Seq<Decl>, s2: St)
    requires good(s, ds), s2.axioms == s.axioms, s2.defs == s.defs, s2.tydefs == s.tydefs
    ensures listed(s2, ds)
{ assert forall|d: Decl| #[trigger] ds.contains(d) implies shown(s2, d) by { shown_more(s, s2, d); } }
pub proof fn good_ty(s: St, ds: Seq<Decl>, t: Ty) requires good(s, ds), is_type(theory_of(ds), t) ensures good(add_ty(s, t), ds) { keep(s, ds, add_ty(s, t)); }
pub proof fn good_tm(s: St, ds: Seq<Decl>, t: Tm) requires good(s, ds), fine(theory_of(ds), t) ensures good(add_tm(s, t), ds) { keep(s, ds, add_tm(s, t)); }
pub proof fn good_th(s: St, ds: Seq<Decl>, t: Thm) requires good(s, ds), proved(theory_of(ds), t) ensures good(add_th(s, t), ds) { keep(s, ds, add_th(s, t)); }

pub proof fn record_definition(s: St, ds: Seq<Decl>, n: Name, tm: Tm)
    requires good(s, ds), fine(theory_of(ds), tm), is_eq(tm),
        eq_l(tm) is Var, eq_l(tm)->Var_0 == n, crate::trace::syntax::closed(eq_r(tm)),
        forall|v: Name| #[trigger] tm_has_tyvar(v, eq_r(tm)) ==> ty_has_var(v, eq_l(tm)->Var_1),
        !s.consts.dom().contains(n)
    ensures ({
        let ty = eq_l(tm)->Var_1;
        let c = mk_eq(Tm::Const(n, ty), eq_r(tm));
        good(St { consts: s.consts.insert(n, ty), defs: s.defs.push((n, c)),
                  ths: s.ths.push(Thm { hyps: seq![], c }), ..s }, ds.push(def_decl((n, c))))
    })
{
    let T = theory_of(ds); let r = eq_r(tm); let ty = eq_l(tm)->Var_1; let c = mk_eq(Tm::Const(n, ty), r);
    legal_sane(ds); assert(fine(T, tm)); eq_shape(T, tm); mk_eq_is(Tm::Const(n, ty), r);
    let d = Decl::Const(n, ty, nameless(r));
    assert forall|m: Name, y: Ty| #[trigger] not_free(m, y, nameless(r)) by { not_free_is(nameless(r), 0, m, y); free_same(r, m, y); assert(!vfree_in(Tm::Var(m, y), r)); }
    assert forall|a: Name| #[trigger] has_tyvar(a, nameless(r)) implies ty_has_var(a, ty) by { tyvar_same(a, r); }
    let s1 = St { consts: s.consts.insert(n, ty), defs: s.defs.push((n, c)), ..s };
    assert(s1.defs[s.defs.len() as int] == (n, c)); assert(eq_r(c) == r); assert(def_shape((n, c)) && def_decl((n, c)) == d); assert(shown(s1, d));
    declare(s, ds, d, s1); let es = ds.push(d);
    no_hyps(c); by_axiom(theory_of(es), nameless(c)); good_th(s1, es, Thm { hyps: seq![], c });
}
pub proof fn record_axiom(s: St, ds: Seq<Decl>, tm: Tm)
    requires good(s, ds), fine(theory_of(ds), tm), type_of(tm) == bool_ty()
    ensures good(St { axioms: if s.axioms.contains(tm) { s.axioms } else { s.axioms.push(tm) },
                      ths: s.ths.push(Thm { hyps: seq![], c: tm }), ..s }, ds.push(ax_decl(tm)))
{
    let T = theory_of(ds); type_same(T, tm);
    let d = Decl::Axiom(nameless(tm));
    let s1 = St { axioms: if s.axioms.contains(tm) { s.axioms } else { s.axioms.push(tm) }, ..s };
    if s.axioms.contains(tm) { let i = choose|i: int| 0 <= i < s.axioms.len() && s.axioms[i] == tm; assert(s1.axioms[i] == tm); } else { assert(s1.axioms[s.axioms.len() as int] == tm); }
    assert(ax_decl(tm) == d); assert(shown(s1, d));
    declare(s, ds, d, s1); let es = ds.push(d);
    no_hyps(tm); by_axiom(theory_of(es), nameless(tm)); good_th(s1, es, Thm { hyps: seq![], c: tm });
}
pub proof fn record_type_definition(s: St, ds: Seq<Decl>, P: Tm, th: Thm, ty: Name, an: Name, rn: Name, vs: Seq<Name>)
    requires good(s, ds), fine(theory_of(ds), P), proved(theory_of(ds), th),
        th.hyps.len() == 0, th.c is Comb, *th.c->Comb_0 == P, crate::trace::syntax::closed(P),
        !s.consts.dom().contains(an), !s.consts.dom().contains(rn), an != rn,
        !s.tycons.dom().contains(ty), sorted_tyvars(P, vs)
    ensures ({
        let rty = type_of(*th.c->Comb_1);
        let d = tydef_thms(ty, an, rn, P, rty, vs);
        let aty = new_type(ty, vs);
        td_decl(d) == (Decl::Type { n: ty, vars: vs, abs: an, rep: rn, a: rty, p: nameless(P) }) &&
        good(St { tycons: s.tycons.insert(ty, vs.len()),
                  consts: s.consts.insert(an, fun_ty(rty, aty)).insert(rn, fun_ty(aty, rty)),
                  tydefs: s.tydefs.push(d), ths: s.ths.push(d.ath), ..s }, ds.push(td_decl(d)))
    })
{
    let T = theory_of(ds); let w = *th.c->Comb_1;
    let rty = type_of(w); let D = tydef_thms(ty, an, rn, P, rty, vs);
    let new = new_type(ty, vs); let aty = Ty::App(ty, vs.map_values(|a: Name| Ty::Var(a)));
    legal_sane(ds); assert(proved(T, th)); hs_empty_pub(th.hyps);
    provable_is_typed(T, hyps(th), nameless(th.c));
    assert(nameless(th.c) == app(nameless(P), nameless(w)));
    assert(fine(T, P)); type_same(T, P); type_same(T, w);
    let pt = type_of(P); assert(pt->App_1 =~= seq![rty, bool_ty()]); assert(pt == fun_ty(rty, bool_ty()));
    assert forall|m: Name, y: Ty| #[trigger] not_free(m, y, nameless(P)) by { not_free_is(nameless(P), 0, m, y); free_same(P, m, y); assert(!vfree_in(Tm::Var(m, y), P)); }
    type_parameters_same(P, vs);
    let d = Decl::Type { n: ty, vars: vs, abs: an, rep: rn, a: rty, p: nameless(P) };
    assert(proves(T, Set::empty(), app(nameless(P), nameless(w))));
    assert(allowed(T, d));
    tydef_same(ty, an, rn, P, rty, vs, T);
    let s1 = St { tycons: s.tycons.insert(ty, vs.len()), consts: s.consts.insert(an, fun_ty(rty, aty)).insert(rn, fun_ty(aty, rty)), tydefs: s.tydefs.push(D), ..s };
    assert(s1.tydefs[s.tydefs.len() as int] == D);
    assert(td_new(D) == new); assert(td_vars(D) =~= vs); assert(td_pred(D) == P); assert(td_rty(D) == rty); assert(td_shape(D) && td_decl(D) == d);
    assert(shown(s1, d));
    no_hyps(D.ath.c); no_hyps(D.rth.c); let U = extend(T, d);
    by_axiom(U, nameless(D.ath.c)); by_axiom(U, nameless(D.rth.c));
    declare(s, ds, d, s1); let es = ds.push(d);
    good_th(s1, es, D.ath);
}
proof fn hs_empty_pub(l: Seq<Tm>) requires l.len() == 0 ensures hs(l) == Set::<Term>::empty() { assert(l =~= seq![]); no_hyps(Tm::Var(seq![], bool_ty())); }
/// The two theorems of a type definition are those of the logic.
pub proof fn tydef_same(ty: Name, an: Name, rn: Name, p: Tm, rty: Ty, vs: Seq<Name>, T: Theory)
    requires type_of(p) == fun_ty(rty, bool_ty())
    ensures ({ let D = tydef_thms(ty, an, rn, p, rty, vs); let new = new_type(ty, vs);
        nameless(D.ath.c) == abs_rep(an, rn, new, rty) && nameless(D.rth.c) == rep_abs(an, rn, new, rty, nameless(p)) })
{
    reveal_with_fuel(nameless, 5); reveal_with_fuel(type_of, 5);
    let new = new_type(ty, vs); let (ab, rep) = (Tm::Const(an, fun_ty(rty, new)), Tm::Const(rn, fun_ty(new, rty))); let (a, r) = (Tm::Var(n_a(), new), Tm::Var(n_r(), rty));
    assert(fun_ty(rty, new)->App_1[1] == new); assert(fun_ty(new, rty)->App_1[1] == rty); assert(fun_ty(rty, bool_ty())->App_1[1] == bool_ty());
    assert(type_of(comb(ab, comb(rep, a))) == new); assert(type_of(comb(rep, comb(ab, r))) == rty); assert(type_of(comb(p, r)) == bool_ty());
    mk_eq_is(comb(ab, comb(rep, a)), a); mk_eq_is(comb(rep, comb(ab, r)), r); mk_eq_is(comb(p, r), mk_eq(comb(rep, comb(ab, r)), r));
}
// ---------------------------------------------------------------- where the axioms of a theory come from
pub open spec fn new_axiom(d: Decl, p: Term) -> bool {
    match d {
        Decl::Axiom(q) => p == q,
        Decl::Const(n, a, t) => p == eq(a, Term::Const(n, a), t),
        Decl::Type { n, vars, abs, rep, a, p: q } => p == abs_rep(abs, rep, new_type(n, vars), a) || p == rep_abs(abs, rep, new_type(n, vars), a, q),
    }
}
pub proof fn axiom_from(ds: Seq<Decl>, p: Term)
    requires theory_of(ds).axioms.contains(p)
    ensures exists|d: Decl| #[trigger] ds.contains(d) && new_axiom(d, p)
    decreases ds.len()
{
    if ds.len() > 0 {
        let (es, d) = (ds.drop_last(), ds.last()); assert(ds[ds.len() - 1] == d);
        if theory_of(es).axioms.contains(p) { axiom_from(es, p); let x = choose|x: Decl| #[trigger] es.contains(x) && new_axiom(x, p); let i = choose|i: int| 0 <= i < es.len() && es[i] == x; assert(ds[i] == x); assert(ds.contains(x)); }
        else { assert(ds.contains(d)); assert(new_axiom(d, p)); }
    }
}
/// The declarations of a replay justify what it lists.
pub proof fn good_justifies(s: St, ds: Seq<Decl>)
    requires good(s, ds), uniq(s)
    ensures justifies(ds, st_claims(s))
{
    let c = st_claims(s);
    assert forall|p: Term| #[trigger] ds.contains(Decl::Axiom(p)) implies c.axioms.contains(p) by { assert(shown(s, Decl::Axiom(p))); }
    assert forall|p: Term| #[trigger] theory_of(ds).axioms.contains(p) implies c.axioms.contains(p) || c.definitions.contains(p) by {
        axiom_from(ds, p); let d = choose|d: Decl| #[trigger] ds.contains(d) && new_axiom(d, p); assert(shown(s, d)); new_axiom_shown(s, d, p); }
    assert forall|n: Name, h: Set<Term>, p: Term| #[trigger] c.theorems.contains((n, h, p)) implies proves(theory_of(ds), h, p) by {
        let i = choose|i: int| 0 <= i < s.names.len() && (n, h, p) == ((#[trigger] s.names[i]).0, hyps(s.names[i].1), nameless(s.names[i].1.c)); assert(proved(theory_of(ds), s.names[i].1)); }
}
/// The entry of the lists that has the axiom p of the declaration d.
pub proof fn new_axiom_shown(s: St, d: Decl, p: Term)
    requires shown(s, d), new_axiom(d, p), forall|i: int| 0 <= i < s.defs.len() ==> def_shape(#[trigger] s.defs[i]), forall|i: int| 0 <= i < s.tydefs.len() ==> td_shape(#[trigger] s.tydefs[i])
    ensures st_claims(s).axioms.contains(p) || st_claims(s).definitions.contains(p),
        d is Axiom ==> exists|i: int| 0 <= i < s.axioms.len() && p == nameless(#[trigger] s.axioms[i]),
        d is Const ==> exists|i: int| 0 <= i < s.defs.len() && d == def_decl(#[trigger] s.defs[i]) && p == nameless(s.defs[i].1),
        d is Type ==> exists|i: int| 0 <= i < s.tydefs.len() && d == td_decl(#[trigger] s.tydefs[i]) && (p == nameless(s.tydefs[i].ath.c) || p == nameless(s.tydefs[i].rth.c)),
{
    let c = st_claims(s);
    match d {
        Decl::Axiom(_) => { let i = choose|i: int| 0 <= i < s.axioms.len() && d == ax_decl(#[trigger] s.axioms[i]); assert(p == nameless(s.axioms[i])); assert(c.axioms.contains(p)); }
        Decl::Const(..) => {
            let i = choose|i: int| 0 <= i < s.defs.len() && d == def_decl(#[trigger] s.defs[i]); let e = s.defs[i]; assert(def_shape(e));
            mk_eq_is(Tm::Const(e.0, type_of(eq_r(e.1))), eq_r(e.1)); assert(p == nameless(e.1)); assert(c.definitions.contains(p)); }
        Decl::Type { .. } => {
            let i = choose|i: int| 0 <= i < s.tydefs.len() && d == td_decl(#[trigger] s.tydefs[i]); let e = s.tydefs[i]; assert(td_shape(e));
            tydef_same(e.ty, e.abs, e.rep, td_pred(e), td_rty(e), td_vars(e), base()); assert(p == nameless(e.ath.c) || p == nameless(e.rth.c)); assert(c.definitions.contains(p)); }
    }
}
}
