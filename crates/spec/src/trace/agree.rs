//! Proof that comparison is meaningful in HOL: if two traces agree on the needed
//! definitions, their named theorems have the same meaning.
use crate::trace::claims::*;
use crate::hol::*;
use crate::hol::Theory;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::trace::sound::*;
use crate::trace::syntax::*;
use crate::trace::state::*;
use crate::trace::*;
use crate::trace::reach::*;
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------- symbols of a term
spec fn refers(x: Sym, t: Term) -> bool
    decreases t
{
    match t {
        Term::Free(_, a) => ty_mentions(x, a),
        Term::Bound(_) => false,
        Term::Const(n, a) => x == Sym::Const(n) || ty_mentions(x, a),
        Term::App(f, u) => refers(x, *f) || refers(x, *u),
        Term::Lam(a, u) => ty_mentions(x, a) || refers(x, *u),
    }
}
proof fn refers_bind(x: Sym, t: Term, k: nat, n: Name, a: Ty)
    ensures refers(x, bind(t, k, n, a)) || ty_mentions(x, a) <==> refers(x, t) || ty_mentions(x, a)
    decreases t
{
    match t {
        Term::App(f, u) => { refers_bind(x, *f, k, n, a); refers_bind(x, *u, k, n, a); }
        Term::Lam(_, u) => refers_bind(x, *u, k + 1, n, a),
        _ => {}
    }
}
proof fn refers_is(x: Sym, t: Tm)
    ensures refers(x, nameless(t)) <==> mentions(x, t)
    decreases t
{
    match t {
        Tm::Comb(f, u) => { refers_is(x, *f); refers_is(x, *u); }
        Tm::Abs(n, a, u) => { refers_is(x, *u); refers_bind(x, nameless(*u), 0, n, a); }
        _ => {}
    }
}

// ---------------------------------------------------------------- a part of a theory
spec fn has(T: Theory, x: Sym) -> bool { match x { Sym::Const(n) => T.consts.dom().contains(n), Sym::Ty(n) => T.tys.dom().contains(n) } }
/// C is a part of N with all its symbols in K.
spec fn portion(C: Theory, N: Theory, K: spec_fn(Sym) -> bool) -> bool {
    &&& forall|n: Name| #[trigger] C.tys.dom().contains(n) ==> N.tys.dom().contains(n) && N.tys[n] == C.tys[n]
    &&& forall|n: Name| #[trigger] C.consts.dom().contains(n) ==> N.consts.dom().contains(n) && N.consts[n] == C.consts[n]
    &&& forall|x: Sym| #[trigger] K(x) && has(N, x) ==> has(C, x)
}
proof fn portion_type(C: Theory, N: Theory, K: spec_fn(Sym) -> bool, a: Ty)
    requires portion(C, N, K), is_type(N, a), forall|x: Sym| #[trigger] ty_mentions(x, a) ==> K(x)
    ensures is_type(C, a)
    decreases a
{
    if let Ty::App(n, l) = a {
        let x = Sym::Ty(n); assert(ty_mentions(x, a)); assert(K(x) && has(N, x)); assert(has(C, x));
        assert forall|i: int| 0 <= i < l.len() implies is_type(C, #[trigger] l[i]) by { assert forall|x: Sym| #[trigger] ty_mentions(x, l[i]) implies K(x) by { assert(ty_mentions(x, a)); } portion_type(C, N, K, l[i]); }
    }
}
/// A term with symbols in K has the same type in both.
proof fn portion_typing(C: Theory, N: Theory, K: spec_fn(Sym) -> bool, env: Seq<Ty>, t: Term)
    requires portion(C, N, K), typing(N, env, t) is Some, forall|x: Sym| #[trigger] refers(x, t) ==> K(x)
    ensures typing(C, env, t) == typing(N, env, t)
    decreases t
{
    match t {
        Term::Free(_, a) => { assert forall|x: Sym| #[trigger] ty_mentions(x, a) implies K(x) by { assert(refers(x, t)); } portion_type(C, N, K, a); }
        Term::Bound(_) => {}
        Term::Const(n, a) => {
            assert forall|x: Sym| #[trigger] ty_mentions(x, a) implies K(x) by { assert(refers(x, t)); } portion_type(C, N, K, a);
            let x = Sym::Const(n); assert(refers(x, t)); assert(K(x) && has(N, x)); assert(has(C, x));
        }
        Term::App(f, u) => {
            assert forall|x: Sym| #[trigger] refers(x, *f) implies K(x) by { assert(refers(x, t)); }
            assert forall|x: Sym| #[trigger] refers(x, *u) implies K(x) by { assert(refers(x, t)); }
            portion_typing(C, N, K, env, *f); portion_typing(C, N, K, env, *u);
        }
        Term::Lam(a, u) => {
            assert forall|x: Sym| #[trigger] ty_mentions(x, a) implies K(x) by { assert(refers(x, t)); }
            assert forall|x: Sym| #[trigger] refers(x, *u) implies K(x) by { assert(refers(x, t)); }
            portion_type(C, N, K, a); portion_typing(C, N, K, env.push(a), *u);
        }
    }
}
/// The declarations that introduce a symbol in K, and all axioms.
spec fn needed(K: spec_fn(Sym) -> bool) -> spec_fn(Decl) -> bool {
    |d: Decl| match d { Decl::Axiom(_) => true, Decl::Const(n, _, _) => K(Sym::Const(n)), Decl::Type { n, abs, rep, .. } => K(Sym::Ty(n)) || K(Sym::Const(abs)) || K(Sym::Const(rep)) }
}
proof fn needed_portion(ds: Seq<Decl>, K: spec_fn(Sym) -> bool)
    requires legal(ds)
    ensures portion(theory_of(ds.filter(needed(K))), theory_of(ds), K)
    decreases ds.len()
{
    reveal(Seq::filter);
    if ds.len() > 0 {
        let (es, d) = (ds.drop_last(), ds.last()); needed_portion(es, K);
        let (fs, gs) = (es.filter(needed(K)), ds.filter(needed(K)));
        let (C, N) = (theory_of(fs), theory_of(es)); let (C2, N2) = (theory_of(gs), theory_of(ds));
        if needed(K)(d) { assert(gs == fs.push(d)); assert(gs.drop_last() =~= fs); assert(C2 == extend(C, d)); } else { assert(C2 == C); }
        assert forall|x: Sym| #[trigger] K(x) && has(N2, x) implies has(C2, x) by { if has(N, x) { assert(has(C, x)); } }
    }
}

// ---------------------------------------------------------------- the comparison
/// p, an axiom that a needed declaration introduces, refers only to needed symbols.
proof fn axiom_needed(s: St, P: Seq<(Name, Thm)>, d: Decl, p: Term, x: Sym)
    requires shown(s, d), new_axiom(d, p), needed(|x: Sym| reached(s, P, x))(d), refers(x, p),
        forall|i: int| 0 <= i < s.defs.len() ==> def_shape(#[trigger] s.defs[i]), forall|i: int| 0 <= i < s.tydefs.len() ==> td_shape(#[trigger] s.tydefs[i])
    ensures reached(s, P, x)
{
    new_axiom_shown(s, d, p);
    match d {
        Decl::Axiom(_) => { let i = choose|i: int| 0 <= i < s.axioms.len() && p == nameless(#[trigger] s.axioms[i]); refers_is(x, s.axioms[i]); assert(root(s, P, x)); assert(reach(s, P, 0, x)); }
        Decl::Const(m, _, _) => {
            let i = choose|i: int| 0 <= i < s.defs.len() && d == def_decl(#[trigger] s.defs[i]) && p == nameless(s.defs[i].1); refers_is(x, s.defs[i].1);
            let y = Sym::Const(m); let n = choose|n: nat| reach(s, P, n, y); assert(def_of(s, i, y)); assert(reach(s, P, n + 1, x));
        }
        Decl::Type { n: tn, abs, rep, .. } => {
            let i = choose|i: int| 0 <= i < s.tydefs.len() && d == td_decl(#[trigger] s.tydefs[i]) && (p == nameless(s.tydefs[i].ath.c) || p == nameless(s.tydefs[i].rth.c)); let e = s.tydefs[i];
            refers_is(x, e.ath.c); refers_is(x, e.rth.c); assert(td_shape(e)); if mentions(x, e.ath.c) { ath_in_rth(e, x); }
            let y = if reached(s, P, Sym::Ty(tn)) { Sym::Ty(tn) } else if reached(s, P, Sym::Const(abs)) { Sym::Const(abs) } else { Sym::Const(rep) };
            let n = choose|n: nat| reach(s, P, n, y); assert(tydef_of(s, i, y)); assert(thm_mentions(x, e.rth)); assert(reach(s, P, n + 1, x));
        }
    }
}
/// The second theorem of a type definition has all symbols of the first.
proof fn ath_in_rth(e: TyDefn, x: Sym)
    requires td_shape(e), mentions(x, e.ath.c)
    ensures mentions(x, e.rth.c)
{
    let (p, rty, vs) = (td_pred(e), td_rty(e), td_vars(e)); let new = new_type(e.ty, vs);
    let (ab, rep) = (Tm::Const(e.abs, fun_ty(rty, new)), Tm::Const(e.rep, fun_ty(new, rty))); let (a, r) = (Tm::Var(n_a(), new), Tm::Var(n_r(), rty));
    let (l1, l2, l3) = (comb(ab, comb(rep, a)), comb(rep, comb(ab, r)), comb(p, r));
    assert(fun_ty(rty, new)->App_1[1] == new); assert(fun_ty(new, rty)->App_1[1] == rty); assert(fun_ty(rty, bool_ty())->App_1[1] == bool_ty());
    reveal_with_fuel(type_of, 5);
    assert(type_of(l1) == new && type_of(l2) == rty && type_of(l3) == bool_ty());
    assert(e.ath.c == mk_eq(l1, a)); assert(e.rth.c == mk_eq(l3, mk_eq(l2, r)));
    mentions_eq(x, l1, a); mentions_eq(x, l3, mk_eq(l2, r)); mentions_eq(x, l2, r);
    mentions_fun(x, rty, new); mentions_fun(x, new, rty);
    reveal_with_fuel(mentions, 4);
}
proof fn mentions_fun(x: Sym, a: Ty, b: Ty)
    ensures ty_mentions(x, fun_ty(a, b)) <==> x == Sym::Ty(name("fun")) || ty_mentions(x, a) || ty_mentions(x, b)
{
    let l = seq![a, b]; let t = fun_ty(a, b); assert(l[0] == a && l[1] == b); assert(t == Ty::App(name("fun"), l));
    if ty_mentions(x, t) && x != Sym::Ty(name("fun")) { let i = choose|i: int| 0 <= i < l.len() && ty_mentions(x, #[trigger] l[i]); assert(i == 0 || i == 1); }
    if ty_mentions(x, a) { assert(ty_mentions(x, l[0])); } if ty_mentions(x, b) { assert(ty_mentions(x, l[1])); }
}
proof fn mentions_eq(x: Sym, l: Tm, r: Tm)
    ensures mentions(x, mk_eq(l, r)) <==> x == Sym::Const(n_eq()) || x == Sym::Ty(name("fun")) || x == Sym::Ty(name("bool")) || ty_mentions(x, type_of(l)) || mentions(x, l) || mentions(x, r)
{
    let a = type_of(l); mentions_fun(x, a, fun_ty(a, bool_ty())); mentions_fun(x, a, bool_ty()); reveal_with_fuel(mentions, 4);
    assert(ty_mentions(x, bool_ty()) <==> x == Sym::Ty(name("bool")));
}

proof fn part_has<A>(s: Seq<A>, t: Seq<A>, x: A)
    requires part(s, t), s.contains(x)
    ensures t.contains(x)
{ let f = choose|f: Seq<int>| part_by(s, t, f); let i = choose|i: int| 0 <= i < s.len() && s[i] == x; let _ = f[i]; assert(t[f[i]] == x); }
proof fn axiom_of(ds: Seq<Decl>, d: Decl, p: Term)
    requires ds.contains(d), new_axiom(d, p)
    ensures theory_of(ds).axioms.contains(p)
    decreases ds.len()
{
    let i = choose|i: int| 0 <= i < ds.len() && ds[i] == d; let es = ds.drop_last();
    if i < ds.len() - 1 { assert(es[i] == d); assert(es.contains(d)); axiom_of(es, d, p); }
}
/// A needed declaration of the new trace is one of the old trace.
proof fn needed_old(a: St, b: St, dn: Seq<Decl>, dold: Seq<Decl>, P: Seq<(Name, Thm)>, d: Decl)
    requires good(a, dn), good(b, dold), within(crate::trace::theory(a, P), crate::trace::theory(b, P)), dn.contains(d), needed(|x: Sym| reached(a, P, x))(d)
    ensures dold.contains(d)
{
    let (ta, tb) = (crate::trace::theory(a, P), crate::trace::theory(b, P)); assert(shown(a, d));
    match d {
        Decl::Axiom(_) => {
            let i = choose|i: int| 0 <= i < a.axioms.len() && d == ax_decl(#[trigger] a.axioms[i]); let e = a.axioms[i]; assert(a.axioms.contains(e)); part_has(ta.axioms, tb.axioms, e);
            let j = choose|j: int| 0 <= j < b.axioms.len() && b.axioms[j] == e; assert(dold.contains(ax_decl(b.axioms[j]))); }
        Decl::Const(..) => {
            let i = choose|i: int| 0 <= i < a.defs.len() && d == def_decl(#[trigger] a.defs[i]); let e = a.defs[i]; assert(a.defs.contains(e));
            filter_in(a.defs, |d: (Name, Tm)| reached(a, P, Sym::Const(d.0)), e); part_has(ta.defs, tb.defs, e); filter_in(b.defs, |d: (Name, Tm)| reached(b, P, Sym::Const(d.0)), e);
            let j = choose|j: int| 0 <= j < b.defs.len() && b.defs[j] == e; assert(dold.contains(def_decl(b.defs[j]))); }
        Decl::Type { .. } => {
            let i = choose|i: int| 0 <= i < a.tydefs.len() && d == td_decl(#[trigger] a.tydefs[i]); let e = a.tydefs[i]; assert(a.tydefs.contains(e));
            filter_in(a.tydefs, |d: TyDefn| reached(a, P, Sym::Ty(d.ty)) || reached(a, P, Sym::Const(d.abs)) || reached(a, P, Sym::Const(d.rep)), e); part_has(ta.tydefs, tb.tydefs, e);
            filter_in(b.tydefs, |d: TyDefn| reached(b, P, Sym::Ty(d.ty)) || reached(b, P, Sym::Const(d.abs)) || reached(b, P, Sym::Const(d.rep)), e);
            let j = choose|j: int| 0 <= j < b.tydefs.len() && b.tydefs[j] == e; assert(dold.contains(td_decl(b.tydefs[j]))); }
    }
}
/// The claim of `compare`, for the new state a and the old state b.
pub proof fn within_same(a: St, b: St, dn: Seq<Decl>, dold: Seq<Decl>, ns: Seq<Name>, ta: crate::trace::Theory, tb: crate::trace::Theory)
    requires good(a, dn), good(b, dold), uniq(a), uniq(b), holds(a, ns, ta), holds(b, ns, tb), within(ta, tb)
    ensures same_theorems(st_claims(a), st_claims(b), ns)
{
    let P = ta.named; let K = |x: Sym| reached(a, P, x); let common = dn.filter(needed(K)); let (C, N) = (theory_of(common), theory_of(dn));
    good_justifies(a, dn); good_justifies(b, dold); needed_portion(dn, K); legal_sane(dn);
    assert forall|d: Decl| #[trigger] common.contains(d) implies dn.contains(d) && dold.contains(d) && needed(K)(d) by { filter_in(dn, needed(K), d); needed_old(a, b, dn, dold, P, d); }
    assert forall|p: Term| #[trigger] dn.contains(Decl::Axiom(p)) implies common.contains(Decl::Axiom(p)) by { filter_in(dn, needed(K), Decl::Axiom(p)); }
    assert(shared(common, dn, dold));
    assert forall|p: Term| #[trigger] C.axioms.contains(p) implies has_type(C, p, bool_ty()) by {
        axiom_from(common, p); let d = choose|d: Decl| #[trigger] common.contains(d) && new_axiom(d, p); assert(dn.contains(d)); axiom_of(dn, d, p); assert(has_type(N, p, bool_ty()));
        assert forall|x: Sym| #[trigger] refers(x, p) implies K(x) by { assert(shown(a, d)); axiom_needed(a, P, d, p, x); }
        portion_typing(C, N, K, seq![], p); }
    assert(self_contained(C));
    assert forall|p: Term| #[trigger] st_claims(a).axioms.contains(p) implies st_claims(b).axioms.contains(p) by {
        let i = choose|i: int| 0 <= i < a.axioms.len() && p == nameless(#[trigger] a.axioms[i]); let t = a.axioms[i]; assert(ta.axioms.contains(t)); part_has(ta.axioms, tb.axioms, t);
        let j = choose|j: int| 0 <= j < b.axioms.len() && b.axioms[j] == t; assert(p == nameless(b.axioms[j])); }
    assert forall|n: Name| #[trigger] ns.contains(n) implies same_statement(C, st_claims(a), st_claims(b), n) by {
        let k = choose|k: int| 0 <= k < ns.len() && ns[k] == n; let e = P[k]; assert(e.0 == n && a.names.contains(e)); assert(tb.named[k] == e); assert(b.names.contains(e));
        let i = choose|i: int| 0 <= i < a.names.len() && a.names[i] == e; let j = choose|j: int| 0 <= j < b.names.len() && b.names[j] == e;
        let (h, p) = (hyps(e.1), nameless(e.1.c));
        assert((n, h, p) == (a.names[i].0, hyps(a.names[i].1), nameless(a.names[i].1.c))); assert(st_claims(a).theorems.contains((n, h, p)));
        assert((n, h, p) == (b.names[j].0, hyps(b.names[j].1), nameless(b.names[j].1.c))); assert(st_claims(b).theorems.contains((n, h, p)));
        assert(proved(N, a.names[i].1)); provable_is_typed(N, h, p);
        assert forall|x: Sym| #[trigger] refers(x, p) implies K(x) by { refers_is(x, e.1.c); assert(thm_mentions(x, P[k].1)); assert(root(a, P, x)); assert(reach(a, P, 0, x)); }
        portion_typing(C, N, K, seq![], p);
        assert forall|q: Term| #[trigger] h.contains(q) implies has_type(C, q, bool_ty()) by {
            hs_in(e.1.hyps, q); let m = choose|m: int| 0 <= m < e.1.hyps.len() && nameless(#[trigger] e.1.hyps[m]) == q;
            assert forall|x: Sym| #[trigger] refers(x, q) implies K(x) by { refers_is(x, e.1.hyps[m]); assert(thm_mentions(x, P[k].1)); assert(root(a, P, x)); assert(reach(a, P, 0, x)); }
            assert(has_type(N, q, bool_ty())); portion_typing(C, N, K, seq![], q); }
    }
}
}
