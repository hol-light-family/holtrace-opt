//! Higher-order logic, as HOL Light has it. This file is trusted: it says
//! what a theorem is. It computes nothing and knows nothing of a program.
//!
//! The logic is that of John Harrison, "HOL Light: an overview" (TPHOLs 2009),
//! section 2, with the ten rules in the same order. The paper does not spell out
//! the definition of types; it follows HOL Light's fusion.ml.
//!
//! # Terms
//!
//! A bound variable is a number, not a name, so terms that differ only in the
//! names of bound variables are equal, and substitution cannot capture.
//! `Term` also contains ill-typed terms. `has_type` selects the others.
//!
//! # Theorems
//!
//! A `Theory` has type operators, constants and axioms. `closed_under_rules`
//! lists the axioms and the ten rules as conditions on a relation between
//! hypotheses and conclusions. `proves` is the least such relation. Hypotheses
//! are a set.
//!
//! # Axioms and definitions
//!
//! `allowed` says when a `Decl` can extend a theory, and `extend` gives the
//! result. `theory_of` starts from `base` and applies a sequence of them.
//!
//! # Annotations
//!
//! `#[trigger]`, `#![auto]`, `#[verifier::opaque]` and `decreases` are for the
//! verifier; they do not change what is defined.
use vstd::prelude::*;
verus! {

// ------------------------------------------------------------------ syntax
/// A name is a string of bytes; name("bool") is the name `bool`.
pub type Name = Seq<u8>;
pub open spec fn name(s: &str) -> Name { s@.map_values(|c: char| c as u8) }

/// OCaml `compare` on strings: bytes, a prefix is smaller. Result -1, 0, 1.
pub open spec fn cmp_name(a: Name, b: Name) -> int
    decreases a.len()
{
    if a.len() == 0 { if b.len() == 0 { 0 } else { -1 } }
    else if b.len() == 0 { 1 }
    else if a[0] < b[0] { -1 } else if a[0] > b[0] { 1 }
    else { cmp_name(a.skip(1), b.skip(1)) }
}

/// A type variable, or a type operator applied to types
pub enum Ty { Var(Name), App(Name, Seq<Ty>) }

/// Bound(k) belongs to the k-th binder around it, counted from 0 at the
/// innermost one: \x. \y. x is Lam(_, Lam(_, Bound(1))).
pub enum Term { Free(Name, Ty), Bound(nat), Const(Name, Ty), App(Box<Term>, Box<Term>), Lam(Ty, Box<Term>) }

/// The type bool
pub open spec fn bool_ty() -> Ty { Ty::App(name("bool"), seq![]) }
/// The type a -> b
pub open spec fn fun_ty(a: Ty, b: Ty) -> Ty { Ty::App(name("fun"), seq![a, b]) }
/// The application f x
pub open spec fn app(f: Term, x: Term) -> Term { Term::App(Box::new(f), Box::new(x)) }
/// l = r, for l and r of type a
pub open spec fn eq(a: Ty, l: Term, r: Term) -> Term {
    app(app(Term::Const(name("="), fun_ty(a, fun_ty(a, bool_ty()))), l), r)
}
/// \n:a. t
pub open spec fn lam(n: Name, a: Ty, t: Term) -> Term { Term::Lam(a, Box::new(bind(t, 0, n, a))) }
/// t with Bound(k) for the free variable n:a
pub open spec fn bind(t: Term, k: nat, n: Name, a: Ty) -> Term
    decreases t
{
    match t {
        Term::Free(m, b) => if m == n && b == a { Term::Bound(k) } else { t },
        Term::App(f, x) => app(bind(*f, k, n, a), bind(*x, k, n, a)),
        Term::Lam(b, u) => Term::Lam(b, Box::new(bind(*u, k + 1, n, a))),
        _ => t,
    }
}
/// n:a is not free in t: there is nothing to bind.
pub open spec fn not_free(n: Name, a: Ty, t: Term) -> bool { bind(t, 0, n, a) == t }
/// t has no free variables.
pub open spec fn closed(t: Term) -> bool { forall|n: Name, a: Ty| #[trigger] not_free(n, a, t) }

// ------------------------------------------------------------------ substitution
/// t with s(n, a) for each free variable n:a
pub open spec fn subst(s: spec_fn(Name, Ty) -> Term, t: Term) -> Term
    decreases t
{
    match t {
        Term::Free(n, a) => s(n, a),
        Term::App(f, x) => app(subst(s, *f), subst(s, *x)),
        Term::Lam(a, u) => Term::Lam(a, Box::new(subst(s, *u))),
        _ => t,
    }
}
/// a with s(v) for each type variable v
pub open spec fn subst_ty(s: spec_fn(Name) -> Ty, a: Ty) -> Ty
    decreases a
{
    match a {
        Ty::Var(v) => s(v),
        Ty::App(n, l) =>
            Ty::App(n, Seq::new(l.len(), |i: int| if 0 <= i < l.len() { subst_ty(s, l[i]) } else { a })),
    }
}
/// The same in all types of a term
pub open spec fn subst_tys(s: spec_fn(Name) -> Ty, t: Term) -> Term
    decreases t
{
    match t {
        Term::Free(n, a) => Term::Free(n, subst_ty(s, a)),
        Term::Bound(_) => t,
        Term::Const(n, a) => Term::Const(n, subst_ty(s, a)),
        Term::App(f, x) => app(subst_tys(s, *f), subst_tys(s, *x)),
        Term::Lam(a, u) => Term::Lam(subst_ty(s, a), Box::new(subst_tys(s, *u))),
    }
}
/// The type variable a occurs in t.
pub open spec fn ty_has_var(a: Name, t: Ty) -> bool
    decreases t
{
    match t {
        Ty::Var(b) => a == b,
        Ty::App(_, s) => exists|i: int| 0 <= i < s.len() && ty_has_var(a, #[trigger] s[i]),
    }
}

/// A bound variable gets its type from its enclosing lambda.
pub open spec fn has_tyvar(a: Name, t: Term) -> bool
    decreases t
{
    match t {
        Term::Free(_, ty) => ty_has_var(a, ty),
        Term::Bound(_) => false,
        Term::Const(_, ty) => ty_has_var(a, ty),
        Term::App(f, x) => has_tyvar(a, *f) || has_tyvar(a, *x),
        Term::Lam(y, b) => ty_has_var(a, y) || has_tyvar(a, *b),
    }
}

/// Every type variable in the defining term occurs in the constant's type.
pub open spec fn tyvars_in(t: Term, a: Ty) -> bool {
    forall|v: Name| #[trigger] has_tyvar(v, t) ==> ty_has_var(v, a)
}

/// In increasing order, each name once
pub open spec fn sorted_names(vars: Seq<Name>) -> bool {
    forall|i: int, j: int| 0 <= i < j < vars.len() ==> cmp_name(#[trigger] vars[i], #[trigger] vars[j]) < 0
}

/// The parameters of a new type are the type variables of its defining
/// predicate, each once, in HOL Light's bytewise order.
pub open spec fn type_parameters(p: Term, vars: Seq<Name>) -> bool {
    &&& sorted_names(vars)
    &&& forall|v: Name| vars.contains(v) <==> #[trigger] has_tyvar(v, p)
}

// ------------------------------------------------------------------ typing
/// Type operators with their arity, constants with their most general type, and axioms.
pub struct Theory { pub tys: Map<Name, nat>, pub consts: Map<Name, Ty>, pub axioms: ISet<Term> }

pub open spec fn is_type(T: Theory, a: Ty) -> bool
    decreases a
{
    match a {
        Ty::Var(_) => true,
        Ty::App(n, l) => T.tys.contains_pair(n, l.len())
            && forall|i: int| 0 <= i < l.len() ==> is_type(T, #[trigger] l[i]),
    }
}
/// The type of t, if t is well formed. env has the types of the bound variables, the innermost last.
pub open spec fn typing(T: Theory, env: Seq<Ty>, t: Term) -> Option<Ty>
    decreases t
{
    match t {
        Term::Free(_, a) => if is_type(T, a) { Some(a) } else { None },
        Term::Bound(k) => if k < env.len() { Some(env[env.len() - 1 - k]) } else { None },
        Term::Const(n, a) =>
            if is_type(T, a) && T.consts.dom().contains(n)
                && exists|s: spec_fn(Name) -> Ty| a == #[trigger] subst_ty(s, T.consts[n])
            { Some(a) } else { None },
        Term::App(f, x) => match (typing(T, env, *f), typing(T, env, *x)) {
            (Some(Ty::App(n, l)), Some(a)) if l.len() == 2 && Ty::App(n, l) == fun_ty(a, l[1]) => Some(l[1]),
            _ => None,
        },
        Term::Lam(a, u) => match typing(T, env.push(a), *u) {
            Some(b) if is_type(T, a) => Some(fun_ty(a, b)),
            _ => None,
        },
    }
}
/// t is well formed, has no loose bound variable, and has type a.
pub open spec fn has_type(T: Theory, t: Term, a: Ty) -> bool { typing(T, seq![], t) == Some(a) }

// ------------------------------------------------------------------ provability
/// A relation between hypotheses and a conclusion
pub type Judgement = spec_fn(Set<Term>, Term) -> bool;

/// P has the axioms of T, and each of HOL Light's rules leads from P to P.
#[verifier::opaque]
pub open spec fn closed_under_rules(T: Theory, P: Judgement) -> bool {
    // axioms
    &&& forall|p: Term| #![auto] T.axioms.contains(p) ==> P(set![], p)
    // REFL
    &&& forall|t: Term, a: Ty| #![auto] has_type(T, t, a) ==> P(set![], eq(a, t, t))
    // TRANS
    &&& forall|g: Set<Term>, h: Set<Term>, a: Ty, l: Term, m: Term, r: Term| #![auto]
        P(g, eq(a, l, m)) && P(h, eq(a, m, r)) ==> P(g + h, eq(a, l, r))
    // MK_COMB
    &&& forall|g: Set<Term>, h: Set<Term>, a: Ty, b: Ty, f1: Term, f2: Term, x1: Term, x2: Term| #![auto]
        P(g, eq(fun_ty(a, b), f1, f2)) && P(h, eq(a, x1, x2)) ==> P(g + h, eq(b, app(f1, x1), app(f2, x2)))
    // ABS
    &&& forall|h: Set<Term>, n: Name, a: Ty, b: Ty, l: Term, r: Term|
        #[trigger] P(h, eq(b, l, r)) && is_type(T, a)
            && (forall|p: Term| #![auto] h.contains(p) ==> not_free(n, a, p))
        ==> P(h, eq(fun_ty(a, b), #[trigger] lam(n, a, l), lam(n, a, r)))
    // BETA
    &&& forall|n: Name, a: Ty, b: Ty, t: Term| #![auto]
        is_type(T, a) && has_type(T, t, b) ==> P(set![], eq(b, app(lam(n, a, t), Term::Free(n, a)), t))
    // ASSUME
    &&& forall|p: Term| #![auto] has_type(T, p, bool_ty()) ==> P(set![p], p)
    // EQ_MP
    &&& forall|g: Set<Term>, h: Set<Term>, p: Term, q: Term| #![auto]
        P(g, eq(bool_ty(), p, q)) && P(h, p) ==> P(g + h, q)
    // DEDUCT_ANTISYM_RULE
    &&& forall|g: Set<Term>, h: Set<Term>, p: Term, q: Term| #![auto]
        P(g, p) && P(h, q) ==> P(g.remove(q) + h.remove(p), eq(bool_ty(), p, q))
    // INST
    &&& forall|h: Set<Term>, p: Term, s: spec_fn(Name, Ty) -> Term|
        #[trigger] P(h, p) && (forall|n: Name, a: Ty| is_type(T, a) ==> has_type(T, #[trigger] s(n, a), a))
        ==> P(h.map(|q: Term| subst(s, q)), #[trigger] subst(s, p))
    // INST_TYPE
    &&& forall|h: Set<Term>, p: Term, s: spec_fn(Name) -> Ty|
        #[trigger] P(h, p) && (forall|v: Name| is_type(T, #[trigger] s(v)))
        ==> P(h.map(|q: Term| subst_tys(s, q)), #[trigger] subst_tys(s, p))
}
/// h |- p is a theorem of T: it is in every such P, that is, in the least one.
pub open spec fn proves(T: Theory, h: Set<Term>, p: Term) -> bool {
    forall|P: Judgement| #[trigger] closed_under_rules(T, P) ==> P(h, p)
}

// ------------------------------------------------------------------ axioms and definitions
/// A step that extends a theory
pub enum Decl {
    /// a new axiom
    Axiom(Term),
    /// a new constant n of type a, with n = t
    Const(Name, Ty, Term),
    /// a new type n(vars), in bijection with { x:a | p x } through the new constants abs and rep
    Type { n: Name, vars: Seq<Name>, abs: Name, rep: Name, a: Ty, p: Term },
}
/// The type operator n applied to its parameters
pub open spec fn new_type(n: Name, vars: Seq<Name>) -> Ty { Ty::App(n, vars.map_values(|v: Name| Ty::Var(v))) }

/// Can T be extended by d?
pub open spec fn allowed(T: Theory, d: Decl) -> bool {
    match d {
        Decl::Axiom(p) => has_type(T, p, bool_ty()),
        Decl::Const(n, a, t) => !T.consts.dom().contains(n) && has_type(T, t, a) && closed(t) && tyvars_in(t, a),
        Decl::Type { n, vars, abs, rep, a, p } => {
            &&& !T.tys.dom().contains(n)
            &&& !T.consts.dom().contains(abs) && !T.consts.dom().contains(rep) && abs != rep
            &&& has_type(T, p, fun_ty(a, bool_ty())) && closed(p)
            &&& type_parameters(p, vars)
            // some w satisfies p, so the type is not empty
            &&& exists|w: Term| proves(T, set![], #[trigger] app(p, w))
        },
    }
}
/// T with d. A definition adds its equation as an axiom.
pub open spec fn extend(T: Theory, d: Decl) -> Theory {
    match d {
        Decl::Axiom(p) => Theory { axioms: T.axioms.insert(p), ..T },
        Decl::Const(n, a, t) =>
            Theory { consts: T.consts.insert(n, a), axioms: T.axioms.insert(eq(a, Term::Const(n, a), t)), ..T },
        Decl::Type { n, vars, abs, rep, a, p } => {
            let b = new_type(n, vars);
            let (to, from) = (Term::Const(abs, fun_ty(a, b)), Term::Const(rep, fun_ty(b, a)));
            let (x, y) = (Term::Free(name("a"), b), Term::Free(name("r"), a));
            let abs_rep = eq(b, app(to, app(from, x)), x);
            let rep_abs = eq(bool_ty(), app(p, y), eq(a, app(from, app(to, y)), y));
            Theory {
                tys: T.tys.insert(n, vars.len()),
                consts: T.consts.insert(abs, fun_ty(a, b)).insert(rep, fun_ty(b, a)),
                axioms: T.axioms.insert(abs_rep).insert(rep_abs),
            }
        },
    }
}
/// The theory before any declaration: booleans, functions, a type `ind`, equality, and an
/// operator @. Only axioms say that `ind` is infinite and that @ chooses.
pub open spec fn base() -> Theory {
    let a = Ty::Var(name("A"));
    Theory {
        tys: map![name("bool") => 0nat, name("fun") => 2nat, name("ind") => 0nat],
        consts: map![
            name("=") => fun_ty(a, fun_ty(a, bool_ty())),
            name("@") => fun_ty(fun_ty(a, bool_ty()), a)
        ],
        axioms: iset![],
    }
}
/// The theory after the declarations ds
pub open spec fn theory_of(ds: Seq<Decl>) -> Theory
    decreases ds.len()
{ if ds.len() == 0 { base() } else { extend(theory_of(ds.drop_last()), ds.last()) } }
/// Each declaration is allowed after those before it.
pub open spec fn legal(ds: Seq<Decl>) -> bool
    decreases ds.len()
{ ds.len() == 0 || legal(ds.drop_last()) && allowed(theory_of(ds.drop_last()), ds.last()) }
}
