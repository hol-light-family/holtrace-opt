//! Types, terms and sequents as a trace has them, following HOL Light's kernel.
//!
//! Bound variables have names, and hypotheses are an ordered list, because a trace
//! can observe both. The file defines the kernel's order on terms, its operations
//! on hypotheses, and its two substitutions. `nameless` and `hyps` translate
//! terms and hypotheses to those of [`crate::hol`].
use vstd::prelude::*;
verus! {
pub use crate::hol::*;

// ---------------------------------------------------------------- syntax
/// Name-carrying terms, as in fusion.ml. A binder is a variable by type.
pub enum Tm {
    Var(Name, Ty),
    Const(Name, Ty),
    Comb(Box<Tm>, Box<Tm>),
    Abs(Name, Ty, Box<Tm>),
}

/// A sequent. `hyps` is the kernel's list: its order can be observed.
pub struct Thm { pub hyps: Seq<Tm>, pub c: Tm }

pub open spec fn n_bool() -> Name { name("bool") }
pub open spec fn n_fun() -> Name { name("fun") }
pub open spec fn n_ind() -> Name { name("ind") }
pub open spec fn n_eq() -> Name { name("=") }
pub open spec fn n_select() -> Name { name("@") }
pub open spec fn n_A() -> Name { name("A") }
pub open spec fn n_a() -> Name { name("a") }
pub open spec fn n_r() -> Name { name("r") }

/// t is a function type.
pub open spec fn is_fun(t: Ty) -> bool { t matches Ty::App(n, a) && n == n_fun() && a.len() == 2 }
pub open spec fn dom(t: Ty) -> Ty { t->App_1[0] }
pub open spec fn cod(t: Ty) -> Ty { t->App_1[1] }

pub open spec fn comb(f: Tm, x: Tm) -> Tm { Tm::Comb(Box::new(f), Box::new(x)) }
pub open spec fn abs(n: Name, ty: Ty, b: Tm) -> Tm { Tm::Abs(n, ty, Box::new(b)) }

/// The type of a term, taken from its parts without checking them
pub open spec fn type_of(t: Tm) -> Ty
    decreases t
{
    match t {
        Tm::Var(_, ty) => ty,
        Tm::Const(_, ty) => ty,
        Tm::Comb(f, _) => { let ft = type_of(*f); if is_fun(ft) { cod(ft) } else { ft } },
        Tm::Abs(_, ty, b) => fun_ty(ty, type_of(*b)),
    }
}

/// The equation l = r
pub open spec fn mk_eq(l: Tm, r: Tm) -> Tm {
    comb(comb(Tm::Const(n_eq(), fun_ty(type_of(l), fun_ty(type_of(l), bool_ty()))), l), r)
}
/// t is an equation. `eq_l` and `eq_r` are its sides.
pub open spec fn is_eq(t: Tm) -> bool {
    t matches Tm::Comb(f, _) && *f matches Tm::Comb(g, _) && *g matches Tm::Const(n, _) && n == n_eq()
}
pub open spec fn eq_l(t: Tm) -> Tm { *(*t->Comb_0)->Comb_1 }
pub open spec fn eq_r(t: Tm) -> Tm { *t->Comb_1 }

// ---------------------------------------------------------------- order
/// OCaml `compare` on types, with the result -1, 0 or 1
pub open spec fn cmp_ty(a: Ty, b: Ty) -> int
    decreases a, 1nat, 0int
{
    match (a, b) {
        (Ty::Var(x), Ty::Var(y)) => cmp_name(x, y),
        (Ty::Var(_), _) => -1,
        (_, Ty::Var(_)) => 1,
        (Ty::App(m, s), Ty::App(n, t)) => {
            let c = cmp_name(m, n);
            if c != 0 { c } else { cmp_tys(a, s, t, 0) }
        },
    }
}
pub open spec fn cmp_tys(par: Ty, s: Seq<Ty>, t: Seq<Ty>, i: nat) -> int
    decreases par, 0nat, s.len() - i when par matches Ty::App(_, s2) && s2 == s && i <= s.len()
{
    if i >= s.len() { if i >= t.len() { 0 } else { -1 } }
    else if i >= t.len() { 1 }
    else { let c = cmp_ty(s[i as int], t[i as int]); if c != 0 { c } else { cmp_tys(par, s, t, i + 1) } }
}

/// Pairs of corresponding binders
pub type Env = Seq<(Tm, Tm)>;   // innermost binder LAST

/// Order on two variables or two constants
pub open spec fn cmp_atom(a: Tm, b: Tm) -> int {
    match (a, b) {
        (Tm::Var(m, s), Tm::Var(n, t)) => { let c = cmp_name(m, n); if c != 0 { c } else { cmp_ty(s, t) } },
        (Tm::Const(m, s), Tm::Const(n, t)) => { let c = cmp_name(m, n); if c != 0 { c } else { cmp_ty(s, t) } },
        _ => 0,
    }
}
/// Order on variables below binders
pub open spec fn ordav(env: Env, x1: Tm, x2: Tm) -> int
    decreases env.len()
{
    if env.len() == 0 { cmp_atom(x1, x2) }
    else if x1 == env.last().0 { if x2 == env.last().1 { 0 } else { -1 } }
    else if x2 == env.last().1 { 1 }
    else { ordav(env.drop_last(), x1, x2) }
}
/// Order on terms below binders
pub open spec fn orda(env: Env, a: Tm, b: Tm) -> int
    decreases a
{
    match (a, b) {
        (Tm::Var(..), Tm::Var(..)) => ordav(env, a, b),
        (Tm::Const(..), Tm::Const(..)) => cmp_atom(a, b),
        (Tm::Comb(s1, t1), Tm::Comb(s2, t2)) => {
            let c = orda(env, *s1, *s2);
            if c != 0 { c } else { orda(env, *t1, *t2) }
        },
        (Tm::Abs(n1, y1, t1), Tm::Abs(n2, y2, t2)) => {
            let c = cmp_ty(y1, y2);
            if c != 0 { c } else { orda(env.push((Tm::Var(n1, y1), Tm::Var(n2, y2))), *t1, *t2) }
        },
        (Tm::Const(..), _) => -1,
        (_, Tm::Const(..)) => 1,
        (Tm::Var(..), _) => -1,
        (_, Tm::Var(..)) => 1,
        (Tm::Comb(..), _) => -1,
        (_, Tm::Comb(..)) => 1,
    }
}
/// HOL Light's order on terms, which ignores the names of bound variables
pub open spec fn alphaorder(a: Tm, b: Tm) -> int { orda(seq![], a, b) }
/// a and b differ at most in the names of bound variables.
pub open spec fn aconv(a: Tm, b: Tm) -> bool { alphaorder(a, b) == 0 }

// ---------------------------------------------------------------- hypothesis lists
/// Merges two ordered lists. Of two equivalent terms, the one in a stays.
pub open spec fn term_union(a: Seq<Tm>, b: Seq<Tm>) -> Seq<Tm>
    decreases a.len() + b.len()
{
    if a.len() == 0 { b } else if b.len() == 0 { a } else {
        let c = alphaorder(a[0], b[0]);
        if c == 0 { seq![a[0]] + term_union(a.skip(1), b.skip(1)) }
        else if c < 0 { seq![a[0]] + term_union(a.skip(1), b) }
        else { seq![b[0]] + term_union(a, b.skip(1)) }
    }
}
/// Removes t from an ordered list
pub open spec fn term_remove(t: Tm, l: Seq<Tm>) -> Seq<Tm>
    decreases l.len()
{
    if l.len() == 0 { l } else {
        let c = alphaorder(t, l[0]);
        if c > 0 { seq![l[0]] + term_remove(t, l.skip(1)) } else if c == 0 { l.skip(1) } else { l }
    }
}
/// `m[i]` is the image of `l[i]`. (HOL Light passes the function.)
pub open spec fn term_image(l: Seq<Tm>, m: Seq<Tm>) -> Seq<Tm>
    decreases l.len()
{
    if l.len() == 0 { l } else {
        let t = term_image(l.skip(1), m.skip(1));
        if m[0] == l[0] && t == l.skip(1) { l } else { term_union(seq![m[0]], t) }
    }
}

// ---------------------------------------------------------------- free variables
/// v is free in t.
pub open spec fn vfree_in(v: Tm, t: Tm) -> bool
    decreases t
{
    match t {
        Tm::Var(..) => t == v,
        Tm::Const(..) => false,
        Tm::Comb(f, x) => vfree_in(v, *f) || vfree_in(v, *x),
        Tm::Abs(n, ty, b) => v != Tm::Var(n, ty) && vfree_in(v, *b),
    }
}
/// t has no free variables.
pub open spec fn closed(t: Tm) -> bool { forall|v: Tm| !#[trigger] vfree_in(v, t) }

/// Note the binder: its type counts, though it is not a term.
pub open spec fn tm_has_tyvar(a: Name, t: Tm) -> bool
    decreases t
{
    match t {
        Tm::Var(_, ty) => ty_has_var(a, ty),
        Tm::Const(_, ty) => ty_has_var(a, ty),
        Tm::Comb(f, x) => tm_has_tyvar(a, *f) || tm_has_tyvar(a, *x),
        Tm::Abs(_, ty, b) => ty_has_var(a, ty) || tm_has_tyvar(a, *b),
    }
}

// ---------------------------------------------------------------- substitution
pub type Subst = Seq<(Tm, Tm)>;       // (replacement, variable); the first pair wins
pub type TySubst = Seq<(Ty, Name)>;

/// The replacement for v, or v itself
pub open spec fn lookup(th: Subst, v: Tm) -> Tm
    decreases th.len()
{
    if th.len() == 0 { v } else if th[0].1 == v { th[0].0 } else { lookup(th.skip(1), v) }
}
pub open spec fn other_than(v: Tm) -> spec_fn((Tm, Tm)) -> bool { |p: (Tm, Tm)| p.1 != v }
/// th without the pairs for v
pub open spec fn without(th: Subst, v: Tm) -> Subst { th.filter(other_than(v)) }
/// Each pair has a variable, and a replacement of its type.
pub open spec fn good_subst(th: Subst) -> bool {
    forall|i: int| 0 <= i < th.len() ==> (((#[trigger] th[i]).1) matches Tm::Var(_, y) && type_of(th[i].0) == y)
}

/// n followed by k primes
pub open spec fn primes(n: Name, k: nat) -> Name
    decreases k
{ if k == 0 { n } else { primes(n.push(39u8), (k - 1) as nat) } }

/// `k` is the number of primes that `variant` adds to v = Var(n, ty).
pub open spec fn is_variant_count(avoid: spec_fn(Tm) -> bool, n: Name, ty: Ty, k: nat) -> bool {
    &&& !avoid(Tm::Var(primes(n, k), ty))
    &&& forall|j: nat| j < k ==> avoid(Tm::Var(#[trigger] primes(n, j), ty))
}
/// n with as few primes as are needed to avoid the given variables
pub open spec fn variant(avoid: spec_fn(Tm) -> bool, n: Name, ty: Ty) -> Name {
    primes(n, choose|k: nat| is_variant_count(avoid, n, ty, k))
}
/// Substitution in s would capture v.
pub open spec fn captures(th: Subst, v: Tm, s: Tm) -> bool {
    exists|i: int| 0 <= i < th.len() && vfree_in(v, (#[trigger] th[i]).0) && vfree_in(th[i].1, s)
}
pub open spec fn free_in(t: Tm) -> spec_fn(Tm) -> bool { |v: Tm| vfree_in(v, t) }

/// HOL Light's `vsubst`: substitution for free variables. It renames a binder that
/// would capture a variable.
pub open spec fn vsubst(th: Subst, t: Tm) -> Tm
    decreases t
{
    match t {
        Tm::Var(..) => lookup(th, t),
        Tm::Const(..) => t,
        Tm::Comb(f, x) => comb(vsubst(th, *f), vsubst(th, *x)),
        Tm::Abs(n, ty, s) => {
            let v = Tm::Var(n, ty);
            let th1 = without(th, v);
            let s1 = vsubst(th1, *s);
            if th1.len() == 0 || s1 == *s { t }
            else if captures(th1, v, *s) {
                let n2 = variant(free_in(s1), n, ty);
                abs(n2, ty, vsubst(seq![(Tm::Var(n2, ty), v)] + th1, *s))
            } else { abs(n, ty, s1) }
        },
    }
}

pub open spec fn ty_lookup(th: TySubst, a: Name) -> Ty
    decreases th.len()
{
    if th.len() == 0 { Ty::Var(a) } else if th[0].1 == a { th[0].0 } else { ty_lookup(th.skip(1), a) }
}
/// Substitution for the type variables of a type
pub open spec fn type_subst(th: TySubst, t: Ty) -> Ty
    decreases t
{
    match t {
        Ty::Var(a) => ty_lookup(th, a),
        Ty::App(n, s) => Ty::App(n, Seq::new(s.len(), |i: int| if 0 <= i < s.len() { type_subst(th, s[i]) } else { t })),
    }
}

/// A recursive call can signal capture with `Clash` or run out of fuel.
/// `substitutions::inst_total` proves that `inst_top` returns a term.
pub enum IRes { Ok(Tm), Clash(Tm), Stuck }

pub open spec fn env_lookup(env: Env, d: Tm, v2: Tm) -> Tm
    decreases env.len()
{
    if env.len() == 0 { d } else if env.last().1 == v2 { env.last().0 } else { env_lookup(env.drop_last(), d, v2) }
}
pub open spec fn size(t: Tm) -> nat
    decreases t
{
    match t {
        Tm::Comb(f, x) => size(*f) + size(*x) + 1,
        Tm::Abs(_, _, b) => size(*b) + 1,
        _ => 1,
    }
}
/// The names that `variant ifrees y'` must avoid: instances of frees of t.
pub open spec fn inst_free(th: TySubst, t: Tm) -> spec_fn(Tm) -> bool {
    |v: Tm| exists|m: Name, ty: Ty| #[trigger] vfree_in(Tm::Var(m, ty), t) && v == Tm::Var(m, type_subst(th, ty))
}
/// `fuel` bounds the recursion depth; `inst_top` gives size(t), which
/// suffices because renaming a variable keeps the size.
pub open spec fn inst(fuel: nat, env: Env, th: TySubst, t: Tm) -> IRes
    decreases fuel
{
    if fuel == 0 { IRes::Stuck } else {
        let fu = (fuel - 1) as nat;
        match t {
            Tm::Var(n, ty) => {
                let t2 = Tm::Var(n, type_subst(th, ty));
                if env_lookup(env, t, t2) == t { IRes::Ok(t2) } else { IRes::Clash(t2) }
            },
            Tm::Const(n, ty) => IRes::Ok(Tm::Const(n, type_subst(th, ty))),
            Tm::Comb(f, x) => match inst(fu, env, th, *f) {
                IRes::Ok(f2) => match inst(fu, env, th, *x) { IRes::Ok(x2) => IRes::Ok(comb(f2, x2)), e => e },
                e => e,
            },
            Tm::Abs(n, ty, b) => {
                let ty2 = type_subst(th, ty);
                let y2 = Tm::Var(n, ty2);
                match inst(fu, env.push((Tm::Var(n, ty), y2)), th, *b) {
                    IRes::Ok(b2) => IRes::Ok(abs(n, ty2, b2)),
                    IRes::Stuck => IRes::Stuck,
                    IRes::Clash(w) => if w != y2 { IRes::Clash(w) } else {
                        let z = variant(inst_free(th, *b), n, ty2);
                        let b1 = vsubst(seq![(Tm::Var(z, ty), Tm::Var(n, ty))], *b);
                        match inst(fu, env.push((Tm::Var(z, ty), Tm::Var(z, ty2))), th, b1) {
                            IRes::Ok(b2) => IRes::Ok(abs(z, ty2, b2)),
                            IRes::Stuck => IRes::Stuck,
                            IRes::Clash(w2) => if w2 == Tm::Var(z, ty2) { IRes::Stuck } else { IRes::Clash(w2) },
                        }
                    },
                }
            },
        }
    }
}
/// HOL Light's `inst`: substitution for the type variables of a term
pub open spec fn inst_top(th: TySubst, t: Tm) -> IRes { inst(size(t), seq![], th, t) }

/// Interprets a named term using the bound-variable indices of HOL.
pub open spec fn nameless(t: Tm) -> Term
    decreases t
{
    match t {
        Tm::Var(n, ty) => Term::Free(n, ty),
        Tm::Const(n, ty) => Term::Const(n, ty),
        Tm::Comb(f, x) => app(nameless(*f), nameless(*x)),
        Tm::Abs(n, ty, b) => lam(n, ty, nameless(*b)),
    }
}
/// A list of hypotheses as a set of HOL terms
pub open spec fn hs(l: Seq<Tm>) -> Set<Term> { l.map_values(|h: Tm| nameless(h)).to_set() }
/// The hypotheses of a theorem as a set of HOL terms
pub open spec fn hyps(t: Thm) -> Set<Term> { hs(t.hyps) }
}
