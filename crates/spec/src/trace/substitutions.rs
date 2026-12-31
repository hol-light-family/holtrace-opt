//! Substitutions with finitely many entries. HOL's rules INST and INST_TYPE take a
//! function on all variables, and a trace line has a list. The proofs give a list
//! with the same effect on a given sequent.
use crate::trace::*;
use crate::hol::*;
use crate::hol::Theory;
use crate::trace::rules::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::trace::completeness::*;
use crate::trace::derivations::*;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::v1::spelling::*;
use crate::trace::syntax_facts::*;
use vstd::prelude::*;

verus! {

/// List the variables that a type substitution can inspect.
spec fn type_vars(t: Ty) -> Seq<Name>
    decreases t, 1nat
{
    match t {
        Ty::Var(n) => seq![n],
        Ty::App(_, a) => child_vars(t,a).flatten(),
    }
}

spec fn child_vars(t: Ty, a: Seq<Ty>) -> Seq<Seq<Name>>
    decreases t, 0nat when t matches Ty::App(_,args) && args == a
{
    Seq::new(a.len(), |i: int| if 0 <= i < a.len() { type_vars(a[i]) } else { seq![] })
}

proof fn flat_member<A>(parts: Seq<Seq<A>>, i: int, x: A)
    requires 0 <= i < parts.len(), parts[i].contains(x)
    ensures parts.flatten().contains(x)
    decreases i
{
    let rest = parts.drop_first();
    let flat = parts.flatten();
    if i == 0 {
        let j = choose|j: int| 0 <= j < parts[0].len() && parts[0][j] == x;
        assert(flat[j] == x);
    } else {
        assert(rest[i-1] == parts[i]);
        flat_member(rest, i-1, x);
        let j = choose|j: int| 0 <= j < rest.flatten().len() && rest.flatten()[j] == x;
        assert(flat[parts[0].len() + j] == x);
    }
}

proof fn type_support(t: Ty, n: Name)
    requires ty_has_var(n, t)
    ensures type_vars(t).contains(n)
    decreases t
{
    if let Ty::App(_, a) = t {
        let i = choose|i: int| 0 <= i < a.len() && ty_has_var(n, #[trigger] a[i]);
        type_support(a[i], n);
        let parts = child_vars(t,a);
        flat_member(parts, i, n);
        assert(type_vars(t) == parts.flatten());
    } else {
        assert(type_vars(t)[0] == n);
    }
}

proof fn agree_ty(s: spec_fn(Name) -> Ty, r: spec_fn(Name) -> Ty, t: Ty)
    requires forall|n: Name| #[trigger] ty_has_var(n,t) ==> s(n) == r(n)
    ensures subst_ty(s,t) == subst_ty(r,t)
    decreases t
{
    if let Ty::App(_, a) = t {
        assert forall|i: int| 0 <= i < a.len() implies subst_ty(s, #[trigger] a[i]) == subst_ty(r,a[i]) by {
            assert forall|n: Name| #[trigger] ty_has_var(n,a[i]) implies s(n) == r(n) by {
                assert(ty_has_var(n,t));
            }
            agree_ty(s,r,a[i]);
        }
        assert(subst_ty(s,t)->App_1 =~= subst_ty(r,t)->App_1);
    } else {
        assert(ty_has_var(t->Var_0,t));
    }
}

spec fn type_pairs(vars: Seq<Name>, s: spec_fn(Name) -> Ty) -> TySubst {
    vars.map_values(|n: Name| (s(n),n))
}

proof fn lookup_type_pair(vars: Seq<Name>, s: spec_fn(Name) -> Ty, n: Name)
    requires vars.contains(n)
    ensures ty_lookup(type_pairs(vars,s),n) == s(n)
    decreases vars.len()
{
    if vars[0] != n {
        let i = choose|i: int| 0 <= i < vars.len() && vars[i] == n;
        assert(vars.skip(1)[i-1] == n);
        assert(type_pairs(vars,s).skip(1) =~= type_pairs(vars.skip(1),s));
        lookup_type_pair(vars.skip(1),s,n);
    }
}

/// A functional HOL instance of a type has a finite list of substitutions.
pub proof fn finite_instance(g: Ty, t: Ty)
    requires instance(g,t)
    ensures is_instance(g,t)
{
    let s = choose|s: spec_fn(Name) -> Ty| t == #[trigger] subst_ty(s,g);
    let vars = type_vars(g);
    let pairs = type_pairs(vars,s);
    assert forall|n: Name| #[trigger] ty_has_var(n,g) implies as_tyfun(pairs)(n) == s(n) by {
        type_support(g,n);
        lookup_type_pair(vars,s,n);
    }
    agree_ty(as_tyfun(pairs),s,g);
    type_subst_same(pairs,g);
    assert(t == type_subst(pairs,g));
}


/// A free variable in a substituted term came from the image of a free variable.
proof fn free_preimage(s: spec_fn(Name, Ty) -> Term, t: Term, m: Name, y: Ty)
    requires is_free(m,y,subst(s,t))
    ensures exists|n: Name, a: Ty| #[trigger] is_free(n,a,t) && is_free(m,y,s(n,a))
    decreases t
{
    match t {
        Term::App(f,x) => {
            let child = if is_free(m,y,subst(s,*f)) { *f } else { *x };
            free_preimage(s,child,m,y);
            let (n,a) = choose|n: Name, a: Ty| #[trigger] is_free(n,a,child) && is_free(m,y,s(n,a));
            assert(is_free(n,a,t));
        }
        Term::Lam(_,b) => {
            free_preimage(s,*b,m,y);
            let (n,a) = choose|n: Name, a: Ty| #[trigger] is_free(n,a,*b) && is_free(m,y,s(n,a));
            assert(is_free(n,a,t));
        }
        Term::Free(n,a) => { assert(is_free(n,a,t)); }
        _ => {}
    }
}

proof fn renamed_free(t: Tm, n: Name, z: Name, a: Ty, m: Name, y: Ty)
    requires vfree_in(Tm::Var(m,y), vsubst(seq![(Tm::Var(z,a),Tm::Var(n,a))],t)),
        Tm::Var(m,y) != Tm::Var(z,a)
    ensures vfree_in(Tm::Var(m,y),t), Tm::Var(m,y) != Tm::Var(n,a)
{
    let ren = seq![(Tm::Var(z,a),Tm::Var(n,a))];
    let s = as_fun(ren);
    vsubst_same(ren,t);
    free_same(vsubst(ren,t),m,y);
    free_preimage(s,nameless(t),m,y);
    let (k,b) = choose|k: Name,b: Ty| #[trigger] is_free(k,b,nameless(t)) && is_free(m,y,s(k,b));
    if Tm::Var(k,b) != Tm::Var(n,a) { lookup_miss(ren,Tm::Var(k,b)); }
    assert(ren[0] == (Tm::Var(z,a),Tm::Var(n,a)));
    free_same(t,k,b);
}

/// A clash identifies a free variable captured by an enclosing binder after
/// instantiation. Renaming the offending binder removes this particular clash.
spec fn clash(env: Env, th: TySubst, t: Tm, w: Tm) -> bool {
    exists|m: Name,y: Ty| #[trigger] vfree_in(Tm::Var(m,y),t)
        && w == Tm::Var(m,type_subst(th,y)) && !kept(env,th,m,y)
}

proof fn fresh_instance(th: TySubst, t: Tm, n: Name, y: Ty)
    ensures !inst_free(th,t)(Tm::Var(variant(inst_free(th,t),n,y),y))
{
    let av = inst_free(th,t);
    assert forall|m: Name, a: Ty| #[trigger] av(Tm::Var(m,a)) implies m.len() <= longest(t) by {
        let (k,b) = choose|k: Name, b: Ty| #[trigger] vfree_in(Tm::Var(k,b),t)
            && Tm::Var(m,a) == Tm::Var(k,type_subst(th,b));
        longest_is(t,k,b);
    }
    variant_new(av,n,y,longest(t));
}

proof fn inst_clash(fuel: nat, env: Env, th: TySubst, t: Tm)
    requires fuel >= size(t)
    ensures !(inst(fuel,env,th,t) is Stuck),
        inst(fuel,env,th,t) matches IRes::Clash(w) ==> clash(env,th,t,w)
    decreases fuel
{
    let f = (fuel-1) as nat;
    match t {
        Tm::Var(m,y) => { assert(vfree_in(Tm::Var(m,y),t)); }
        Tm::Const(..) => {}
        Tm::Comb(p,q) => {
            inst_clash(f,env,th,*p);
            inst_clash(f,env,th,*q);
            if let IRes::Clash(w) = inst(fuel,env,th,t) {
                let child = if inst(f,env,th,*p) is Clash { *p } else { *q };
                assert(clash(env,th,child,w));
                let (m,y) = choose|m: Name,y: Ty| #[trigger] vfree_in(Tm::Var(m,y),child)
                    && w == Tm::Var(m,type_subst(th,y)) && !kept(env,th,m,y);
                assert(vfree_in(Tm::Var(m,y),t));
            }
        }
        Tm::Abs(n,a,b) => {
            let y2 = type_subst(th,a);
            let v = Tm::Var(n,a);
            let dst = Tm::Var(n,y2);
            let e = env.push((v,dst));
            assert(e.last() == (v,dst) && e.drop_last() =~= env);
            inst_clash(f,e,th,*b);
            if let IRes::Clash(w) = inst(f,e,th,*b) {
                if w != dst {
                    let (m,y) = choose|m: Name,y: Ty| #[trigger] vfree_in(Tm::Var(m,y),*b)
                        && w == Tm::Var(m,type_subst(th,y)) && !kept(e,th,m,y);
                    assert(vfree_in(Tm::Var(m,y),t));
                    assert(!kept(env,th,m,y));
                } else {
                    let z = variant(inst_free(th,*b),n,y2);
                    let src2 = Tm::Var(z,a);
                    let dst2 = Tm::Var(z,y2);
                    let e2 = env.push((src2,dst2));
                    let ren = seq![(src2,v)];
                    let b2 = vsubst(ren,*b);
                    assert(e2.last() == (src2,dst2) && e2.drop_last() =~= env);
                    assert(ren[0] == (src2,v));
                    assert(renaming(ren));
                    vsubst_size(ren,*b);
                    inst_clash(f,e2,th,b2);
                    if let IRes::Clash(w2) = inst(f,e2,th,b2) {
                        let (m,y) = choose|m: Name,y: Ty| #[trigger] vfree_in(Tm::Var(m,y),b2)
                            && w2 == Tm::Var(m,type_subst(th,y)) && !kept(e2,th,m,y);
                        if Tm::Var(m,y) == src2 { assert(kept(e2,th,m,y)); }
                        renamed_free(*b,n,z,a,m,y);
                        if w2 == dst2 {
                            assert(inst_free(th,*b)(dst2));
                            fresh_instance(th,*b,n,y2);
                        }
                        assert(vfree_in(Tm::Var(m,y),t));
                        assert(!kept(env,th,m,y));
                        assert(clash(env,th,t,w2));
                    }
                }
            }
        }
    }
}

/// With sufficient fuel, a recursive call either succeeds or reports capture.
pub proof fn inst_never_stuck(env:Env, th:TySubst, t:Tm)
    ensures !(insts(env,th,t) is Stuck)
{
    inst_clash(size(t),env,th,t);
}

/// At the root there are no enclosing binders that could cause a clash.
pub proof fn inst_total(th: TySubst, t: Tm)
    ensures inst_top(th,t) is Ok
{
    inst_clash(size(t),seq![],th,t);
    if let IRes::Clash(w) = inst_top(th,t) {
        let (m,y) = choose|m: Name,y: Ty| #[trigger] vfree_in(Tm::Var(m,y),t)
            && w == Tm::Var(m,type_subst(th,y)) && !kept(seq![],th,m,y);
        assert(kept(seq![],th,m,y));
    }
}


spec fn term_type_vars(t: Term) -> Seq<Name>
    decreases t
{
    match t {
        Term::Free(_,a) | Term::Const(_,a) => type_vars(a),
        Term::Lam(a,b) => type_vars(a) + term_type_vars(*b),
        Term::App(f,x) => term_type_vars(*f) + term_type_vars(*x),
        Term::Bound(_) => seq![],
    }
}

proof fn joined_member<A>(a: Seq<A>, b: Seq<A>, x: A)
    ensures (a+b).contains(x) <==> a.contains(x) || b.contains(x)
{
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a+b)[i] == x);
    } else if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert((a+b)[a.len()+i] == x);
    } else if (a+b).contains(x) {
        let i = choose|i: int| 0 <= i < (a+b).len() && (a+b)[i] == x;
        if i < a.len() { assert(a[i] == x); } else { assert(b[i-a.len()] == x); }
    }
}

proof fn term_type_support(t: Term, n: Name)
    requires has_tyvar(n,t)
    ensures term_type_vars(t).contains(n)
    decreases t
{
    match t {
        Term::Free(_,a) | Term::Const(_,a) => type_support(a,n),
        Term::Lam(a,b) => {
            if ty_has_var(n,a) { type_support(a,n); } else { term_type_support(*b,n); }
            joined_member(type_vars(a),term_type_vars(*b),n);
        }
        Term::App(f,x) => {
            if has_tyvar(n,*f) { term_type_support(*f,n); } else { term_type_support(*x,n); }
            joined_member(term_type_vars(*f),term_type_vars(*x),n);
        }
        _ => {}
    }
}

proof fn agree_types(s: spec_fn(Name) -> Ty, r: spec_fn(Name) -> Ty, t: Term)
    requires forall|n: Name| #[trigger] has_tyvar(n,t) ==> s(n) == r(n)
    ensures subst_tys(s,t) == subst_tys(r,t)
    decreases t
{
    match t {
        Term::Free(_,a) | Term::Const(_,a) | Term::Lam(a,_) => {
            assert forall|n: Name| #[trigger] ty_has_var(n,a) implies s(n) == r(n) by { assert(has_tyvar(n,t)); }
            agree_ty(s,r,a);
            if let Term::Lam(_,b) = t {
                assert forall|n: Name| #[trigger] has_tyvar(n,*b) implies s(n) == r(n) by { assert(has_tyvar(n,t)); }
                agree_types(s,r,*b);
            }
        }
        Term::App(f,x) => {
            assert forall|n: Name| #[trigger] has_tyvar(n,*f) implies s(n) == r(n) by { assert(has_tyvar(n,t)); }
            assert forall|n: Name| #[trigger] has_tyvar(n,*x) implies s(n) == r(n) by { assert(has_tyvar(n,t)); }
            agree_types(s,r,*f); agree_types(s,r,*x);
        }
        _ => {}
    }
}

proof fn type_image(ts: Seq<Tm>, i: int, s: spec_fn(Name) -> Ty)
    requires 0 <= i < ts.len()
    ensures ({
        let vars = ts.flat_map(|t: Tm| term_type_vars(nameless(t)));
        let th = type_pairs(vars,s);
        inst_top(th,ts[i]) is Ok
            && nameless(inst_top(th,ts[i])->Ok_0) == subst_tys(s,nameless(ts[i]))
    })
{
    let parts = ts.map_values(|t: Tm| term_type_vars(nameless(t)));
    let vars = parts.flatten();
    let th = type_pairs(vars,s);
    let t = nameless(ts[i]);
    assert forall|n: Name| #[trigger] has_tyvar(n,t) implies as_tyfun(th)(n) == s(n) by {
        term_type_support(t,n);
        flat_member(parts,i,n);
        lookup_type_pair(vars,s,n);
    }
    agree_types(as_tyfun(th),s,t);
    inst_total(th,ts[i]);
    inst_same(size(ts[i]),seq![],th,ts[i]);
}

pub open spec fn spelled_sequent(h:Set<Term>,c:Term) -> bool {
    spell_term(c) && forall|p:Term| #[trigger] h.contains(p) ==> spell_term(p)
}

pub open spec fn spelled_tyfun(s:spec_fn(Name)->Ty) -> bool {
    forall|n:Name| spellable(n) ==> spell_type(#[trigger] s(n))
}

pub open spec fn spelled_subst(T:Theory,s:spec_fn(Name,Ty)->Term) -> bool {
    forall|n:Name,y:Ty| spellable(n) && spell_type(y) && is_type(T,y) ==> spell_term(#[trigger] s(n,y))
}

proof fn spelled_types(t:Ty,n:Name)
    requires spell_type(t), type_vars(t).contains(n)
    ensures spellable(n)
    decreases t
{
    if let Ty::App(_,args)=t {
        let p=child_vars(t,args);
        let i=owner(p,n);
        spelled_types(args[i],n);
    } else {
        assert(type_vars(t)[0]==t->Var_0);
    }
}

proof fn spelled_term_types(t:Term,n:Name)
    requires spell_term(t), term_type_vars(t).contains(n)
    ensures spellable(n)
    decreases t
{
    match t {
        Term::Free(_,a) | Term::Const(_,a) => spelled_types(a,n),
        Term::App(f,x) => {
            joined_member(term_type_vars(*f),term_type_vars(*x),n);
            if term_type_vars(*f).contains(n) { spelled_term_types(*f,n); } else { spelled_term_types(*x,n); }
        }
        Term::Lam(a,b) => {
            joined_member(type_vars(a),term_type_vars(*b),n);
            if type_vars(a).contains(n) { spelled_types(a,n); } else { spelled_term_types(*b,n); }
        }
        _ => {}
    }
}

proof fn spelled_free(t:Term,n:Name,y:Ty)
    requires spell_term(t), is_free(n,y,t)
    ensures spellable(n), spell_type(y)
    decreases t
{
    match t {
        Term::App(f,x) => { if is_free(n,y,*f) { spelled_free(*f,n,y); } else { spelled_free(*x,n,y); } }
        Term::Lam(_,b) => spelled_free(*b,n,y),
        _ => {}
    }
}

proof fn spelled_entry(a:Thm,i:int)
    requires spelled_sequent(hyps(a),nameless(a.c)), 0<=i<=a.hyps.len()
    ensures spell_term(nameless(a.hyps.push(a.c)[i]))
{
    if i<a.hyps.len() {
        hs_in(a.hyps,nameless(a.hyps[i]));
        assert(hyps(a).contains(nameless(a.hyps[i])));
    }
}

/// Every HOL type substitution has a finite kernel instance on this sequent.
pub proof fn finite_inst_type(T: Theory, a: Thm, s: spec_fn(Name) -> Ty) -> (w: (TySubst,Thm))
    requires good_types(T,s)
    ensures inst_type_result(w.0,a,w.1),
        forall|i: int| 0 <= i < w.0.len() ==> is_type(T,(#[trigger] w.0[i]).0),
        hyps(w.1) == hyps(a).map(|t: Term| subst_tys(s,t)),
        nameless(w.1.c) == subst_tys(s,nameless(a.c)),
        spelled_sequent(hyps(a),nameless(a.c)) && spelled_tyfun(s) ==> (forall|j:int| 0<=j<w.0.len()
            ==> spell_type((#[trigger] w.0[j]).0) && spellable(w.0[j].1))
{
    let ts = a.hyps.push(a.c);
    let vars = ts.flat_map(|t: Tm| term_type_vars(nameless(t)));
    let th = type_pairs(vars,s);
    assert forall|i: int| 0 <= i < th.len() implies is_type(T,(#[trigger] th[i]).0) by { assert(is_type(T,s(vars[i]))); }
    if spelled_sequent(hyps(a),nameless(a.c)) && spelled_tyfun(s) {
        let parts=ts.map_values(|t:Tm| term_type_vars(nameless(t)));
        assert forall|j:int| 0<=j<th.len() implies spell_type((#[trigger] th[j]).0) && spellable(th[j].1) by {
            let n=vars[j]; let i=owner(parts,n);
            spelled_entry(a,i);
            spelled_term_types(nameless(ts[i]),n);
            assert(spell_type(s(n)));
        }
    }
    let m = a.hyps.map_values(|h: Tm| inst_top(th,h)->Ok_0);
    assert forall|i: int| 0 <= i < a.hyps.len() implies inst_top(th,#[trigger] a.hyps[i]) is Ok
        && nameless(m[i]) == subst_tys(s,nameless(a.hyps[i])) by { type_image(ts,i,s); }
    type_image(ts,a.hyps.len() as int,s);
    let r = Thm { c: inst_top(th,a.c)->Ok_0, hyps: term_image(a.hyps,m) };
    image_same(a.hyps,m);
    hs_map(a.hyps,m,|t: Term| subst_tys(s,t));
    (th,r)
}


/// The free variable occurrences in a nameless term.
spec fn free_vars(t: Term) -> Seq<(Name,Ty)>
    decreases t
{
    match t {
        Term::Free(n,y) => seq![(n,y)],
        Term::App(f,x) => free_vars(*f) + free_vars(*x),
        Term::Lam(_,b) => free_vars(*b),
        _ => seq![],
    }
}

proof fn free_support(t: Term, n: Name, y: Ty)
    ensures free_vars(t).contains((n,y)) <==> is_free(n,y,t)
    decreases t
{
    match t {
        Term::Free(m,b) => { assert(free_vars(t)[0] == (m,b)); }
        Term::App(f,x) => {
            free_support(*f,n,y); free_support(*x,n,y);
            joined_member(free_vars(*f),free_vars(*x),(n,y));
        }
        Term::Lam(_,b) => free_support(*b,n,y),
        _ => {}
    }
}

proof fn free_type(T: Theory, e: Seq<Ty>, t: Term, n: Name, y: Ty)
    requires typing(T,e,t) is Some, is_free(n,y,t)
    ensures is_type(T,y)
    decreases t
{
    match t {
        Term::App(f,x) => {
            if is_free(n,y,*f) { free_type(T,e,*f,n,y); } else { free_type(T,e,*x,n,y); }
        }
        Term::Lam(a,b) => free_type(T,e.push(a),*b,n,y),
        _ => {}
    }
}

proof fn owner<A>(parts: Seq<Seq<A>>, x: A) -> (i: int)
    requires parts.flatten().contains(x)
    ensures 0 <= i < parts.len(), parts[i].contains(x)
    decreases parts.len()
{
    if parts[0].contains(x) { 0 } else {
        let rest = parts.drop_first();
        joined_member(parts[0],rest.flatten(),x);
        let i = owner(rest,x);
        assert(rest[i] == parts[i+1]);
        i+1
    }
}

proof fn agree_terms(s: spec_fn(Name,Ty) -> Term, r: spec_fn(Name,Ty) -> Term, t: Term)
    requires forall|n: Name,y: Ty| #[trigger] is_free(n,y,t) ==> s(n,y) == r(n,y)
    ensures subst(s,t) == subst(r,t)
    decreases t
{
    match t {
        Term::Free(n,y) => { assert(is_free(n,y,t)); }
        Term::App(f,x) => {
            assert forall|n: Name,y: Ty| #[trigger] is_free(n,y,*f) implies s(n,y) == r(n,y) by { assert(is_free(n,y,t)); }
            assert forall|n: Name,y: Ty| #[trigger] is_free(n,y,*x) implies s(n,y) == r(n,y) by { assert(is_free(n,y,t)); }
            agree_terms(s,r,*f); agree_terms(s,r,*x);
        }
        Term::Lam(_,b) => {
            assert forall|n: Name,y: Ty| #[trigger] is_free(n,y,*b) implies s(n,y) == r(n,y) by { assert(is_free(n,y,t)); }
            agree_terms(s,r,*b);
        }
        _ => {}
    }
}

spec fn represent(p: Term) -> Tm {
    choose|t: Tm| nameless(t) == p && (spell_term(p) ==> spell_named(t))
}

spec fn term_pairs(vars: Seq<(Name,Ty)>, s: spec_fn(Name,Ty) -> Term) -> Subst {
    vars.map_values(|v: (Name,Ty)| (represent(s(v.0,v.1)),Tm::Var(v.0,v.1)))
}

proof fn lookup_term_pair(vars: Seq<(Name,Ty)>, s: spec_fn(Name,Ty) -> Term, n: Name, y: Ty)
    requires vars.contains((n,y))
    ensures lookup(term_pairs(vars,s),Tm::Var(n,y)) == represent(s(n,y))
    decreases vars.len()
{
    if vars[0] != (n,y) {
        let i = choose|i: int| 0 <= i < vars.len() && vars[i] == (n,y);
        assert(vars.skip(1)[i-1] == (n,y));
        assert(term_pairs(vars,s).skip(1) =~= term_pairs(vars.skip(1),s));
        lookup_term_pair(vars.skip(1),s,n,y);
    }
}

proof fn represents(T: Theory, p: Term, y: Ty)
    requires has_type(T,p,y)
    ensures nameless(represent(p)) == p, fine(T,represent(p)), type_of(represent(p)) == y,
        spell_term(p) ==> spell_named(represent(p))
{
    let witness = crate::trace::completeness::named_term(T,p);
    assert(exists|t: Tm| nameless(t) == p && (spell_term(p) ==> spell_named(t)));
    type_same(T,represent(p));
}

proof fn term_image_at(T: Theory, ts: Seq<Tm>, i: int, s: spec_fn(Name,Ty) -> Term)
    requires 0 <= i < ts.len(), fine(T,ts[i]), good_terms(T,s)
    ensures ({
        let vars = ts.flat_map(|t: Tm| free_vars(nameless(t)));
        nameless(vsubst(term_pairs(vars,s),ts[i])) == subst(s,nameless(ts[i]))
    })
{
    let parts = ts.map_values(|t: Tm| free_vars(nameless(t)));
    let vars = parts.flatten();
    let th = term_pairs(vars,s);
    let t = nameless(ts[i]);
    assert forall|n: Name, y: Ty| #[trigger] is_free(n,y,t) implies as_fun(th)(n,y) == s(n,y) by {
        free_support(t,n,y);
        flat_member(parts,i,(n,y));
        lookup_term_pair(vars,s,n,y);
        free_type(T,seq![],t,n,y);
        represents(T,s(n,y),y);
    }
    vsubst_same(th,ts[i]);
    agree_terms(as_fun(th),s,t);
}

/// Every HOL term substitution has a finite kernel instance on this sequent.
pub proof fn finite_inst(T: Theory, a: Thm, s: spec_fn(Name,Ty) -> Term) -> (w: (Subst,Thm))
    requires good_terms(T,s), fine(T,a.c),
        forall|i: int| 0 <= i < a.hyps.len() ==> fine(T,#[trigger] a.hyps[i])
    ensures inst_result(w.0,a,w.1),
        forall|i: int| 0 <= i < w.0.len() ==> fine(T,(#[trigger] w.0[i]).0) && fine(T,w.0[i].1),
        hyps(w.1) == hyps(a).map(|t: Term| subst(s,t)),
        nameless(w.1.c) == subst(s,nameless(a.c)),
        spelled_sequent(hyps(a),nameless(a.c)) && spelled_subst(T,s) ==> (forall|j:int| 0<=j<w.0.len()
            ==> spell_named((#[trigger] w.0[j]).0) && spell_named(w.0[j].1))
{
    let ts = a.hyps.push(a.c);
    let parts = ts.map_values(|t: Tm| free_vars(nameless(t)));
    let vars = parts.flatten();
    let th = term_pairs(vars,s);
    assert forall|j: int| 0 <= j < th.len() implies
        fine(T,(#[trigger] th[j]).0) && fine(T,th[j].1) && th[j].1 is Var
            && type_of(th[j].0) == th[j].1->Var_1 by {
        let (n,y) = vars[j];
        let i = owner(parts,(n,y));
        assert(fine(T,ts[i])) by { if i < a.hyps.len() { assert(fine(T,a.hyps[i])); } }
        free_support(nameless(ts[i]),n,y);
        free_type(T,seq![],nameless(ts[i]),n,y);
        represents(T,s(n,y),y);
    }
    if spelled_sequent(hyps(a),nameless(a.c)) && spelled_subst(T,s) {
        assert forall|j:int| 0<=j<th.len() implies spell_named((#[trigger] th[j]).0) && spell_named(th[j].1) by {
            let (n,y)=vars[j]; let i=owner(parts,(n,y));
            spelled_entry(a,i);
            free_support(nameless(ts[i]),n,y);
            spelled_free(nameless(ts[i]),n,y);
            assert(fine(T,ts[i])) by { if i<a.hyps.len() { assert(fine(T,a.hyps[i])); } }
            free_type(T,seq![],nameless(ts[i]),n,y);
            assert(spell_term(s(n,y)));
            represents(T,s(n,y),y);
        }
    }
    let m = a.hyps.map_values(|h: Tm| vsubst(th,h));
    assert forall|i: int| 0 <= i < a.hyps.len() implies nameless(#[trigger] m[i]) == subst(s,nameless(a.hyps[i])) by {
        term_image_at(T,ts,i,s);
    }
    term_image_at(T,ts,a.hyps.len() as int,s);
    let r = Thm { c: vsubst(th,a.c), hyps: term_image(a.hyps,m) };
    image_same(a.hyps,m);
    hs_map(a.hyps,m,|t: Term| subst(s,t));
    (th,r)
}


/// Emit each variable and its replacement, recording their absolute indices.
proof fn emit_term_pairs(p: Trace, T: Theory, th: Subst, n: nat) -> (out: (Trace,Seq<(nat,nat)>))
    requires replay(p) is Some, signature(replay(p)->Some_0,T), sane(T), n <= th.len(),
        forall|j: int| 0 <= j < th.len() ==> fine(T,(#[trigger] th[j]).0) && fine(T,th[j].1)
    ensures grew(p,out.0), (forall|j:int| 0<=j<th.len() ==> spell_named((#[trigger] th[j]).0) && spell_named(th[j].1)) ==> written(p,out.0),
        out.1.len() == n, ({
        let xs = replay(out.0)->Some_0.tms;
        forall|j: int| 0 <= j < n ==> (#[trigger] out.1[j]).0 < xs.len() && out.1[j].1 < xs.len()
            && xs[out.1[j].0 as int] == th[j].1 && xs[out.1[j].1 as int] == th[j].0
    })
    decreases n
{
    if n == 0 { return (p,seq![]); }
    let (a,ids) = emit_term_pairs(p,T,th,(n-1) as nat);
    let b = append_named(a,T,th[n-1].1);
    let q = append_named(b,T,th[n-1].0);
    let bs = replay(b)->Some_0.tms;
    let xs = replay(q)->Some_0.tms;
    let id = ((bs.len()-1) as nat,(xs.len()-1) as nat);
    let result = ids.push(id);
    grew_trans(a,b,q);
    grew_trans(p,a,q);
    assert forall|j: int| 0 <= j < n implies (#[trigger] result[j]).0 < xs.len()
        && result[j].1 < xs.len() && xs[result[j].0 as int] == th[j].1
        && xs[result[j].1 as int] == th[j].0 by {
        if j < n-1 { assert(ids[j].0 < replay(a)->Some_0.tms.len()); }
    }
    if (forall|j:int| 0<=j<th.len() ==> spell_named((#[trigger] th[j]).0) && spell_named(th[j].1)) {
        written_trans(a,b,q); written_trans(p,a,q);
    }
    (q,result)
}

/// Emit each variable and its replacement, recording their absolute indices.
proof fn emit_type_pairs(p: Trace, T: Theory, th: TySubst, n: nat) -> (out: (Trace,Seq<(nat,nat)>))
    requires replay(p) is Some, signature(replay(p)->Some_0,T), sane(T), n <= th.len(),
        forall|j: int| 0 <= j < th.len() ==> is_type(T,(#[trigger] th[j]).0)
    ensures grew(p,out.0), (forall|j:int| 0<=j<th.len() ==> spell_type((#[trigger] th[j]).0) && spellable(th[j].1)) ==> written(p,out.0),
        out.1.len() == n, ({
        let xs = replay(out.0)->Some_0.tys;
        forall|j: int| 0 <= j < n ==> (#[trigger] out.1[j]).0 < xs.len() && out.1[j].1 < xs.len()
            && xs[out.1[j].0 as int] == Ty::Var(th[j].1) && xs[out.1[j].1 as int] == th[j].0
    })
    decreases n
{
    hide(replay);
    if n == 0 { return (p,seq![]); }
    let (a,ids) = emit_type_pairs(p,T,th,(n-1) as nat);
    let b = append_type(a,T,Ty::Var(th[n-1].1));
    let q = append_type(b,T,th[n-1].0);
    let bs = replay(b)->Some_0.tys;
    let xs = replay(q)->Some_0.tys;
    let id = ((bs.len()-1) as nat,(xs.len()-1) as nat);
    let result = ids.push(id);
    grew_trans(a,b,q);
    grew_trans(p,a,q);
    assert forall|j: int| 0 <= j < n implies (#[trigger] result[j]).0 < xs.len()
        && result[j].1 < xs.len() && xs[result[j].0 as int] == Ty::Var(th[j].1)
        && xs[result[j].1 as int] == th[j].0 by {
        if j < n-1 { assert(ids[j].0 < replay(a)->Some_0.tys.len()); }
    }
    if (forall|j:int| 0<=j<th.len() ==> spell_type((#[trigger] th[j]).0) && spellable(th[j].1)) {
        written_trans(a,b,q); written_trans(p,a,q);
    }
    (q,result)
}

pub proof fn from_inst(ds: Seq<Decl>, p: Trace, i: nat, h: Set<Term>, c: Term, sub: spec_fn(Name,Ty) -> Term)
    -> (w: Certificate)
    requires presents(ds,p), statement(replay(p)->Some_0,i,h,c), good_terms(theory_of(ds),sub)
    ensures witness(ds,p,w,h.map(|t: Term| subst(sub,t)),subst(sub,c)),
        spelled_sequent(h,c) && spelled_subst(theory_of(ds),sub) ==> written(p,w.trace)
{
    let s = replay(p)->Some_0;
    let a = s.ths[i as int];
    let T = theory_of(ds);
    crate::trace::sound::legal_sane(ds);
    assert(proved(T,a));
    provable_is_typed(T,h,c);
    assert forall|j: int| 0 <= j < a.hyps.len() implies fine(T, #[trigger] a.hyps[j]) by {
        hs_in(a.hyps,nameless(a.hyps[j]));
        assert(h.contains(nameless(a.hyps[j])));
    }
    let (th,r) = finite_inst(T,a,sub);
    let (q,ids) = emit_term_pairs(p,T,th,th.len());
    let ts = replay(q)->Some_0.tms;
    assert(ids.map_values(|v: (nat,nat)| (ts[v.1 as int],ts[v.0 as int])) =~= th);
    after_syntax(ds,p,q);
    image_order(a.hyps,a.hyps.map_values(|t: Tm| vsubst(th,t)));
    let w = apply_inference(ds,q,Line::Inst(i,ids),r);
    if written(p,q) { written_trans(p,q,w.trace); }
    after_premise(ds,p,q,w,hyps(r),nameless(r.c));
    w
}

pub proof fn from_inst_type(ds: Seq<Decl>, p: Trace, i: nat, h: Set<Term>, c: Term, sub: spec_fn(Name) -> Ty)
    -> (w: Certificate)
    requires presents(ds,p), statement(replay(p)->Some_0,i,h,c), good_types(theory_of(ds),sub)
    ensures witness(ds,p,w,h.map(|t: Term| subst_tys(sub,t)),subst_tys(sub,c)),
        spelled_sequent(h,c) && spelled_tyfun(sub) ==> written(p,w.trace)
{
    let a = replay(p)->Some_0.ths[i as int];
    let T = theory_of(ds);
    crate::trace::sound::legal_sane(ds);
    let (th,r) = finite_inst_type(T,a,sub);
    let (q,ids) = emit_type_pairs(p,T,th,th.len());
    let ts = replay(q)->Some_0.tys;
    assert(ids.map_values(|v: (nat,nat)| (ts[v.1 as int],ts[v.0 as int]->Var_0)) =~= th);
    assert forall|j:int| 0 <= j < ids.len() implies (#[trigger] ids[j]).0 < ts.len() && ids[j].1 < ts.len()
        && ts[ids[j].0 as int] is Var by { assert(ts[ids[j].0 as int] == Ty::Var(th[j].1)); }
    after_syntax(ds,p,q);
    image_order(a.hyps,a.hyps.map_values(|t: Tm| inst_top(th,t)->Ok_0));
    let w = apply_inference(ds,q,Line::InstType(i,ids),r);
    if written(p,q) { written_trans(p,q,w.trace); }
    after_premise(ds,p,q,w,hyps(r),nameless(r.c));
    w
}

}
