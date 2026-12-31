//! Completeness for decoded traces: every derivable sequent has a trace that proves
//! it. This file builds the lines for types, terms and declarations.
//! `derivations.rs` builds those for the proof. The main results are
//! `decoded_complete` and, for names that a file can contain,
//! `spelled_complete`.
use crate::trace::*;
use crate::hol::*;
use crate::hol::Theory;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::trace::refine::*;
use crate::v1::spelling::*;
use crate::trace::derivations::*;
use crate::trace::sound::*;
use crate::trace::hol_facts::*;
use vstd::prelude::*;

verus! {

/// Give successive binders distinct printable names longer than every free name.
spec fn fresh_length(p: Term) -> nat
    decreases p
{
    match p {
        Term::Free(n, _) => n.len() + 1,
        Term::Lam(_, b) => fresh_length(*b),
        Term::App(f, x) => if fresh_length(*f) >= fresh_length(*x) { fresh_length(*f) } else { fresh_length(*x) },
        _ => 1,
    }
}

proof fn positive_length(p:Term)
    ensures fresh_length(p)>0
    decreases p
{
    match p {
        Term::App(f,x) => { positive_length(*f); positive_length(*x); }
        Term::Lam(_,b) => positive_length(*b),
        _ => {}
    }
}

spec fn binder(length: nat) -> Name { Seq::new(length, |_: int| b'x') }

/// Open the outer binders in env, leaving the innermost k binders in place.
spec fn opened(p: Term, env: Seq<Ty>, base_len: nat, k: nat) -> Term
    decreases p
{
    match p {
        Term::Bound(i) if k <= i < k + env.len() => {
            let j = (env.len() + k - 1 - i) as nat;
            Term::Free(binder(base_len + j), env[j as int])
        },
        Term::App(f, x) => app(opened(*f, env, base_len, k), opened(*x, env, base_len, k)),
        Term::Lam(a, b) => Term::Lam(a, Box::new(opened(*b, env, base_len, k + 1))),
        _ => p,
    }
}

proof fn close_last(p: Term, env: Seq<Ty>, a: Ty, base_len: nat, k: nat)
    requires fresh_length(p) <= base_len
    ensures bind(opened(p, env.push(a), base_len, k), k, binder(base_len + env.len()), a)
        == opened(p, env, base_len, k + 1)
    decreases p
{
    match p {
        Term::Free(n, _) => { assert(n.len() < binder(base_len + env.len()).len()); }
        Term::Bound(i) => {
            if i == k {
                assert(env.push(a)[env.len() as int] == a);
                assert(opened(p, env.push(a), base_len, k) == Term::Free(binder(base_len + env.len()), a));
            } else if k < i < k + 1 + env.len() {
                let j = (env.len() + k - i) as nat;
                assert(j < env.len());
                assert(binder(base_len + j).len() < binder(base_len + env.len()).len());
                assert(env.push(a)[j as int] == env[j as int]);
            }
        }
        Term::App(f, x) => { close_last(*f, env, a, base_len, k); close_last(*x, env, a, base_len, k); }
        Term::Lam(_, b) => close_last(*b, env, a, base_len, k + 1),
        _ => {}
    }
}

proof fn opened_empty(p: Term, base_len: nat, k: nat)
    ensures opened(p, seq![], base_len, k) == p
    decreases p
{
    match p {
        Term::App(f, x) => { opened_empty(*f, base_len, k); opened_empty(*x, base_len, k); }
        Term::Lam(_, b) => opened_empty(*b, base_len, k + 1),
        _ => {}
    }
}

proof fn name_under(T: Theory, p: Term, env: Seq<Ty>, base_len: nat) -> (t: Tm)
    requires typing(T, env, p) is Some, fresh_length(p) <= base_len
    ensures nameless(t) == opened(p, env, base_len, 0),
        base_len>0 && spell_term(p) && (forall|i:int| 0<=i<env.len() ==> spell_type(#[trigger] env[i]))
            ==> spell_named(t)
    decreases p
{
    match p {
        Term::Free(n, a) => Tm::Var(n, a),
        Term::Const(n, a) => Tm::Const(n, a),
        Term::Bound(i) => {
            let j = (env.len() - 1 - i) as nat;
            Tm::Var(binder(base_len + j), env[j as int])
        },
        Term::App(f, x) => {
            let l = name_under(T, *f, env, base_len);
            let r = name_under(T, *x, env, base_len);
            comb(l, r)
        },
        Term::Lam(a, b) => {
            if spell_term(p) && (forall|i:int| 0<=i<env.len() ==> spell_type(#[trigger] env[i])) {
                assert forall|i:int| 0<=i<env.push(a).len() implies spell_type(#[trigger] env.push(a)[i]) by {
                    if i<env.len() { assert(env.push(a)[i]==env[i]); }
                }
            }
            let body = name_under(T, *b, env.push(a), base_len);
            close_last(*b, env, a, base_len, 0);
            abs(binder(base_len + env.len()), a, body)
        },
    }
}

/// Every well-typed HOL term has a named representative.
pub proof fn named_term(T: Theory, p: Term) -> (t: Tm)
    requires typing(T, seq![], p) is Some
    ensures nameless(t) == p, fine(T, t), spell_term(p) ==> spell_named(t)
{
    let n = fresh_length(p); positive_length(p);
    opened_empty(p, n, 0);
    name_under(T, p, seq![], n)
}

/// Constructing syntax can append types and terms, preserving all other tables.
pub open spec fn syntax_only(s: St, t: St) -> bool {
    &&& s.tys.is_prefix_of(t.tys)
    &&& s.tms.is_prefix_of(t.tms)
    &&& t == (St { tys: t.tys, tms: t.tms, ..s })
}

proof fn prefix_trans<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires a.is_prefix_of(b), b.is_prefix_of(c)
    ensures a.is_prefix_of(c)
{
    assert(a =~= c.take(a.len() as int));
}

pub proof fn syntax_trans(s: St, t: St, u: St)
    requires syntax_only(s, t), syntax_only(t, u)
    ensures syntax_only(s, u)
{
    prefix_trans(s.tys, t.tys, u.tys);
    prefix_trans(s.tms, t.tms, u.tms);
}

pub open spec fn signature(s: St, T: Theory) -> bool {
    s.tycons == T.tys && s.consts == T.consts
}

/// Each axiom of the declaration sequence is already available for proof steps.
pub open spec fn presents(ds: Seq<Decl>, p: Trace) -> bool {
    &&& replay(p) is Some
    &&& good(replay(p)->Some_0, ds)
    &&& uniq(replay(p)->Some_0)
    &&& forall|c: Term| #[trigger] theory_of(ds).axioms.contains(c) ==> available(replay(p)->Some_0, c)
}

pub open spec fn available(s: St, c: Term) -> bool {
    exists|i: int| 0 <= i < s.ths.len() && (#[trigger] s.ths[i]).hyps.len() == 0 && nameless(s.ths[i].c) == c
}

proof fn same_type(T: Theory, U: Theory, a: Ty)
    requires T.tys == U.tys
    ensures is_type(T, a) == is_type(U, a)
    decreases a
{
    if let Ty::App(_, l) = a {
        assert forall|i: int| 0 <= i < l.len() implies is_type(T, #[trigger] l[i]) == is_type(U, l[i])
            by { same_type(T, U, l[i]); }
    }
}

proof fn same_typing(T: Theory, U: Theory, p: Term, env: Seq<Ty>)
    requires T.tys == U.tys, T.consts == U.consts
    ensures typing(T, env, p) == typing(U, env, p)
    decreases p
{
    match p {
        Term::Free(_, a) | Term::Const(_, a) => same_type(T, U, a),
        Term::App(f, x) => { same_typing(T,U,*f,env); same_typing(T,U,*x,env); }
        Term::Lam(a, b) => { same_type(T,U,a); same_typing(T,U,*b,env.push(a)); }
        Term::Bound(_) => {}
    }
}

pub open spec fn grew(p: Trace, q: Trace) -> bool {
    p.is_prefix_of(q) && replay(q) is Some && syntax_only(replay(p)->Some_0, replay(q)->Some_0)
}

pub proof fn grew_presents(p: Trace, q: Trace, ds: Seq<Decl>)
    requires presents(ds,p), grew(p,q)
    ensures presents(ds,q)
{
    let es = crate::trace::soundness::run_good(q);
    let (T,U) = (theory_of(ds), theory_of(es));
    let s = replay(q)->Some_0;
    assert forall|i:int| 0<=i<s.tys.len() implies is_type(T, #[trigger] s.tys[i]) by { same_type(T,U,s.tys[i]); }
    assert forall|i:int| 0<=i<s.tms.len() implies fine(T, #[trigger] s.tms[i]) by { same_typing(T,U,nameless(s.tms[i]),seq![]); }
    assert(crate::trace::sound::listed(s,ds)) by {
        let old = replay(p)->Some_0;
        assert forall|d:Decl| #[trigger] ds.contains(d) implies crate::trace::sound::shown(s,d) by {
            assert(crate::trace::sound::shown(old,d)); match d { _ => {} }
        }
    }
}

pub proof fn grew_trans(p: Trace, q: Trace, r: Trace)
    requires grew(p, q), grew(q, r)
    ensures grew(p, r), written(p,q) && written(q,r) ==> written(p,r)
{
    if written(p,q) && written(q,r) { written_trans(p,q,r); }
    prefix_trans(p, q, r);
    syntax_trans(replay(p)->Some_0, replay(q)->Some_0, replay(r)->Some_0);
}

/// The ordinary records for a type, with its arguments numbered in postorder.
pub open spec fn type_trace(p: Trace, a: Ty) -> Trace
    decreases a, 1nat, 0nat
{
    match a {
        Ty::Var(n) => p.push(Line::TyVar(n)),
        Ty::App(n, args) => {
            let (q, ids) = type_arg_trace(p, a, args.len());
            q.push(Line::TyApp(n, ids))
        },
    }
}

pub open spec fn type_arg_trace(p: Trace, a: Ty, num: nat) -> (Trace, Seq<nat>)
    decreases a, 0nat, num when a is App && num <= a->App_1.len()
{
    if num == 0 { (p, seq![]) } else {
        let (r, ids) = type_arg_trace(p, a, (num - 1) as nat);
        let q = type_trace(r, a->App_1[num - 1]);
        (q, ids.push((replay(q)->Some_0.tys.len() - 1) as nat))
    }
}

/// Append a representation of a well-formed type to the type table.
pub proof fn append_type(p: Trace, T: Theory, a: Ty) -> (q: Trace)
    requires replay(p) is Some, signature(replay(p)->Some_0, T), is_type(T, a)
    ensures q == type_trace(p, a), grew(p, q), replay(q)->Some_0.tys.last() == a, replay(q)->Some_0.tys.len() > 0,
        spell_type(a) ==> written(p,q)
    decreases a, 1nat, 0nat
{
    let s = replay(p)->Some_0;
    match a {
        Ty::Var(n) => {
            if spellable(n) { written_push(p,Line::TyVar(n)); }
            let q = p.push(Line::TyVar(n));
            assert(q.drop_last() =~= p);
            q
        },
        Ty::App(n, args) => {
            let (r, indices) = type_args(p, T, a, args.len());
            let u = replay(r)->Some_0;
            if spellable(n) { written_push(r,Line::TyApp(n,indices)); }
            let q = r.push(Line::TyApp(n, indices));
            assert(indices.map_values(|i: nat| u.tys[i as int]) =~= args);
            assert(q.drop_last() =~= r);
            assert(grew(r, q));
            grew_trans(p, r, q);
            q
        },
    }
}

proof fn type_args(p: Trace, T: Theory, a: Ty, num: nat) -> (out: (Trace, Seq<nat>))
    requires replay(p) is Some, signature(replay(p)->Some_0, T), is_type(T, a),
        a is App, num <= a->App_1.len()
    ensures out == type_arg_trace(p, a, num), grew(p, out.0), out.1.len() == num, spell_type(a) ==> written(p,out.0),
        forall|i: int| 0 <= i < num ==> (#[trigger] out.1[i]) < replay(out.0)->Some_0.tys.len()
            && replay(out.0)->Some_0.tys[out.1[i] as int] == a->App_1[i]
    decreases a, 0nat, num
{
    if num == 0 { (p, seq![]) } else {
        let (r, ids) = type_args(p, T, a, (num - 1) as nat);
        if spell_type(a) { assert(spell_type(a->App_1[num-1])); }
        let q = append_type(r, T, a->App_1[num - 1]);
        let u = replay(q)->Some_0;
        let indices = ids.push((u.tys.len() - 1) as nat);
        grew_trans(p, r, q);
        assert forall|i: int| 0 <= i < num implies (#[trigger] indices[i]) < u.tys.len()
            && u.tys[indices[i] as int] == a->App_1[i] by {
            if i < num - 1 { assert(ids[i] < replay(r)->Some_0.tys.len()); }
        }
        (q, indices)
    }
}

proof fn term_line(p: Trace, l: Line, t: Tm) -> (q: Trace)
    requires replay(p) is Some,
        crate::trace::step(replay(p)->Some_0, l) == Some(crate::trace::state::add_tm(replay(p)->Some_0, t))
    ensures grew(p, q), replay(q)->Some_0.tms.len() > 0, replay(q)->Some_0.tms.last() == t,
        writable_proof_line(l) ==> written(p,q)
{
    if writable_proof_line(l) { written_push(p,l); }
    let q = p.push(l); assert(q.drop_last() =~= p);
    q
}

proof fn var_line(p: Trace, n: Name, id: nat) -> (q: Trace)
    requires replay(p) is Some, id < replay(p)->Some_0.tys.len()
    ensures grew(p, q), replay(q)->Some_0.tms.len() > 0,
        replay(q)->Some_0.tms.last() == Tm::Var(n, replay(p)->Some_0.tys[id as int]), spellable(n) ==> written(p,q)
{
    term_line(p, Line::Var(n,id), Tm::Var(n, replay(p)->Some_0.tys[id as int]))
}

proof fn construct_atom(p: Trace, T: Theory, t: Tm) -> (q: Trace)
    requires replay(p) is Some, signature(replay(p)->Some_0,T), fine(T,t), t is Var || t is Const
    ensures grew(p,q), replay(q)->Some_0.tms.len()>0, replay(q)->Some_0.tms.last()==t,
        spell_named(t) ==> written(p,q)
{
    if spell_named(t) { type_spelling(t); }
    let a = type_of(t);
    let r = append_type(p,T,a);
    let id = (replay(r)->Some_0.tys.len()-1) as nat;
    let q = if let Tm::Const(n,_) = t {
        crate::trace::substitutions::finite_instance(T.consts[n],a);
        term_line(r,Line::Const(n,id),t)
    } else { var_line(r,t->Var_0,id) };
    grew_trans(p,r,q); q
}

proof fn construct_comb(p: Trace, T: Theory, f_id: nat, x_id: nat) -> (q: Trace)
    requires replay(p) is Some, signature(replay(p)->Some_0,T), crate::trace::hol_facts::sane(T),
        f_id < replay(p)->Some_0.tms.len(), x_id < replay(p)->Some_0.tms.len(),
        fine(T,comb(replay(p)->Some_0.tms[f_id as int],replay(p)->Some_0.tms[x_id as int]))
    ensures grew(p,q), replay(q)->Some_0.tms.len()>0,
        replay(q)->Some_0.tms.last()==comb(replay(p)->Some_0.tms[f_id as int],replay(p)->Some_0.tms[x_id as int]),
        spell_named(comb(replay(p)->Some_0.tms[f_id as int],replay(p)->Some_0.tms[x_id as int])) ==> written(p,q)
{
    let s = replay(p)->Some_0;
    let (f,x) = (s.tms[f_id as int],s.tms[x_id as int]); let t = comb(f,x);
    if spell_named(t) { type_spelling(t); }
    type_same(T,t); type_same(T,f); type_same(T,x);
    crate::trace::hol_facts::typing_ok(T,seq![],nameless(t));
    let r = append_type(p,T,type_of(t));
    let id = (replay(r)->Some_0.tys.len()-1) as nat;
    assert(replay(r)->Some_0.tms[f_id as int]==f && replay(r)->Some_0.tms[x_id as int]==x);
    let q = term_line(r,Line::Comb(id,f_id,x_id),t);
    grew_trans(p,r,q); q
}

proof fn construct_abs(p: Trace,T: Theory,v_id:nat,b_id:nat) -> (q:Trace)
    requires replay(p) is Some, signature(replay(p)->Some_0,T), crate::trace::hol_facts::sane(T),
        v_id < replay(p)->Some_0.tms.len(), b_id < replay(p)->Some_0.tms.len(),
        ({ let v = replay(p)->Some_0.tms[v_id as int]; v is Var &&
        fine(T,abs(v->Var_0,v->Var_1,replay(p)->Some_0.tms[b_id as int])) })
    ensures grew(p,q), replay(q)->Some_0.tms.len()>0,
        ({ let v = replay(p)->Some_0.tms[v_id as int];
        replay(q)->Some_0.tms.last()==abs(v->Var_0,v->Var_1,replay(p)->Some_0.tms[b_id as int]) }),
        ({ let v=replay(p)->Some_0.tms[v_id as int]; spell_named(abs(v->Var_0,v->Var_1,replay(p)->Some_0.tms[b_id as int])) ==> written(p,q) })
{
    let s = replay(p)->Some_0; let v = s.tms[v_id as int];
    let b = s.tms[b_id as int]; let t = abs(v->Var_0,v->Var_1,b);
    if spell_named(t) { type_spelling(t); }
    type_same(T,t); crate::trace::hol_facts::typing_ok(T,seq![],nameless(t));
    let r = append_type(p,T,type_of(t));
    let id = (replay(r)->Some_0.tys.len()-1) as nat;
    assert(replay(r)->Some_0.tms[v_id as int]==v && replay(r)->Some_0.tms[b_id as int]==b);
    let q = term_line(r,Line::Abs(id,v_id,b_id),t);
    grew_trans(p,r,q); q
}

/// Construct a specified representative, including its observable binder names.
pub proof fn append_named(p: Trace, T: Theory, t: Tm) -> (q: Trace)
    requires replay(p) is Some, signature(replay(p)->Some_0,T), crate::trace::hol_facts::sane(T), fine(T,t)
    ensures grew(p,q), replay(q)->Some_0.tms.len()>0, replay(q)->Some_0.tms.last()==t, spell_named(t) ==> written(p,q)
    decreases t
{
    match t {
        Tm::Comb(f,x) => {
            let l = append_named(p,T,*f);
            let i = (replay(l)->Some_0.tms.len()-1) as nat;
            let r = append_named(l,T,*x);
            let j = (replay(r)->Some_0.tms.len()-1) as nat;
            assert(replay(r)->Some_0.tms[i as int]==*f);
            let q = construct_comb(r,T,i,j);
            grew_trans(p,l,r); grew_trans(p,r,q); q
        },
        Tm::Abs(n,a,b) => {
            abs_fine(T,n,a,*b);
            let l = construct_atom(p,T,Tm::Var(n,a));
            let i = (replay(l)->Some_0.tms.len()-1) as nat;
            let r = append_named(l,T,*b);
            let j = (replay(r)->Some_0.tms.len()-1) as nat;
            assert(replay(r)->Some_0.tms[i as int]==Tm::Var(n,a));
            let q = construct_abs(r,T,i,j);
            grew_trans(p,l,r); grew_trans(p,r,q); q
        },
        _ => construct_atom(p,T,t),
    }
}

pub proof fn append_term(p: Trace, T: Theory, c: Term) -> (q: Trace)
    requires replay(p) is Some, signature(replay(p)->Some_0, T), crate::trace::hol_facts::sane(T), typing(T, seq![], c) is Some
    ensures grew(p, q), replay(q)->Some_0.tms.len() > 0, nameless(replay(q)->Some_0.tms.last()) == c,
        spell_term(c) ==> written(p,q) && spell_named(replay(q)->Some_0.tms.last())
{
    let t = named_term(T, c);
    append_named(p, T, t)
}


pub open spec fn type_names_writable(d:Decl) -> bool {
    d is Type && writable_proof_line(Line::TyDef(0,0,0,d->Type_n,d->Type_abs,d->Type_rep,d->Type_vars))
}

proof fn protected_type_names(k:nat,d:Decl)
    requires d is Type, protected_decl(k,d)
    ensures type_names_writable(d)
{
    let names=seq![d->Type_n,d->Type_abs,d->Type_rep]+d->Type_vars;
    assert forall|i:int| 0<=i<names.len() implies crate::spelling::printable_name(#[trigger] names[i]) by {
        if i<3 {
            if i==0 { assert(names[i]==d->Type_n); }
            else if i==1 { assert(names[i]==d->Type_abs); } else { assert(names[i]==d->Type_rep); }
        } else { assert(names[i]==d->Type_vars[i-3]); }
    }
}

/// A declaration adds only its own axioms to those already available.
proof fn declaration_available(p: Trace, q: Trace, ds: Seq<Decl>, d: Decl)
    requires presents(ds,p), replay(q) is Some, good(replay(q)->Some_0,ds.push(d)), uniq(replay(q)->Some_0),
        replay(p)->Some_0.ths.is_prefix_of(replay(q)->Some_0.ths),
        forall|c: Term| #[trigger] new_axiom(d,c) ==> available(replay(q)->Some_0,c)
    ensures presents(ds.push(d),q)
{
    let s = replay(p)->Some_0; let t = replay(q)->Some_0;
    assert(ds.push(d).drop_last() =~= ds);
    assert forall|c:Term| #[trigger] theory_of(ds.push(d)).axioms.contains(c) implies available(t,c) by {
        if theory_of(ds).axioms.contains(c) {
            assert(available(s,c));
            let i = choose|i:int| 0 <= i < s.ths.len() && (#[trigger] s.ths[i]).hyps.len() == 0 && nameless(s.ths[i].c)==c;
            assert(t.ths[i] == s.ths[i]);
        } else {
            match d { _ => {} }
            assert(new_axiom(d,c));
        }
    }
}

proof fn last_available(s: St)
    requires s.ths.len()>0, s.ths.last().hyps.len()==0
    ensures available(s,nameless(s.ths.last().c))
{
    assert(s.ths[s.ths.len()-1] == s.ths.last());
}

proof fn named_closed(t: Tm)
    requires crate::hol::closed(nameless(t))
    ensures crate::trace::syntax::closed(t)
{
    assert forall|v:Tm| !#[trigger] crate::trace::syntax::vfree_in(v,t) by {
        if crate::trace::syntax::vfree_in(v,t) {
            crate::trace::refine::free_is_var(v,t);
            crate::trace::refine::free_same(t,v->Var_0,v->Var_1);
            not_free_is(nameless(t),0,v->Var_0,v->Var_1);
            assert(not_free(v->Var_0,v->Var_1,nameless(t)));
        }
    }
}

proof fn axiom_line(p: Trace, ds: Seq<Decl>, c: Term) -> (q: Trace)
    requires presents(ds,p), allowed(theory_of(ds),Decl::Axiom(c))
    ensures presents(ds.push(Decl::Axiom(c)),q), replay(q)->Some_0.names==replay(p)->Some_0.names,
        p.is_prefix_of(q), spell_term(c) ==> written(p,q)
{
    use crate::trace::sound::*;
    let T = theory_of(ds); legal_sane(ds);
    let r = append_term(p,T,c);
    grew_presents(p,r,ds);
    let s = replay(r)->Some_0; let t = s.tms.last(); let i = (s.tms.len()-1) as nat;
    type_same(T,t);
    let d = Decl::Axiom(c);
    let q = r.push(Line::Axiom(i)); assert(q.drop_last() =~= r);
    record_axiom(s,ds,t); written_push(r,Line::Axiom(i));
    prefix_trans(p,r,q); if spell_term(c) { written_trans(p,r,q); }
    let u = replay(q)->Some_0;
    last_available(u);
    assert forall|a:Term| #[trigger] new_axiom(d,a) implies available(u,a) by {}
    declaration_available(r,q,ds,d);
    q
}

proof fn define_constant(p: Trace, ds: Seq<Decl>, n: Name, a: Ty, body: Term) -> (q: Trace)
    requires presents(ds,p), allowed(theory_of(ds),Decl::Const(n,a,body))
    ensures presents(ds.push(Decl::Const(n,a,body)),q), replay(q)->Some_0.names==replay(p)->Some_0.names,
        p.is_prefix_of(q), spellable(n) && spell_type(a) && spell_term(body) ==> written(p,q)
{
    use crate::trace::syntax::{mk_eq,eq_l,eq_r,tm_has_tyvar};
    use crate::trace::hol_facts::{eq_typing,typing_ok};
    use crate::trace::refine::{mk_eq_is,tyvar_same};
    use crate::trace::sound::*;
    let T = theory_of(ds); legal_sane(ds);
    let d = Decl::Const(n,a,body);
    let t = named_term(T,body); type_same(T,t); named_closed(t);
    typing_ok(T,seq![],body);
    let v = Tm::Var(n,a); let eqn = mk_eq(v,t); mk_eq_is(v,t);
    eq_typing(T,seq![],a,nameless(v),body);
    if spellable(n) && spell_type(a) && spell_term(body) {
        spell_fun(a,bool_ty()); spell_fun(a,fun_ty(a,bool_ty()));
        assert(spell_named(eqn)) by { reveal_with_fuel(spell_named,4); }
    }
    let r = append_named(p,T,eqn); grew_presents(p,r,ds);
    let s = replay(r)->Some_0; let i = (s.tms.len()-1) as nat;
    assert forall|v:Name| #[trigger] tm_has_tyvar(v,t) implies ty_has_var(v,a) by {
        tyvar_same(v,t);
    }
    let c = mk_eq(Tm::Const(n,a),t); mk_eq_is(Tm::Const(n,a),t);
    assert(eq_l(eqn)==v && eq_r(eqn)==t);
    record_definition(s,ds,n,eqn);
    let q = r.push(Line::Def(n,i)); assert(q.drop_last() =~= r);
    prefix_trans(p,r,q);
    if spellable(n) && spell_type(a) && spell_term(body) {
        written_push(r,Line::Def(n,i)); written_trans(p,r,q);
    }
    let u = replay(q)->Some_0;
    last_available(u);
    assert forall|x:Term| #[trigger] new_axiom(d,x) implies available(u,x) by {}
    declaration_available(r,q,ds,d);
    q
}


/// The first defining equation is the result of A. The second is stored with the type.
proof fn type_line(p:Trace, ds:Seq<Decl>, d:Decl, i:nat, j:nat, y:nat) -> (q:Trace)
    requires presents(ds,p), d is Type, allowed(theory_of(ds),d),
        ({ let s=replay(p)->Some_0; let th=s.ths[i as int]; let pred=s.tms[j as int];
            i<s.ths.len() && j<s.tms.len() && y<s.tys.len() && s.tys[y as int]==d->Type_a
            && th.hyps.len()==0 && th.c is Comb && *th.c->Comb_0==pred
            && type_of(*th.c->Comb_1)==d->Type_a && nameless(pred)==d->Type_p
            && crate::trace::syntax::closed(pred) && sorted_tyvars(pred,d->Type_vars) })
    ensures ({ let s=replay(p)->Some_0; let u=replay(q)->Some_0;
            let td=tydef_thms(d->Type_n,d->Type_abs,d->Type_rep,s.tms[j as int],d->Type_a,d->Type_vars);
            replay(q) is Some && good(u,ds.push(d)) && uniq(u) && u.names==s.names
            && u.tydefs==s.tydefs.push(td) && u.ths==s.ths.push(td.ath) }),
        p.is_prefix_of(q), type_names_writable(d) ==> written(p,q)
{
    let s=replay(p)->Some_0; let pred=s.tms[j as int]; let th=s.ths[i as int];
    let (n,an,rn,vars)=(d->Type_n,d->Type_abs,d->Type_rep,d->Type_vars);
    record_type_definition(s,ds,pred,th,n,an,rn,vars);
    let q=p.push(Line::TyDef(y,j,i,n,an,rn,vars)); assert(q.drop_last() =~= p);
    if type_names_writable(d) { written_push(p,Line::TyDef(y,j,i,n,an,rn,vars)); }
    q
}

proof fn type_equations(p:Trace,ds:Seq<Decl>,d:Decl,i:nat,j:nat,y:nat) -> (q:Trace)
    requires presents(ds,p), d is Type, allowed(theory_of(ds),d),
        ({ let s=replay(p)->Some_0; let th=s.ths[i as int]; let pred=s.tms[j as int];
            i<s.ths.len() && j<s.tms.len() && y<s.tys.len() && s.tys[y as int]==d->Type_a
            && th.hyps.len()==0 && th.c is Comb && *th.c->Comb_0==pred && type_of(pred)==fun_ty(d->Type_a,bool_ty())
            && type_of(*th.c->Comb_1)==d->Type_a && nameless(pred)==d->Type_p
            && crate::trace::syntax::closed(pred) && sorted_tyvars(pred,d->Type_vars) })
    ensures presents(ds.push(d),q), replay(q)->Some_0.names == replay(p)->Some_0.names,
        p.is_prefix_of(q), type_names_writable(d) ==> written(p,q)
{
    let s=replay(p)->Some_0; let pred=s.tms[j as int];
    let (a,n,an,rn,vars)=(d->Type_a,d->Type_n,d->Type_abs,d->Type_rep,d->Type_vars);
    let q1=type_line(p,ds,d,i,j,y);
    let u=replay(q1)->Some_0;
    let td=tydef_thms(n,an,rn,pred,a,vars); let k=s.tydefs.len();
    assert(u.tydefs[k as int]==td);
    let q=q1.push(Line::TyDef2(k)); assert(q.drop_last() =~= q1);
    prefix_trans(p,q1,q);
    if type_names_writable(d) { written_push(q1,Line::TyDef2(k)); written_trans(p,q1,q); }
    good_th(u,ds.push(d),td.rth);
    let z=replay(q)->Some_0;
    tydef_same(n,an,rn,pred,a,vars,theory_of(ds));
    assert(z.ths[s.ths.len() as int]==td.ath);
    assert(available(z,nameless(td.ath.c)));
    last_available(z);
    assert forall|c:Term| #[trigger] new_axiom(d,c) implies available(z,c) by {}
    assert(s.ths.is_prefix_of(z.ths)) by { assert(s.ths =~= z.ths.take(s.ths.len() as int)); }
    declaration_available(p,q,ds,d);
    q
}

/// The witness theorem is already available in the preceding theory.
proof fn define_type(p: Trace, ds: Seq<Decl>, d: Decl, i: nat) -> (q: Trace)
    requires presents(ds,p), allowed(theory_of(ds),d), d is Type,
        i < replay(p)->Some_0.ths.len(), replay(p)->Some_0.ths[i as int].hyps.len() == 0,
        nameless(replay(p)->Some_0.ths[i as int].c) matches Term::App(f,_) && *f == d->Type_p
    ensures presents(ds.push(d),q), replay(q)->Some_0.names == replay(p)->Some_0.names,
        p.is_prefix_of(q), type_names_writable(d) && spell_named(*replay(p)->Some_0.ths[i as int].c->Comb_0)
            && spell_type(d->Type_a) ==> written(p,q)
{
    let T = theory_of(ds); legal_sane(ds);
    let h = replay(p)->Some_0.ths[i as int];
    match h.c { Tm::Comb(_,_) => {}, _ => { assert(false); } }
    let pred = *h.c->Comb_0; let w = *h.c->Comb_1;
    assert(proved(T,h));
    provable_is_typed(T,hyps(h),nameless(h.c)); type_same(T,pred); type_same(T,w);
    let a = d->Type_a;
    assert(nameless(pred)==d->Type_p);
    assert(type_of(pred)==fun_ty(a,bool_ty()));
    assert(fun_ty(a,bool_ty())->App_1[0]==a);
    assert(type_of(w)==a);
    named_closed(pred); type_parameters_same(pred,d->Type_vars);
    let r = append_named(p,T,pred); let j = (replay(r)->Some_0.tms.len()-1) as nat;
    grew_presents(p,r,ds);
    typing_ok(T,seq![],nameless(w));
    let v = append_type(r,T,a); grew_presents(r,v,ds);
    let s=replay(v)->Some_0; let y=(s.tys.len()-1) as nat;
    assert(s.tms[j as int]==pred && s.ths[i as int]==h);
    let q=type_equations(v,ds,d,i,j,y);
    prefix_trans(p,r,v); prefix_trans(p,v,q);
    if type_names_writable(d) && spell_named(pred) && spell_type(a) {
        written_trans(p,r,v); written_trans(p,v,q);
    }
    q
}

/// Choose a spelling of the witness application. Its auxiliary free variables
/// need not occur in either the predicate or the theorem being requested.
proof fn type_witness(k:nat,ds:Seq<Decl>,p:Trace,pred:Term,w:Term) -> (out: Certificate)
    requires presents(ds,p), prepared(k,theory_of(ds)), protected_term(k,pred),
        proves(theory_of(ds),set![],app(pred,w))
    ensures extends(p,out.trace), presents(ds,out.trace), written(p,out.trace),
        ({ let s=replay(out.trace)->Some_0; let th=s.ths[out.theorem as int];
            out.theorem<s.ths.len() && hyps(th)==Set::<Term>::empty() && th.c is Comb
            && nameless(*th.c->Comb_0)==pred && spell_named(*th.c->Comb_0) })
{
    let T=theory_of(ds); legal_sane(ds); let c=app(pred,w); fixed_term(k,pred);
    let h=Set::<Term>::empty();
    provable_is_typed(T,h,c); rename_typing(k,T,c);
    let proof=derive_spelled(k,ds,p,h,c);
    assert(rename_hyps(k,h) =~= h);
    let t=named_term(T,rename(k,c));
    let out=select_conclusion(ds,proof.trace,proof.theorem,h,rename(k,c),t);
    match t { Tm::Comb(_,_) => {}, _ => { assert(false); } }
    trans_extends(p,proof.trace,out.trace);
    written_trans(p,proof.trace,out.trace);
    out
}

/// Realize the declarations in order. A type's nonemptiness proof uses the
/// preceding theory. Supplying a bound also requests a writable presentation.
proof fn declarations(ds:Seq<Decl>, bound:Option<nat>) -> (p:Trace)
    requires legal(ds), bound matches Some(k) ==> k>=1 && protected_decls(k,ds)
    ensures presents(ds,p), replay(p)->Some_0.names.len()==0, bound is Some ==> written(seq![],p)
    decreases ds.len()
{
    if ds.len()==0 {
        initial_sound(); assert(ds =~= seq![]);
        let p:Trace=seq![]; assert(presents(ds,p)); p
    } else {
        let es=ds.drop_last(); let d=ds.last(); let T=theory_of(es);
        assert(es.push(d) =~= ds);
        if let Some(k)=bound {
            assert(ds[ds.len()-1]==d);
            assert forall|i:int| 0<=i<es.len() implies protected_decl(k,#[trigger] es[i])
                by { assert(es[i]==ds[i]); }
        }
        let r=declarations(es,bound);
        match d {
            Decl::Axiom(c) => {
                let q=axiom_line(r,es,c);
                if let Some(k)=bound { fixed_term(k,c); written_trans(seq![],r,q); } q
            }
            Decl::Const(n,a,c) => {
                let q=define_constant(r,es,n,a,c);
                if let Some(k)=bound { fixed_type(k,a); fixed_term(k,c); written_trans(seq![],r,q); } q
            }
            Decl::Type { p:pred, .. } => {
                let w=choose|w:Term| proves(T,set![],#[trigger] app(pred,w));
                let proof=match bound {
                    Some(k) => { prepare(k,es); type_witness(k,es,r,pred,w) }
                    None => derive(es,r,set![],app(pred,w)),
                };
                let s=replay(proof.trace)->Some_0; let th=s.ths[proof.theorem as int];
                if th.hyps.len()>0 {
                    hs_in(th.hyps,nameless(th.hyps[0]));
                    assert(hyps(th).contains(nameless(th.hyps[0])));
                }
                let q=define_type(proof.trace,es,d,proof.theorem);
                if let Some(k)=bound {
                    protected_type_names(k,d); fixed_type(k,d->Type_a);
                    written_trans(seq![],r,proof.trace); written_trans(seq![],proof.trace,q);
                }
                q
            }
        }
    }
}

pub proof fn present(ds:Seq<Decl>) -> (p:Trace)
    requires legal(ds)
    ensures presents(ds,p), replay(p)->Some_0.names.len()==0
{ declarations(ds,None) }

/// A HOL derivation has a decoded trace naming its exact hypotheses and conclusion
/// under the given legal declarations.
pub proof fn decoded_complete(ds: Seq<Decl>, h: Set<Term>, c: Term, name: Name) -> (out: Trace)
    requires legal(ds), proves(theory_of(ds),h,c)
    ensures replay(out) matches Some(s) && good(s,ds) && listed(s,ds)
        && crate::trace::claims::st_claims(s).theorems.contains((name,h,c))
{
    let p = present(ds);
    let w = crate::trace::derivations::derive(ds,p,h,c);
    let s = replay(w.trace)->Some_0;
    let th = s.ths[w.theorem as int];
    let q = w.trace.push(Line::Name(name,w.theorem)); assert(q.drop_last() =~= w.trace);
    let t = replay(q)->Some_0;
    assert(!has_name(s,name));
    keep(s,ds,t);
    assert(t.names[0]==(name,th));
    q
}


/// Every derivable sequent with ordinary trace names has a writable decoded proof.
pub proof fn spelled_complete(k:nat, ds:Seq<Decl>, h:Set<Term>, c:Term, name:Name) -> (out:Trace)
    requires k>=1, protected_decls(k,ds), protected_term(k,c), spellable(name),
        forall|p:Term| #[trigger] h.contains(p) ==> protected_term(k,p),
        legal(ds), proves(theory_of(ds),h,c)
    ensures written(seq![],out), replay(out) matches Some(s) && good(s,ds) && listed(s,ds)
        && crate::trace::claims::st_claims(s).theorems.contains((name,h,c)) && has_name(s,name)
{
    let p=declarations(ds,Some(k)); prepare(k,ds);
    let w=derive_spelled(k,ds,p,h,c);
    fixed_term(k,c);
    assert forall|x:Term| #[trigger] h.contains(x) implies rename(k,x)==x by { fixed_term(k,x); }
    assert(rename_hyps(k,h) =~= h) by {
        assert forall|x:Term| #[trigger] rename_hyps(k,h).contains(x) == h.contains(x) by {
            if h.contains(x) { assert(rename(k,x)==x); }
        }
    }
    let s=replay(w.trace)->Some_0; let th=s.ths[w.theorem as int];
    let l=Line::Name(name,w.theorem);
    let q=w.trace.push(l); assert(q.drop_last() =~= w.trace);
    assert(!has_name(s,name));
    let t=replay(q)->Some_0; keep(s,ds,t);
    assert(t.names[0]==(name,th));
    written_trans(seq![],p,w.trace); written_push(w.trace,l); written_trans(seq![],w.trace,q);
    q
}

}
