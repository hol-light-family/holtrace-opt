//! The concrete tables denote the same HOL claims as the abstract replay state.
use crate::kernel::arena::*;
use crate::claims::*;
use holtrace_spec::trace::claims::*;
use holtrace_spec::hol::*;
use holtrace_spec::hol::Theory;
use crate::kernel::replay::*;
use holtrace_spec::trace::refine::*;
use crate::kernel::rules::*;
use holtrace_spec::trace::sound::*;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::state::*;
use vstd::prelude::*;
verus! {

proof fn read_ty_is(a: &Arena, i: int)
    requires a.wf(), 0 <= i < a.tv@.len()
    ensures read_ty(a, i) == a.tv@[i]
    decreases i
{
    reveal(Arena::wf_tys); reveal(Arena::wf_names);
    assert(crate::kernel::arena::ty_ok(a.nv@, a.tv@, a.tys@[i], i));
    match a.tys@[i] {
        TyNode::Var(n) => { assert(a.names@[n as int]@ == a.nv@[n as int]); }
        TyNode::App(n, l) => {
            assert(a.names@[n as int]@ == a.nv@[n as int]);
            assert forall|k: int| 0 <= k < l@.len() implies #[trigger] read_ty(a, i)->App_1[k] == a.tv@[l@[k] as int] by { assert(l@[k] < i); read_ty_is(a, l@[k] as int); }
            assert(read_ty(a, i)->App_1 =~= l@.map_values(|k: u32| a.tv@[k as int]));
        }
    }
}
/// `read` gives the term that the invariant assigns to a number.
pub proof fn read_is(a: &Arena, i: int)
    requires a.wf(), 0 <= i < a.mv@.len()
    ensures read(a, i) == nameless(a.mv@[i])
    decreases i
{
    reveal(Arena::wf_tms); reveal(Arena::wf_names);
    assert(tm_ok(a.nv@, a.tv@, a.mv@, a.tms@[i], i));
    match a.tms@[i] {
        TmNode::Var(n, y) => { assert(a.names@[n as int]@ == a.nv@[n as int]); read_ty_is(a, y as int); }
        TmNode::Const(n, y) => { assert(a.names@[n as int]@ == a.nv@[n as int]); read_ty_is(a, y as int); }
        TmNode::Comb(f, x) => { read_is(a, f as int); read_is(a, x as int); }
        TmNode::Abs(v, b) => {
            read_is(a, b as int); assert(tm_ok(a.nv@, a.tv@, a.mv@, a.tms@[v as int], v as int));
            if let TmNode::Var(n, y) = a.tms@[v as int] { assert(a.names@[n as int]@ == a.nv@[n as int]); read_ty_is(a, y as int); }
        }
    }
}
proof fn read_hyps_is(a: &Arena, t: XThm)
    requires a.wf(), t.ok(a)
    ensures read_hyps(a, t) == hyps(t.v(a)), read(a, t.c as int) == nameless(t.v(a).c)
{
    read_is(a, t.c as int);
    assert(t.hyps@.map_values(|i: u32| read(a, i as int)) =~= t.v(a).hyps.map_values(|h: Tm| nameless(h))) by {
        assert forall|k: int| 0 <= k < t.hyps@.len() implies read(a, #[trigger] t.hyps@[k] as int) == nameless(t.v(a).hyps[k]) by { read_is(a, t.hyps@[k] as int); } }
}

pub proof fn claims_are(t: &Tab, a: &Arena)
    requires a.wf(), t.tables(a)
    ensures claims(t, a) == st_claims(t.st@)
{
    let s = t.st@; let (c, d) = (claims(t, a), st_claims(s));
    assert forall|i: int| 0 <= i < s.axioms.len() implies read(a, #[trigger] t.ax@[i] as int) == nameless(s.axioms[i]) by { read_is(a, t.ax@[i] as int); }
    assert forall|i: int| 0 <= i < s.defs.len() implies read(a, (#[trigger] t.defs@[i]).1 as int) == nameless(s.defs[i].1) by { read_is(a, t.defs@[i].1 as int); }
    assert forall|i: int| 0 <= i < s.tydefs.len() implies read(a, (#[trigger] t.tydefs@[i]).ath.c as int) == nameless(s.tydefs[i].ath.c) && read(a, t.tydefs@[i].rth.c as int) == nameless(s.tydefs[i].rth.c) by {
        assert(t.tydefs@[i].is(a, s.tydefs[i])); read_is(a, t.tydefs@[i].ath.c as int); read_is(a, t.tydefs@[i].rth.c as int); }
    assert forall|p: Term| #[trigger] c.axioms.contains(p) == d.axioms.contains(p) by {
        if c.axioms.contains(p) { let i = choose|i: int| 0 <= i < t.ax@.len() && p == read(a, #[trigger] t.ax@[i] as int); assert(p == nameless(s.axioms[i])); }
        if d.axioms.contains(p) { let i = choose|i: int| 0 <= i < s.axioms.len() && p == nameless(#[trigger] s.axioms[i]); assert(p == read(a, t.ax@[i] as int)); }
    }
    assert forall|p: Term| #[trigger] c.definitions.contains(p) == d.definitions.contains(p) by {
        if exists|i: int| 0 <= i < t.defs@.len() && p == read(a, (#[trigger] t.defs@[i]).1 as int) { let i = choose|i: int| 0 <= i < t.defs@.len() && p == read(a, (#[trigger] t.defs@[i]).1 as int); assert(p == nameless(s.defs[i].1)); }
        if exists|i: int| 0 <= i < s.defs.len() && p == nameless((#[trigger] s.defs[i]).1) { let i = choose|i: int| 0 <= i < s.defs.len() && p == nameless((#[trigger] s.defs[i]).1); assert(p == read(a, t.defs@[i].1 as int)); }
        if exists|i: int| 0 <= i < t.tydefs@.len() && (p == read(a, (#[trigger] t.tydefs@[i]).ath.c as int) || p == read(a, t.tydefs@[i].rth.c as int)) {
            let i = choose|i: int| 0 <= i < t.tydefs@.len() && (p == read(a, (#[trigger] t.tydefs@[i]).ath.c as int) || p == read(a, t.tydefs@[i].rth.c as int)); assert(p == nameless(s.tydefs[i].ath.c) || p == nameless(s.tydefs[i].rth.c)); }
        if exists|i: int| 0 <= i < s.tydefs.len() && (p == nameless((#[trigger] s.tydefs[i]).ath.c) || p == nameless(s.tydefs[i].rth.c)) {
            let i = choose|i: int| 0 <= i < s.tydefs.len() && (p == nameless((#[trigger] s.tydefs[i]).ath.c) || p == nameless(s.tydefs[i].rth.c)); assert(p == read(a, t.tydefs@[i].ath.c as int) || p == read(a, t.tydefs@[i].rth.c as int)); }
    }
    assert forall|i: int| 0 <= i < s.names.len() implies ({ let th = t.ths@[(#[trigger] t.names@[i]).1 as int]; a.names@[t.names@[i].0 as int]@ == s.names[i].0 && read_hyps(a, th) == hyps(s.names[i].1) && read(a, th.c as int) == nameless(s.names[i].1.c) }) by {
        reveal(Arena::wf_names); let (n, k) = t.names@[i]; assert(a.names@[n as int]@ == a.nv@[n as int]); assert(t.ths@[k as int].ok(a)); assert(t.ths@[k as int].v(a) == s.ths[k as int]); read_hyps_is(a, t.ths@[k as int]); }
    assert forall|x: (Name, Set<Term>, Term)| #[trigger] c.theorems.contains(x) == d.theorems.contains(x) by {
        if c.theorems.contains(x) {
            let i = choose|i: int| { let th = t.ths@[(#[trigger] t.names@[i]).1 as int]; 0 <= i < t.names@.len() && x == (a.names@[t.names@[i].0 as int]@, read_hyps(a, th), read(a, th.c as int)) };
            assert(x == (s.names[i].0, hyps(s.names[i].1), nameless(s.names[i].1.c))); }
        if d.theorems.contains(x) {
            let i = choose|i: int| 0 <= i < s.names.len() && x == ((#[trigger] s.names[i]).0, hyps(s.names[i].1), nameless(s.names[i].1.c));
            let th = t.ths@[t.names@[i].1 as int]; assert(x == (a.names@[t.names@[i].0 as int]@, read_hyps(a, th), read(a, th.c as int))); }
    }
    assert(c.axioms =~= d.axioms); assert(c.definitions =~= d.definitions); assert(c.theorems =~= d.theorems);
}
/// Reads the concrete tables as HOL claims justified by the declarations of this run.
pub proof fn tables_correct(tab: &Tab, a: &Arena)
    requires a.wf(), tab.tables(a), tab.sound()
    ensures correct(claims(tab, a)), justifies(tab.decls@, claims(tab, a))
{
    good_justifies(tab.st@, tab.decls@);
    claims_are(tab, a);
}
}
