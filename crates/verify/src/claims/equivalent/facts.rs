use super::rows::*;
use holtrace_spec::trace::claims::*;
use holtrace_spec::trace::refine::*;
use holtrace_spec::trace::sound::*;
use holtrace_spec::trace::state::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

// Names can move relative to each other. Their hypotheses and conclusions
// retain the exact named syntax. Declarations keep their order within each kind.
pub(super) open spec fn same_kind(k:Kind,s:St,t:St)->bool {
    if k is Name {observations(k,s).to_set()==observations(k,t).to_set()}
    else {observations(k,s)==observations(k,t)}
}

proof fn name(s:St,t:St)
    requires same_kind(Kind::Name,s,t)
    ensures s.names.to_set().subset_of(t.names.to_set())
{
    assert forall|x:(Name,Thm)| s.names.to_set().contains(x) implies #[trigger] t.names.to_set().contains(x) by {
        let obs=Observation::Name(x.0,x.1);
        let i=choose|i:int| 0<=i<s.names.len() && s.names[i]==x;
        assert(observations(Kind::Name,s)[i]==obs);
        assert(observations(Kind::Name,s).to_set().contains(obs));
        let j=choose|j:int| 0<=j<observations(Kind::Name,t).len() && observations(Kind::Name,t)[j]==obs;
        assert(t.names[j]==x);
    }
}

pub(super) proof fn rows_agree(s:St,t:St)
    ensures holtrace_spec::conversion::lossless::same_exports(s,t) ==
        (same_kind(Kind::Axiom,s,t) && same_kind(Kind::Definition,s,t)
        && same_kind(Kind::Type,s,t) && same_kind(Kind::Name,s,t))
{
    if same_kind(Kind::Name,s,t) {
        name(s,t); name(t,s);
        assert(s.names.to_set() =~= t.names.to_set());
    }
    if s.names.to_set()==t.names.to_set() {
        mapped_names(s,t); mapped_names(t,s);
        assert(observations(Kind::Name,s).to_set() =~= observations(Kind::Name,t).to_set());
    }
    if same_kind(Kind::Axiom,s,t) {
        let x=observations(Kind::Axiom,s);
        let y=observations(Kind::Axiom,t);
        assert(x==y);
        assert(x.len()==s.axioms.len() && y.len()==t.axioms.len());
        assert forall|i:int|0<=i<s.axioms.len() implies #[trigger] s.axioms[i]==t.axioms[i] by {
            assert(x[i]==Observation::Axiom(s.axioms[i]));
            assert(y[i]==Observation::Axiom(t.axioms[i]));
        }
        assert(s.axioms =~= t.axioms);
    }
    if same_kind(Kind::Definition,s,t) {
        let x=observations(Kind::Definition,s);
        let y=observations(Kind::Definition,t);
        assert(x==y);
        assert(x.len()==s.defs.len() && y.len()==t.defs.len());
        assert forall|i:int|0<=i<s.defs.len() implies #[trigger] s.defs[i]==t.defs[i] by {
            assert(x[i]==Observation::Definition(s.defs[i].0,s.defs[i].1));
            assert(y[i]==Observation::Definition(t.defs[i].0,t.defs[i].1));
        }
        assert(s.defs =~= t.defs);
    }
    if same_kind(Kind::Type,s,t) {
        let x=observations(Kind::Type,s);
        let y=observations(Kind::Type,t);
        assert(x==y);
        assert(x.len()==s.tydefs.len() && y.len()==t.tydefs.len());
        assert forall|i:int|0<=i<s.tydefs.len() implies #[trigger] s.tydefs[i]==t.tydefs[i] by {
            assert(x[i]==Observation::Type(s.tydefs[i]));
            assert(y[i]==Observation::Type(t.tydefs[i]));
        }
        assert(s.tydefs =~= t.tydefs);
    }
}

proof fn mapped_names(s:St,t:St)
    requires s.names.to_set()==t.names.to_set()
    ensures observations(Kind::Name,s).to_set().subset_of(observations(Kind::Name,t).to_set()),
        st_claims(s).theorems.subset_of(st_claims(t).theorems)
{
    let (xs,ys)=(observations(Kind::Name,s),observations(Kind::Name,t));
    assert forall|x:Observation|xs.to_set().contains(x) implies #[trigger] ys.to_set().contains(x) by {
        let i=choose|i:int|0<=i<xs.len() && xs[i]==x;
        assert(s.names.to_set().contains(s.names[i]));
        let j=choose|j:int|0<=j<t.names.len() && t.names[j]==s.names[i];
        assert(ys[j]==x);
    }
    assert forall|p:(Name,Set<Term>,Term)| st_claims(s).theorems.contains(p) implies #[trigger] st_claims(t).theorems.contains(p) by {
        let i=choose|i:int|0<=i<s.names.len() && p==((#[trigger] s.names[i]).0,hyps(s.names[i].1),nameless(s.names[i].1.c));
        assert(s.names.to_set().contains(s.names[i]));
        let j=choose|j:int|0<=j<t.names.len() && t.names[j]==s.names[i];
        assert(p==(t.names[j].0,hyps(t.names[j].1),nameless(t.names[j].1.c)));
    }
}

enum Entry { Type(Name, nat), Constant(Name, Ty) }
spec fn present(t: Theory, entry: Entry) -> bool {
    match entry { Entry::Type(n, k) => t.tys.contains_pair(n, k), Entry::Constant(n, y) => t.consts.contains_pair(n, y) }
}
spec fn introduces(d: Decl, entry: Entry) -> bool {
    match (d, entry) {
        (Decl::Const(n, y, _), Entry::Constant(m, z)) => n == m && y == z,
        (Decl::Type {n, vars, ..}, Entry::Type(m, k)) => n == m && k == vars.len(),
        (Decl::Type {n, vars, abs, rep, a, ..}, Entry::Constant(m, z)) => {
            let b = new_type(n, vars); m == abs && z == fun_ty(a, b) || m == rep && z == fun_ty(b, a)
        },
        _ =>false,
    }
}

proof fn signature(ds: Seq<Decl>, p: Entry)
    requires legal(ds)
    ensures present(theory_of(ds), p) == (present(base(), p) ||
        exists|d: Decl| ds.contains(d) && #[trigger] introduces(d, p))
    decreases ds.len()
{
    if ds.len() == 0 { return; }
    let pre = ds.drop_last(); let last = ds.last(); let old = theory_of(pre);
    signature(pre, p);
    assert(ds.contains(last)); assert(allowed(old, last));
    assert(present(theory_of(ds), p) == (present(old, p) || introduces(last, p))) by {
        match (last, p) {
            (Decl::Axiom(_), _) => {},
            (Decl::Const(..), Entry::Constant(..)) => {},
            (Decl::Const(..), Entry::Type(..)) => {},
            (Decl::Type { .. }, Entry::Constant(..)) => {},
            (Decl::Type { .. }, Entry::Type(..)) => {},
        }
    }
    assert forall|d: Decl| ds.contains(d) == (pre.contains(d) || last == d) by {
        if ds.contains(d) { let i = choose|i: int| 0 <= i < ds.len() && ds[i] == d;
            if i < pre.len() { assert(pre[i] == d); } }
        if pre.contains(d) { let i = choose|i: int| 0 <= i < pre.len() && pre[i] == d; assert(ds[i] == d); }
    }
}

pub(super) proof fn consequences(s: St, t: St, d: Seq<Decl>, e: Seq<Decl>)
    requires good(s, d), good(t, e), same_kind(Kind::Axiom, s, t), same_kind(Kind::Definition, s, t),
        same_kind(Kind::Type, s, t), same_kind(Kind::Name, s, t)
    ensures d.to_set() == e.to_set(), s.tycons == t.tycons, s.consts == t.consts, st_claims(s) == st_claims(t)
{
    rows_agree(s,t);
    holtrace_spec::conversion::lossless::declarations(s,d);
    holtrace_spec::conversion::lossless::declarations(t,e);
    assert(d.to_set() =~= e.to_set()) by {
        assert forall|x:Decl| d.to_set().contains(x)==#[trigger] e.to_set().contains(x) by {assert(shown(s,x)==shown(t,x));}
    }
    mapped_names(s,t); mapped_names(t,s);
    assert(st_claims(s).axioms =~= st_claims(t).axioms);
    assert(st_claims(s).definitions =~= st_claims(t).definitions);
    assert(st_claims(s).theorems =~= st_claims(t).theorems);
    assert forall|p: Entry| present(theory_of(d), p) == #[trigger] present(theory_of(e), p) by {
        signature(d, p); signature(e, p);
        assert forall|x: Decl| d.contains(x) == #[trigger] e.contains(x) by {
            assert(d.to_set().contains(x) == d.contains(x));
            assert(e.to_set().contains(x) == e.contains(x));
        }
    }
    assert(s.tycons =~= t.tycons) by {
        assert forall|n: Name| #[trigger] s.tycons.dom().contains(n) || #[trigger] t.tycons.dom().contains(n)
            implies s.tycons.contains_pair(n, t.tycons[n]) && t.tycons.contains_pair(n, s.tycons[n]) by {
            let _ = present(theory_of(e), Entry::Type(n, s.tycons[n]));
            let _ = present(theory_of(e), Entry::Type(n, t.tycons[n]));
        }
    }
    assert(s.consts =~= t.consts) by {
        assert forall|n: Name| #[trigger] s.consts.dom().contains(n) || #[trigger] t.consts.dom().contains(n)
            implies s.consts.contains_pair(n, t.consts[n]) && t.consts.contains_pair(n, s.consts[n]) by {
            let _ = present(theory_of(e), Entry::Constant(n, s.consts[n]));
            let _ = present(theory_of(e), Entry::Constant(n, t.consts[n]));
        }
    }
}
}
