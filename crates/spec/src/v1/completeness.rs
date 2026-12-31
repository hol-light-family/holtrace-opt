//! Equivalence of HOL derivability and acceptance of a HOLTrace 1 file. The main
//! result, `v1_complete`, states both directions for files with and without
//! claims.
use crate::trace::claims::*;
use crate::v1;
use crate::trace;
use crate::hol::*;
use crate::trace::state::*;
use crate::trace::hol_facts::*;
use crate::trace::sound::*;
use crate::v1::spelling::*;
use vstd::prelude::*;

verus! {

/// All source names have spellings in the records that introduce them.
pub open spec fn spell_decl(d: Decl) -> bool {
    match d {
        Decl::Axiom(p) => spell_term(p),
        Decl::Const(n, a, p) => spellable(n) && spell_type(a) && spell_term(p),
        Decl::Type { n, vars, abs, rep, a, p } => {
            &&& spellable(n) && spellable(abs) && spellable(rep)
            &&& forall|i: int| 0 <= i < vars.len() ==> spellable(#[trigger] vars[i])
            &&& crate::v1::write::delimitable(seq![n, abs, rep] + vars)
            &&& spell_type(a) && spell_term(p)
        },
    }
}

spec fn maximum(xs: Seq<int>) -> nat { if xs.len() == 0 { 0 } else { xs.max() as nat } }

proof fn bound(xs: Seq<int>, i: int)
    requires 0 <= i < xs.len()
    ensures xs[i] <= maximum(xs)
{ xs.max_ensures(); }

spec fn type_bound(t: Ty) -> nat
    decreases t, 1nat, 0nat
{
    match t {
        Ty::Var(n) => n.len(),
        Ty::App(_, args) => argument_bound(t,args.len()),
    }
}

spec fn argument_bound(t: Ty, n: nat) -> nat
    decreases t, 0nat, n
{
    if t is App && 0 < n <= t->App_1.len() {
        vstd::math::max(argument_bound(t,(n-1) as nat) as int, type_bound(t->App_1[n-1]) as int) as nat
    } else { 0 }
}

proof fn argument_fits(t: Ty, n: nat, i: int)
    requires t is App, 0 <= i < n <= t->App_1.len()
    ensures type_bound(t->App_1[i]) <= argument_bound(t,n)
    decreases n
{
    if i < n-1 { argument_fits(t,(n-1) as nat,i); }
}

spec fn term_bound(p: Term) -> nat
    decreases p
{
    match p {
        Term::Free(n,a) => vstd::math::max(n.len() as int, type_bound(a) as int) as nat,
        Term::Const(_,a) => type_bound(a),
        Term::Bound(_) => 0,
        Term::App(f,x) => vstd::math::max(term_bound(*f) as int, term_bound(*x) as int) as nat,
        Term::Lam(a,b) => vstd::math::max(type_bound(a) as int, term_bound(*b) as int) as nat,
    }
}

spec fn decl_bound(d: Decl) -> nat {
    match d {
        Decl::Axiom(p) => term_bound(p),
        Decl::Const(_,a,p) => vstd::math::max(type_bound(a) as int, term_bound(p) as int) as nat,
        Decl::Type { vars, a, p, .. } => vstd::math::max3(type_bound(a) as int, term_bound(p) as int,
            maximum(vars.map_values(|n: Name| n.len() as int)) as int) as nat,
    }
}

proof fn protect_type(k: nat, t: Ty)
    requires spell_type(t), type_bound(t) <= k
    ensures protected_type(k,t)
    decreases t
{
    if let Ty::App(_,args) = t {
        assert forall|i: int| 0 <= i < args.len() implies protected_type(k, #[trigger] args[i]) by {
            argument_fits(t,args.len(),i); protect_type(k,args[i]);
        }
    }
}

proof fn protect_term(k: nat, p: Term)
    requires spell_term(p), term_bound(p) <= k
    ensures protected_term(k,p)
    decreases p
{
    match p {
        Term::Free(_,a) | Term::Const(_,a) => protect_type(k,a),
        Term::App(f,x) => { protect_term(k,*f); protect_term(k,*x); }
        Term::Lam(a,b) => { protect_type(k,a); protect_term(k,*b); }
        _ => {},
    }
}

proof fn protect_decl(k: nat, d: Decl)
    requires spell_decl(d), decl_bound(d) <= k
    ensures protected_decl(k,d)
{
    match d {
        Decl::Axiom(p) => protect_term(k,p),
        Decl::Const(_,a,p) => { protect_type(k,a); protect_term(k,p); }
        Decl::Type { vars, a, p, .. } => {
            let lengths = vars.map_values(|n: Name| n.len() as int);
            assert forall|i: int| 0 <= i < vars.len() implies (#[trigger] vars[i]).len() <= k by { bound(lengths,i); }
            protect_type(k,a); protect_term(k,p);
        },
    }
}

/// The finite input supplies a bound above which auxiliary names can be chosen.
proof fn fresh_name_bound(ds: Seq<Decl>, h: Set<Term>, c: Term) -> (k: nat)
    requires spell_term(c), forall|p: Term| h.contains(p) ==> #[trigger] spell_term(p),
        forall|i: int| 0 <= i < ds.len() ==> spell_decl(#[trigger] ds[i]),
    ensures k >= 1, protected_decls(k,ds), protected_term(k,c),
        forall|p: Term| h.contains(p) ==> #[trigger] protected_term(k,p),
{
    let hs = h.to_seq();
    let hd = hs.map_values(|p: Term| term_bound(p) as int);
    let dd = ds.map_values(|d: Decl| decl_bound(d) as int);
    let k = 1 + vstd::math::max3(maximum(dd) as int, maximum(hd) as int, term_bound(c) as int) as nat;
    protect_term(k,c);
    assert forall|i: int| 0 <= i < ds.len() implies protected_decl(k,#[trigger] ds[i]) by { bound(dd,i); protect_decl(k,ds[i]); }
    h.lemma_to_seq_to_set_id();
    assert forall|p: Term| h.contains(p) implies #[trigger] protected_term(k,p) by {
        assert(hs.contains(p));
        let i = choose|i: int| 0 <= i < hs.len() && hs[i] == p;
        bound(hd,i); protect_term(k,p);
    }
    k
}

/// The symbols and axioms contributed by a single declaration.
spec fn contribution(d: Decl) -> Theory {
    extend(Theory { tys: Map::empty(), consts: Map::empty(), axioms: ISet::empty() }, d)
}

proof fn base_in(ds: Seq<Decl>)
    requires legal(ds)
    ensures grows(base(), theory_of(ds))
    decreases ds.len()
{
    if ds.len() > 0 {
        let es = ds.drop_last();
        base_in(es); legal_sane(es); extend_ok(theory_of(es),ds.last());
    }
}

proof fn declaration_in(ds: Seq<Decl>, d: Decl)
    requires legal(ds), ds.contains(d)
    ensures grows(contribution(d), theory_of(ds))
    decreases ds.len()
{
    let es = ds.drop_last();
    if ds.last() == d { match d { Decl::Axiom(_) => {}, Decl::Const(..) => {}, Decl::Type { .. } => {} } }
    else {
        let i = choose|i: int| 0 <= i < ds.len() && ds[i] == d;
        assert(es[i] == d); assert(es.contains(d));
        declaration_in(es,d); legal_sane(es); extend_ok(theory_of(es),ds.last());
    }
}

proof fn declarations_grow(ds: Seq<Decl>, es: Seq<Decl>)
    requires legal(es), forall|d: Decl| #[trigger] ds.contains(d) ==> es.contains(d)
    ensures grows(theory_of(ds), theory_of(es))
    decreases ds.len()
{
    if ds.len() == 0 { base_in(es); }
    else {
        let pre = ds.drop_last();
        assert forall|d: Decl| #[trigger] pre.contains(d) implies es.contains(d) by {
            let i = choose|i: int| 0 <= i < pre.len() && pre[i] == d;
            assert(ds[i] == d); assert(ds.contains(d));
        }
        declarations_grow(pre,es);
        let d = ds.last(); assert(ds.contains(d)); declaration_in(es,d);
        let (P,S,T,D) = (theory_of(pre),theory_of(ds),theory_of(es),contribution(d));
        assert forall|n: Name| #[trigger] S.tys.dom().contains(n) implies T.tys.dom().contains(n) && T.tys[n] == S.tys[n] by {
            match d { Decl::Axiom(_) => {}, Decl::Const(..) => {}, Decl::Type { .. } => {} }
            if D.tys.dom().contains(n) { assert(S.tys[n] == D.tys[n]); } else { assert(P.tys.dom().contains(n)); }
        }
        assert forall|n: Name| #[trigger] S.consts.dom().contains(n) implies T.consts.dom().contains(n) && T.consts[n] == S.consts[n] by {
            match d { Decl::Axiom(_) => {}, Decl::Const(..) => {}, Decl::Type { .. } => {} }
            if D.consts.dom().contains(n) { assert(S.consts[n] == D.consts[n]); } else { assert(P.consts.dom().contains(n)); }
        }
        assert forall|p: Term| #[trigger] S.axioms.contains(p) implies T.axioms.contains(p) by {
            match d { Decl::Axiom(_) => {}, Decl::Const(..) => {}, Decl::Type { .. } => {} }
            assert(P.axioms.contains(p) || D.axioms.contains(p));
        }
    }
}

/// An accepted file that names precisely this sequent and lists these declarations.
pub open spec fn proves_in_file(ds: Seq<Decl>, h: Set<Term>, c: Term, name: Name, claimed: bool, file: Seq<u8>) -> bool {
    &&& v1::header_bytes(claimed).is_prefix_of(file)
    &&& exists|s: St| #[trigger] v1::accepts_bytes(file,seq![name],s) && listed(s,ds)
        && st_claims(s).theorems.contains((name,h,c))
}

proof fn file_proves(ds: Seq<Decl>, h: Set<Term>, c: Term, name: Name, claimed: bool, file: Seq<u8>)
    requires legal(ds), proves_in_file(ds,h,c,name,claimed,file)
    ensures proves(theory_of(ds),h,c)
{
    let s = choose|s: St| #[trigger] v1::accepts_bytes(file,seq![name],s) && listed(s,ds)
        && st_claims(s).theorems.contains((name,h,c));
    let es = crate::v1::soundness::v1_bytes_sound(file,seq![name],s);
    assert forall|d: Decl| #[trigger] es.contains(d) implies ds.contains(d) by {
        match d { Decl::Axiom(_) => {}, Decl::Const(..) => {}, Decl::Type { .. } => {} }
    }
    legal_sane(es); declarations_grow(es,ds);
    proves_grows(theory_of(es),theory_of(ds),h,c);
}

/// HOL derivability is equivalent to the existence of a file in either chosen v1 dialect.
pub proof fn v1_complete(ds: Seq<Decl>, h: Set<Term>, c: Term, name: Name, claimed: bool)
    requires legal(ds), spellable(name), spell_term(c),
        forall|p: Term| h.contains(p) ==> #[trigger] spell_term(p),
        forall|i: int| 0 <= i < ds.len() ==> spell_decl(#[trigger] ds[i]),
    ensures proves(theory_of(ds),h,c) <==> exists|file: Seq<u8>| #[trigger] proves_in_file(ds,h,c,name,claimed,file)
{
    if proves(theory_of(ds),h,c) {
        let k = fresh_name_bound(ds,h,c);
        let t = crate::trace::completeness::spelled_complete(k,ds,h,c,name);
        let s = trace::replay(t)->Some_0;
        let ns = seq![name];
        assert forall|i: int| 0 <= i < t.len() implies crate::v1::write::writable(#[trigger] t[i]) by {
            assert(crate::trace::derivations::writable_proof_line(t[i]));
        }
        assert(ns[0] == name);
        let rs = if claimed { crate::v1::write::claimed::claimed_file(t,ns) }
            else { crate::v1::write::ordinary_file(t,ns) };
        let u = v1::validate(rs)->Some_0;
        assert(v1::accepts_bytes(rs.flatten(),ns,u));
        assert(listed(u,ds));
        reveal(Seq::flatten);
        assert(rs[0].is_prefix_of(rs.flatten()));
        assert(proves_in_file(ds,h,c,name,claimed,rs.flatten()));
    } else if exists|file: Seq<u8>| #[trigger] proves_in_file(ds,h,c,name,claimed,file) {
        let file = choose|file: Seq<u8>| #[trigger] proves_in_file(ds,h,c,name,claimed,file);
        file_proves(ds,h,c,name,claimed,file);
    }
}

}
