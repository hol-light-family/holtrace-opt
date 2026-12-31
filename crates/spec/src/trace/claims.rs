//! The statements that a trace makes about HOL. `st_claims` reads the axioms,
//! definitions and named theorems from the replay tables. `justifies` says that
//! they are correct, and `same_theorems` that two traces have theorems in common.
use crate::trace::state::*;
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ claims
/// Axioms, definitions, and theorems: name, hypotheses, conclusion.
pub struct Claims {
    pub axioms: ISet<Term>,
    pub definitions: ISet<Term>,
    pub theorems: ISet<(Name, Set<Term>, Term)>,
}

/// The declarations ds are legal, c hides none of them, and all theorems of c follow from them.
pub open spec fn justifies(ds: Seq<Decl>, c: Claims) -> bool {
    &&& legal(ds)
    &&& forall|p: Term| #[trigger] ds.contains(Decl::Axiom(p)) ==> c.axioms.contains(p)
    &&& forall|p: Term| #[trigger] theory_of(ds).axioms.contains(p)
        ==> c.axioms.contains(p) || c.definitions.contains(p)
    &&& forall|n: Name, h: Set<Term>, p: Term| #[trigger] c.theorems.contains((n, h, p))
        ==> proves(theory_of(ds), h, p)
    // a name stands for one theorem
    &&& forall|n: Name, h: Set<Term>, p: Term, g: Set<Term>, q: Term|
        #[trigger] c.theorems.contains((n, h, p)) && #[trigger] c.theorems.contains((n, g, q)) ==> h == g && p == q
}
/// One trace: its theorems are theorems of higher-order logic, from the axioms and definitions it shows.
pub open spec fn correct(c: Claims) -> bool { exists|ds: Seq<Decl>| justifies(ds, c) }

/// Two traces: both are correct, and have the theorems ns with the same statements. The old one has
/// all axioms of the new one. A trace need not state its theorems, so a statement is what the
/// kernel recorded when it replayed the file. Equal statements could still refer to constants with
/// different definitions; hence `common`, declarations of both that define all they refer to.
pub open spec fn same_theorems(new: Claims, old: Claims, ns: Seq<Name>) -> bool {
    exists|dn: Seq<Decl>, dold: Seq<Decl>, common: Seq<Decl>| {
        &&& #[trigger] justifies(dn, new) && #[trigger] justifies(dold, old)
        &&& new.axioms.subset_of(old.axioms)
        &&& #[trigger] shared(common, dn, dold) && self_contained(theory_of(common))
        &&& forall|n: Name| #[trigger] ns.contains(n) ==> same_statement(theory_of(common), new, old, n)
    }
}
/// common is a part of dn and of dold, and has all axioms of dn.
pub open spec fn shared(common: Seq<Decl>, dn: Seq<Decl>, dold: Seq<Decl>) -> bool {
    &&& forall|d: Decl| #[trigger] common.contains(d) ==> dn.contains(d) && dold.contains(d)
    &&& forall|p: Term| #[trigger] dn.contains(Decl::Axiom(p)) ==> common.contains(Decl::Axiom(p))
}
/// The axioms and definitions of T refer only to constants and types of T.
pub open spec fn self_contained(T: Theory) -> bool {
    forall|p: Term| #[trigger] T.axioms.contains(p) ==> has_type(T, p, bool_ty())
}
/// new and old have the same theorem n, and it refers only to constants and types of T.
pub open spec fn same_statement(T: Theory, new: Claims, old: Claims, n: Name) -> bool {
    exists|h: Set<Term>, p: Term| {
        &&& #[trigger] new.theorems.contains((n, h, p)) && old.theorems.contains((n, h, p))
        &&& has_type(T, p, bool_ty()) && forall|q: Term| #[trigger] h.contains(q) ==> has_type(T, q, bool_ty())
    }
}
/// The HOL claims denoted by the named entries in a trace state.
pub open spec fn st_claims(s: St) -> Claims {
    Claims {
        axioms: ISet::new(|p: Term| exists|i: int| 0 <= i < s.axioms.len() && p == nameless(#[trigger] s.axioms[i])),
        definitions: ISet::new(|p: Term| {
            ||| exists|i: int| 0 <= i < s.defs.len() && p == nameless((#[trigger] s.defs[i]).1)
            ||| exists|i: int| 0 <= i < s.tydefs.len() && (p == nameless((#[trigger] s.tydefs[i]).ath.c) || p == nameless(s.tydefs[i].rth.c))
        }),
        theorems: ISet::new(|x: (Name, Set<Term>, Term)| exists|i: int| 0 <= i < s.names.len() && x == ((#[trigger] s.names[i]).0, hyps(s.names[i].1), nameless(s.names[i].1.c))),
    }
}
}
