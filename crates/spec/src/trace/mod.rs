//! The meaning of a trace after decoding. This is the semantics of HOLTrace 1.
//!
//! A `Line` is a trace line with its references resolved to absolute numbers.
//! `step` gives its effect on the replay tables, and `replay` that of a whole
//! `Trace`. An invalid line has no result. HOLTrace-c uses the same steps for its
//! primitive inferences.
//!
//! The second part says what a trace establishes: its named theorems, all axioms,
//! and the definitions that these refer to. `supports` compares two traces in
//! this respect.
use crate::trace::rules::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use vstd::prelude::*;

pub mod axioms;
pub mod claims;
pub mod comparison;
pub mod rules;
pub mod state;
pub mod syntax;
pub mod agree;
pub mod completeness;
pub mod derivations;
pub mod hol_facts;
pub mod reach;
pub mod refine;
pub mod sound;
pub mod soundness;
pub mod substitutions;
pub mod syntax_facts;
verus! {

/// One decoded HOLTrace line, with references resolved to
/// absolute numbers. Comments and the header are not lines.
pub enum Line {
    TyVar(Name),                       // a
    TyApp(Name, Seq<nat>),             // b
    Const(Name, nat),                  // c   name, type
    Var(Name, nat),                    // d
    Comb(nat, nat, nat),               // e   type of the term, function, argument
    Abs(nat, nat, nat),                // f   type of the term, variable, body
    Refl(nat), Assume(nat), Beta(nat), Axiom(nat),       // R U B X
    MkComb(nat, nat), Trans(nat, nat), EqMp(nat, nat), Deduct(nat, nat),   // E V P Z
    AbsR(nat, nat),                    // F   variable, theorem
    Inst(nat, Seq<(nat, nat)>),        // S   theorem, (variable, replacement)*
    InstType(nat, Seq<(nat, nat)>),    // T
    Def(Name, nat),                    // C
    /// A   type of the witness, predicate, theorem, type, abs, rep, type variables
    TyDef(nat, nat, nat, Name, Name, Name, Seq<Name>),
    TyDef2(nat),                       // D
    Name(Name, nat),                   // /
    Claim(Seq<nat>),                   // t   hypotheses, conclusion
}
pub type Trace = Seq<Line>;

/// The exact result of a primitive inference on references into this trace.
pub open spec fn inference_result(s: St, l: Line, r: Thm) -> bool {
    match l {
        Line::Refl(t) =>
            t < s.tms.len()
                && refl_result(s.tms[t as int], r),
        Line::Assume(t) =>
            t < s.tms.len()
                && assume_result(s.tms[t as int], r),
        Line::Beta(t) =>
            t < s.tms.len()
                && beta_result(s.tms[t as int], r),
        Line::MkComb(a, b) =>
            a < s.ths.len() && b < s.ths.len()
                && mk_comb_result(s.ths[a as int], s.ths[b as int], r),
        Line::Trans(a, b) =>
            a < s.ths.len() && b < s.ths.len()
                && trans_result(s.ths[a as int], s.ths[b as int], r),
        Line::EqMp(a, b) =>
            a < s.ths.len() && b < s.ths.len()
                && eq_mp_result(s.ths[a as int], s.ths[b as int], r),
        Line::Deduct(a, b) =>
            a < s.ths.len() && b < s.ths.len()
                && deduct_result(s.ths[a as int], s.ths[b as int], r),
        Line::AbsR(v, a) =>
            v < s.tms.len() && a < s.ths.len()
                && abs_result(s.tms[v as int], s.ths[a as int], r),
        Line::Inst(a, p) =>
            a < s.ths.len() && (forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).0 < s.tms.len() && p[i].1 < s.tms.len())
                && inst_result(p.map_values(|q: (nat, nat)| (s.tms[q.1 as int], s.tms[q.0 as int])), s.ths[a as int], r),
        Line::InstType(a, p) =>
            a < s.ths.len() && (forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).0 < s.tys.len() && p[i].1 < s.tys.len() && s.tys[p[i].0 as int] is Var)
                && inst_type_result(p.map_values(|q: (nat, nat)| (s.tys[q.1 as int], s.tys[q.0 as int]->Var_0)), s.ths[a as int], r),
        _ => false,
    }
}

/// The effect of one line, or None if it is invalid
pub open spec fn step(s: St, l: Line) -> Option<St> {
    match l {
        Line::TyVar(n) => Some(add_ty(s, Ty::Var(n))),
        Line::TyApp(n, a) =>
            if (forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] < s.tys.len()) && s.tycons.dom().contains(n) && s.tycons[n] == a.len() {
                Some(add_ty(s, Ty::App(n, a.map_values(|i: nat| s.tys[i as int]))))
            } else { None },
        Line::Const(n, y) =>
            if y < s.tys.len() && s.consts.dom().contains(n) && is_instance(s.consts[n], s.tys[y as int]) {
                Some(add_tm(s, Tm::Const(n, s.tys[y as int])))
            } else { None },
        Line::Var(n, y) => if y < s.tys.len() { Some(add_tm(s, Tm::Var(n, s.tys[y as int]))) } else { None },
        Line::Comb(y, f, x) =>
            if f < s.tms.len() && x < s.tms.len() && is_fun(type_of(s.tms[f as int])) && dom(type_of(s.tms[f as int])) == type_of(s.tms[x as int])
                && y < s.tys.len() && s.tys[y as int] == type_of(comb(s.tms[f as int], s.tms[x as int]))
            {
                Some(add_tm(s, comb(s.tms[f as int], s.tms[x as int])))
            } else { None },
        Line::Abs(y, v, b) =>
            if v < s.tms.len() && b < s.tms.len() && y < s.tys.len() {
                match s.tms[v as int] {
                    Tm::Var(n, ty) => if s.tys[y as int] == type_of(abs(n, ty, s.tms[b as int])) { Some(add_tm(s, abs(n, ty, s.tms[b as int]))) } else { None },
                    _ => None,
                }
            } else { None },
        Line::Axiom(t) =>
            if t < s.tms.len() && type_of(s.tms[t as int]) == bool_ty() {
                let tm = s.tms[t as int];
                let s1 = St { axioms: if s.axioms.contains(tm) { s.axioms } else { s.axioms.push(tm) }, ..s };
                Some(add_th(s1, Thm { hyps: seq![], c: tm }))
            } else { None },
        Line::Def(n, t) =>
            if t < s.tms.len() && is_eq(s.tms[t as int]) {
                let r = eq_r(s.tms[t as int]);
                match eq_l(s.tms[t as int]) {
                    Tm::Var(m, ty) =>
                        if m == n && closed(r) && (forall|a: Name| #[trigger] tm_has_tyvar(a, r) ==> ty_has_var(a, ty)) && !s.consts.dom().contains(n) {
                            let c = mk_eq(Tm::Const(n, ty), r);
                            Some(add_th(St { consts: s.consts.insert(n, ty), defs: s.defs.push((n, c)), ..s }, Thm { hyps: seq![], c }))
                        } else { None },
                    _ => None,
                }
            } else { None },
        Line::TyDef(y, p, a, ty, an, rn, vs) =>
            if p < s.tms.len() && a < s.ths.len() && s.ths[a as int].hyps.len() == 0
                && (s.ths[a as int].c matches Tm::Comb(q, _) && *q == s.tms[p as int]) && closed(s.tms[p as int])
                && !s.consts.dom().contains(an) && !s.consts.dom().contains(rn) && an != rn && !s.tycons.dom().contains(ty)
                && sorted_tyvars(s.tms[p as int], vs) && y < s.tys.len() && s.tys[y as int] == type_of(*s.ths[a as int].c->Comb_1)
            {
                let rty = type_of(*s.ths[a as int].c->Comb_1);
                let d = tydef_thms(ty, an, rn, s.tms[p as int], rty, vs);
                let aty = Ty::App(ty, vs.map_values(|a: Name| Ty::Var(a)));
                Some(add_th(St { tycons: s.tycons.insert(ty, vs.len()), consts: s.consts.insert(an, fun_ty(rty, aty)).insert(rn, fun_ty(aty, rty)),
                            tydefs: s.tydefs.push(d), ..s }, d.ath))
            } else { None },
        Line::TyDef2(i) => if i < s.tydefs.len() { Some(add_th(s, s.tydefs[i as int].rth)) } else { None },
        // what the last inference has proved
        Line::Claim(l) =>
            if s.ths.len() > 0 && l.len() > 0 && (forall|i: int| 0 <= i < l.len() ==> #[trigger] l[i] < s.tms.len())
                && s.ths.last() == (Thm { hyps: l.drop_last().map_values(|i: nat| s.tms[i as int]), c: s.tms[l.last() as int] })
            { Some(s) } else { None },
        Line::Name(n, a) => if a < s.ths.len() && !has_name(s, n) { Some(St { names: s.names.push((n, s.ths[a as int])), ..s }) } else { None },
        _ => if exists|r: Thm| #[trigger] inference_result(s, l, r) {
            Some(add_th(s, choose|r: Thm| #[trigger] inference_result(s, l, r)))
        } else { None },
    }
}
/// The state after replaying `t` from `s`; None if some line is rejected.
pub open spec fn run(s: St, t: Trace) -> Option<St>
    decreases t.len()
{
    if t.len() == 0 { Some(s) } else {
        match run(s, t.drop_last()) { Some(m) => step(m, t.last()), None => None }
    }
}
/// The tables after a whole trace
pub open spec fn replay(t: Trace) -> Option<St> { run(init(), t) }

// ---------------------------------------------------------------- theories
/// What a trace establishes, as compared by the acceptance check: names,
/// binder names and the order of axioms, definitions and hypotheses count.
pub struct Theory { pub axioms: Seq<Tm>, pub defs: Seq<(Name, Tm)>, pub tydefs: Seq<TyDefn>, pub named: Seq<(Name, Thm)> }

/// A constant or a type operator
pub enum Sym { Const(Name), Ty(Name) }

/// The symbol x occurs in the type t.
pub open spec fn ty_mentions(x: Sym, t: Ty) -> bool
    decreases t
{
    match t {
        Ty::Var(_) => false,
        Ty::App(n, s) => x == Sym::Ty(n) || exists|i: int| 0 <= i < s.len() && ty_mentions(x, #[trigger] s[i]),
    }
}
/// The symbol x occurs in the term t.
pub open spec fn mentions(x: Sym, t: Tm) -> bool
    decreases t
{
    match t {
        Tm::Var(_, ty) => ty_mentions(x, ty),
        Tm::Const(n, ty) => x == Sym::Const(n) || ty_mentions(x, ty),
        Tm::Comb(f, a) => mentions(x, *f) || mentions(x, *a),
        Tm::Abs(_, ty, b) => ty_mentions(x, ty) || mentions(x, *b),
    }
}
/// The symbol x occurs in the theorem t.
pub open spec fn thm_mentions(x: Sym, t: Thm) -> bool {
    mentions(x, t.c) || exists|i: int| 0 <= i < t.hyps.len() && mentions(x, #[trigger] t.hyps[i])
}
/// Definition i of the state introduces the symbol x.
pub open spec fn def_of(s: St, i: int, x: Sym) -> bool { 0 <= i < s.defs.len() && x == Sym::Const(s.defs[i].0) }
/// Type definition i of the state introduces the symbol x.
pub open spec fn tydef_of(s: St, i: int, x: Sym) -> bool {
    0 <= i < s.tydefs.len() && (x == Sym::Ty(s.tydefs[i].ty) || x == Sym::Const(s.tydefs[i].abs) || x == Sym::Const(s.tydefs[i].rep))
}
/// x occurs in an axiom or in a named theorem.
pub open spec fn root(s: St, named: Seq<(Name, Thm)>, x: Sym) -> bool {
    ||| exists|i: int| 0 <= i < s.axioms.len() && mentions(x, #[trigger] s.axioms[i])
    ||| exists|i: int| 0 <= i < named.len() && thm_mentions(x, (#[trigger] named[i]).1)
}
/// x is needed to read the axioms and the named theorems, in at most n
/// steps from a symbol to the symbols in its definition.
pub open spec fn reach(s: St, named: Seq<(Name, Thm)>, n: nat, x: Sym) -> bool
    decreases n
{
    ||| root(s, named, x)
    ||| n > 0 && exists|y: Sym, i: int| reach(s, named, (n - 1) as nat, y) && #[trigger] def_of(s, i, y) && mentions(x, s.defs[i].1)
    ||| n > 0 && exists|y: Sym, i: int| reach(s, named, (n - 1) as nat, y) && #[trigger] tydef_of(s, i, y) && thm_mentions(x, s.tydefs[i].rth)
}
/// x is needed to read the axioms and the named theorems.
pub open spec fn reached(s: St, named: Seq<(Name, Thm)>, x: Sym) -> bool { exists|n: nat| reach(s, named, n, x) }

/// All axioms, the needed definitions, and the named theorems
pub open spec fn theory(s: St, named: Seq<(Name, Thm)>) -> Theory {
    Theory {
        axioms: s.axioms,
        defs: s.defs.filter(|d: (Name, Tm)| reached(s, named, Sym::Const(d.0))),
        tydefs: s.tydefs.filter(|d: TyDefn| reached(s, named, Sym::Ty(d.ty)) || reached(s, named, Sym::Const(d.abs)) || reached(s, named, Sym::Const(d.rep))),
        named,
    }
}
/// The theorems called `ns`, if the trace names all of them.
pub open spec fn select(s: St, ns: Seq<Name>, named: Seq<(Name, Thm)>) -> bool {
    named.len() == ns.len() && forall|i: int| 0 <= i < ns.len() ==> (#[trigger] named[i]).0 == ns[i] && s.names.contains(named[i])
}

/// Trace `t` is valid and establishes theory `th` for the theorem names
/// `ns`.
pub open spec fn establishes(t: Trace, ns: Seq<Name>, th: Theory) -> bool {
    replay(t) matches Some(s) && holds(s, ns, th)
}
/// State s has theorems with the names ns, and establishes th for them.
pub open spec fn holds(s: St, ns: Seq<Name>, th: Theory) -> bool { select(s, ns, th.named) && th == theory(s, th.named) }

// ---------------------------------------------------------------- fewer assumptions
/// s is t with some entries left out; f says where the others are.
pub open spec fn part_by<A>(s: Seq<A>, t: Seq<A>, f: Seq<int>) -> bool {
    &&& f.len() == s.len() && forall|i: int| 0 <= i < f.len() ==> 0 <= #[trigger] f[i] < t.len() && s[i] == t[f[i]]
    &&& forall|i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i] < #[trigger] f[j]
}
/// s is t with some entries left out.
pub open spec fn part<A>(s: Seq<A>, t: Seq<A>) -> bool { exists|f: Seq<int>| part_by(s, t, f) }
/// The same named theorems, from axioms and definitions that b has too.
pub open spec fn within(a: Theory, b: Theory) -> bool { a.named == b.named && part(a.axioms, b.axioms) && part(a.defs, b.defs) && part(a.tydefs, b.tydefs) }
/// CORRECTNESS OF PRUNING AND SHRINKING: whatever the old trace establishes
/// for `ns`, the new one does, and perhaps from less. (Nothing is claimed
/// for an old trace that is invalid.)
pub open spec fn supports(new: Trace, old: Trace, ns: Seq<Name>) -> bool {
    forall|th: Theory| #[trigger] establishes(old, ns, th) ==> exists|t2: Theory| #[trigger] establishes(new, ns, t2) && within(t2, th)
}
}
