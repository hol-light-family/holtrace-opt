//! The tables that replay builds: types, terms, theorems, declarations and names.
//! A reference in a trace is a position in one of them.
use crate::trace::syntax::*;
use vstd::prelude::*;
verus! {

/// A type definition: its new names, `ABS (REP a) = a`, and
/// `P r = (REP (ABS r) = r)`
pub struct TyDefn { pub ty: Name, pub abs: Name, pub rep: Name, pub ath: Thm, pub rth: Thm }

/// The replay tables. Lines refer to `tys`, `tms`, `ths` and `tydefs` by position.
pub struct St {
    pub tys: Seq<Ty>, pub tms: Seq<Tm>, pub ths: Seq<Thm>,
    pub tycons: Map<Name, nat>, pub consts: Map<Name, Ty>,
    pub axioms: Seq<Tm>, pub defs: Seq<(Name, Tm)>, pub tydefs: Seq<TyDefn>,
    pub names: Seq<(Name, Thm)>,
}
/// No two theorems have the same name.
pub open spec fn uniq(s: St) -> bool { forall|i: int, j: int| 0 <= i < s.names.len() && 0 <= j < s.names.len() && (#[trigger] s.names[i]).0 == (#[trigger] s.names[j]).0 ==> i == j }

/// The tables before the first line. The built-in symbols exist, without numbers.
pub open spec fn init() -> St {
    let a = Ty::Var(n_A());
    St {
        tys: seq![], tms: seq![], ths: seq![],
        tycons: Map::empty().insert(n_bool(), 0nat).insert(n_fun(), 2nat).insert(n_ind(), 0nat),
        consts: Map::empty().insert(n_eq(), fun_ty(a, fun_ty(a, bool_ty()))).insert(n_select(), fun_ty(fun_ty(a, bool_ty()), a)),
        axioms: seq![], defs: seq![], tydefs: seq![], names: seq![],
    }
}
pub open spec fn add_ty(s: St, t: Ty) -> St { St { tys: s.tys.push(t), ..s } }
pub open spec fn add_tm(s: St, t: Tm) -> St { St { tms: s.tms.push(t), ..s } }
pub open spec fn add_th(s: St, t: Thm) -> St { St { ths: s.ths.push(t), ..s } }
/// t is the general type g with types for its type variables.
pub open spec fn is_instance(g: Ty, t: Ty) -> bool { exists|th: TySubst| t == #[trigger] type_subst(th, g) }

/// Type variables of `t`, each once, in increasing order.
pub open spec fn sorted_tyvars(t: Tm, l: Seq<Name>) -> bool {
    &&& sorted_names(l)
    &&& forall|a: Name| l.contains(a) <==> #[trigger] tm_has_tyvar(a, t)
}
/// The two theorems of `new_basic_type_definition`
pub open spec fn tydef_thms(ty: Name, an: Name, rn: Name, p: Tm, rty: Ty, vs: Seq<Name>) -> TyDefn {
    let aty = Ty::App(ty, vs.map_values(|a: Name| Ty::Var(a)));
    let ab = Tm::Const(an, fun_ty(rty, aty));
    let rep = Tm::Const(rn, fun_ty(aty, rty));
    let a = Tm::Var(n_a(), aty);
    let r = Tm::Var(n_r(), rty);
    TyDefn { ty, abs: an, rep: rn,
        ath: Thm { hyps: seq![], c: mk_eq(comb(ab, comb(rep, a)), a) },
        rth: Thm { hyps: seq![], c: mk_eq(comb(p, r), mk_eq(comb(rep, comb(ab, r)), r)) } }
}
/// Some theorem has the name n.
pub open spec fn has_name(s: St, n: Name) -> bool { exists|i: int| 0 <= i < s.names.len() && (#[trigger] s.names[i]).0 == n }
}
