//! The primitive rules on named terms. For each rule, `NAME_result(.., r)` says
//! that `r` is the exact sequent that HOL Light's kernel returns, with its bound
//! names and the order of its hypotheses.
use crate::trace::syntax::*;
use vstd::prelude::*;
verus! {
/// `REFL t`
pub open spec fn refl_result(t: Tm, r: Thm) -> bool {
    &&& r.hyps == seq![]
    &&& r.c == mk_eq(t, t)
}
/// `TRANS a b`. The middle terms can differ in the names of bound variables.
pub open spec fn trans_result(a: Thm, b: Thm, r: Thm) -> bool {
    &&& is_eq(a.c) && is_eq(b.c) && aconv(eq_r(a.c), eq_l(b.c))
    &&& r.hyps == term_union(a.hyps, b.hyps)
    &&& r.c == comb(*a.c->Comb_0, eq_r(b.c))
}
/// `MK_COMB (a, b)`
pub open spec fn mk_comb_result(a: Thm, b: Thm, r: Thm) -> bool {
    &&& is_eq(a.c) && is_eq(b.c) && is_fun(type_of(eq_r(a.c))) && dom(type_of(eq_r(a.c))) == type_of(eq_r(b.c))
    &&& r.hyps == term_union(a.hyps, b.hyps)
    &&& r.c == mk_eq(comb(eq_l(a.c), eq_l(b.c)), comb(eq_r(a.c), eq_r(b.c)))
}
/// `ABS v a`
pub open spec fn abs_result(v: Tm, a: Thm, r: Thm) -> bool {
    &&& v is Var && is_eq(a.c) && (forall|i: int| 0 <= i < a.hyps.len() ==> !vfree_in(v, #[trigger] a.hyps[i]))
    &&& r.hyps == a.hyps
    &&& r.c == mk_eq(abs(v->Var_0, v->Var_1, eq_l(a.c)), abs(v->Var_0, v->Var_1, eq_r(a.c)))
}
/// `BETA t`, for a term `(\x. b) x`
pub open spec fn beta_result(t: Tm, r: Thm) -> bool {
    &&& t is Comb && *t->Comb_0 is Abs && *t->Comb_1 == Tm::Var((*t->Comb_0)->Abs_0, (*t->Comb_0)->Abs_1)
    &&& r.hyps == seq![]
    &&& r.c == mk_eq(t, *(*t->Comb_0)->Abs_2)
}
/// `ASSUME t`
pub open spec fn assume_result(t: Tm, r: Thm) -> bool {
    &&& type_of(t) == bool_ty()
    &&& r.hyps == seq![t]
    &&& r.c == t
}
/// `EQ_MP a b`
pub open spec fn eq_mp_result(a: Thm, b: Thm, r: Thm) -> bool {
    &&& is_eq(a.c) && aconv(eq_l(a.c), b.c)
    &&& r.hyps == term_union(a.hyps, b.hyps)
    &&& r.c == eq_r(a.c)
}
/// `DEDUCT_ANTISYM_RULE a b`
pub open spec fn deduct_result(a: Thm, b: Thm, r: Thm) -> bool {
    &&& r.hyps == term_union(term_remove(b.c, a.hyps), term_remove(a.c, b.hyps))
    &&& r.c == mk_eq(a.c, b.c)
}
/// `INST th a`
pub open spec fn inst_result(th: Subst, a: Thm, r: Thm) -> bool {
    &&& good_subst(th)
    &&& r.hyps == term_image(a.hyps, a.hyps.map_values(|h: Tm| vsubst(th, h)))
    &&& r.c == vsubst(th, a.c)
}
/// `INST_TYPE th a`
pub open spec fn inst_type_result(th: TySubst, a: Thm, r: Thm) -> bool {
    &&& inst_top(th, a.c) is Ok && (forall|i: int| 0 <= i < a.hyps.len() ==> inst_top(th, #[trigger] a.hyps[i]) is Ok)
    &&& r.hyps == term_image(a.hyps, a.hyps.map_values(|h: Tm| inst_top(th, h)->Ok_0))
    &&& r.c == inst_top(th, a.c)->Ok_0
}
}
