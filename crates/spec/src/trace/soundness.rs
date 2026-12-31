//! Soundness for decoded traces: every theorem that replay accepts is derivable
//! from the declarations of the trace. The main result is `run_good`.
use crate::trace::*;
use crate::hol::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::trace::sound::*;
use vstd::prelude::*;

verus! {

pub proof fn application(s: St, ds: Seq<Decl>, f: nat, x: nat)
    requires good(s, ds), f < s.tms.len(), x < s.tms.len(), is_fun(type_of(s.tms[f as int])),
        dom(type_of(s.tms[f as int])) == type_of(s.tms[x as int])
    ensures good(add_tm(s, comb(s.tms[f as int], s.tms[x as int])), ds)
{
    let T = theory_of(ds);
    let (a, b) = (s.tms[f as int], s.tms[x as int]);
    assert(fine(T, a) && fine(T, b));
    type_same(T, a);
    type_same(T, b);
    let ty = type_of(a);
    assert(ty->App_1 =~= seq![type_of(b), cod(ty)]);
    assert(ty == fun_ty(type_of(b), cod(ty)));
    app_typing(T, nameless(a), nameless(b), type_of(b), cod(ty));
    good_tm(s, ds, comb(a, b));
}

pub proof fn abstraction(s: St, ds: Seq<Decl>, v: nat, b: nat)
    requires good(s, ds), v < s.tms.len(), b < s.tms.len(), s.tms[v as int] is Var
    ensures ({ let x = s.tms[v as int]; good(add_tm(s, abs(x->Var_0, x->Var_1, s.tms[b as int])), ds) })
{
    let T = theory_of(ds);
    let (x, body) = (s.tms[v as int], s.tms[b as int]);
    assert(fine(T, x) && fine(T, body));
    abs_fine(T, x->Var_0, x->Var_1, body);
    good_tm(s, ds, abs(x->Var_0, x->Var_1, body));
}

pub proof fn step_good(s: St, ds: Seq<Decl>, l: Line) -> (es: Seq<Decl>)
    requires good(s, ds), uniq(s), step(s, l) is Some
    ensures good(step(s, l)->0, es), uniq(step(s, l)->0)
{
    let T = theory_of(ds); legal_sane(ds);
    match l {
        Line::TyVar(n) => { good_ty(s, ds, Ty::Var(n)); ds }
        Line::TyApp(n, a) => {
            let t = Ty::App(n, a.map_values(|i: nat| s.tys[i as int]));
            assert forall|i: int| 0 <= i < a.len() implies is_type(T, #[trigger] t->App_1[i]) by { assert(a[i] < s.tys.len()); }
            good_ty(s, ds, t); ds
        }
        Line::Const(n, y) => {
            let (g, t) = (s.consts[n], s.tys[y as int]);
            let th = choose|th: TySubst| t == #[trigger] type_subst(th, g); type_subst_same(th, g); assert(instance(g, t));
            good_tm(s, ds, Tm::Const(n, t)); ds
        }
        Line::Var(n, y) => { good_tm(s, ds, Tm::Var(n, s.tys[y as int])); ds }
        Line::Comb(_, f, x) => { application(s, ds, f, x); ds }
        Line::Abs(_, v, b) => { abstraction(s, ds, v, b); ds }
        Line::Axiom(t) => {
            let tm = s.tms[t as int];
            record_axiom(s, ds, tm);
            ds.push(ax_decl(tm))
        }
        Line::Def(n, t) => {
            let tm = s.tms[t as int];
            record_definition(s, ds, n, tm);
            ds.push(def_decl(step(s, l)->0.defs.last()))
        }
        Line::TyDef(y, p, a, ty, an, rn, vs) => {
            record_type_definition(s, ds, s.tms[p as int], s.ths[a as int], ty, an, rn, vs);
            ds.push(td_decl(step(s, l)->0.tydefs.last()))
        }
        Line::Claim(_) => ds,
        Line::TyDef2(i) => { good_th(s, ds, s.tydefs[i as int].rth); ds }
        Line::Name(n, a) => { keep(s, ds, step(s, l)->0); ds }
        _ => {
            let result = choose|r: Thm| #[trigger] inference_result(s, l, r);
            inference_sound(s, ds, l, result);
            good_th(s, ds, result);
            ds
        }
    }
}

pub proof fn inference_sound(s: St, ds: Seq<Decl>, l: Line, result: Thm)
    requires good(s, ds), inference_result(s, l, result)
    ensures proved(theory_of(ds), result)
{
    let T = theory_of(ds);
    legal_sane(ds);
    match l {
        Line::Refl(t) => { let x = s.tms[t as int]; assert(fine(T, x)); ok_refl(T, x, result); }
        Line::Assume(t) => { let x = s.tms[t as int]; assert(fine(T, x)); ok_assume(T, x, result); }
        Line::Beta(t) => { let x = s.tms[t as int]; assert(fine(T, x)); ok_beta(T, x, result); }
        Line::MkComb(a, b) => { let (x, y) = (s.ths[a as int], s.ths[b as int]); ok_mk_comb(T, x, y, result); }
        Line::Trans(a, b) => { let (x, y) = (s.ths[a as int], s.ths[b as int]); ok_trans(T, x, y, result); }
        Line::EqMp(a, b) => { let (x, y) = (s.ths[a as int], s.ths[b as int]); ok_eq_mp(T, x, y, result); }
        Line::Deduct(a, b) => { let (x, y) = (s.ths[a as int], s.ths[b as int]); ok_deduct(T, x, y, result); }
        Line::AbsR(v, a) => { let (x, y) = (s.tms[v as int], s.ths[a as int]); assert(fine(T, x)); ok_abs(T, x, y, result); }
        Line::Inst(a, p) => {
            let y = s.ths[a as int]; let th = p.map_values(|q: (nat, nat)| (s.tms[q.1 as int], s.tms[q.0 as int]));
            assert forall|i: int| 0 <= i < th.len() implies fine(T, (#[trigger] th[i]).0) by { assert(p[i].1 < s.tms.len()); }
            ok_inst(T, th, y, result);
        }
        Line::InstType(a, p) => {
            let y = s.ths[a as int]; let th = p.map_values(|q: (nat, nat)| (s.tys[q.1 as int], s.tys[q.0 as int]->Var_0));
            assert forall|i: int| 0 <= i < th.len() implies is_type(T, (#[trigger] th[i]).0) by { assert(p[i].1 < s.tys.len()); }
            ok_inst_type(T, th, y, result);
        }
        _ => {}
    }
}

pub proof fn run_good(t: Trace) -> (ds: Seq<Decl>)
    requires replay(t) is Some
    ensures good(replay(t)->0, ds), uniq(replay(t)->0)
    decreases t.len()
{
    if t.len() == 0 { initial_sound(); seq![] } else { let ds = run_good(t.drop_last()); step_good(replay(t.drop_last())->0, ds, t.last()) }
}
}
