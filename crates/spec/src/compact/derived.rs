//! Derived rules, such as `SYM`, modus ponens and cuts, as sequences of primitive
//! records.
use super::machine::*;
use super::Proof;
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn indices<A>(s: State, ps: Seq<(A,A)>, save: spec_fn(State,A)->Out<nat>) -> Out<Seq<(nat,nat)>>
    decreases ps.len()
{
    if ps.len()==0 { Some((s,seq![])) } else {
        let p = ps[0];
        and_then(save(s,p.0), |s: State, x: nat| and_then(save(s,p.1), |s: State, y: nat|
            and_then(indices(s,ps.skip(1),save), |s: State, rest: Seq<(nat,nat)>| Some((s,seq![(x,y)]+rest)))))
    }
}

/// The compact replayer checks every pair, then uses only the first pair for
/// each source variable when choosing names under binders.
pub open spec fn distinct<A>(ps: Seq<(A,A)>, seen: Set<A>) -> Seq<(A,A)>
    decreases ps.len()
{
    if ps.len()==0 { seq![] } else {
        let p = ps[0];
        if seen.contains(p.0) { distinct(ps.skip(1),seen) }
        else { seq![p] + distinct(ps.skip(1),seen.insert(p.0)) }
    }
}

pub open spec fn ordered_inst(s: State, i: nat, pairs: Seq<(Tm,Tm)>) -> Out<nat> {
    and_then(indices(s,pairs,|s:State,t:Tm| save_term(s,t)),
        |s:State,ps:Seq<(nat,nat)>| infer(s,Proof::Inst(i,ps)))
}

pub open spec fn inst(s: State, i: nat, pairs: Seq<(Tm,Tm)>) -> Out<nat> {
    if forall|j:int| 0 <= j < pairs.len() ==> (#[trigger] pairs[j]).0 is Var
            && type_of(pairs[j].0) == type_of(pairs[j].1) {
        and_then(indices(s,distinct(pairs,Set::empty()),|s: State,t: Tm| save_term(s,t)),
            |s: State, ps: Seq<(nat,nat)>| infer(s,Proof::Inst(i,ps)))
    } else { None }
}

pub open spec fn inst_type(s: State, i: nat, pairs: Seq<(Ty,Ty)>) -> Out<nat> {
    and_then(indices(s,distinct(pairs,Set::empty()),|s: State,t: Ty| save_type(s,t)), |s: State, ps: Seq<(nat,nat)>| infer(s,Proof::InstType(i,ps)))
}

pub open spec fn refl(s: State, t: Tm) -> Out<nat> {
    and_then(save_term(s,t), |s: State, x: nat| infer(s,Proof::Refl(x)))
}
pub open spec fn assume(s: State, t: Tm) -> Out<nat> {
    and_then(save_term(s,t), |s: State, x: nat| infer(s,Proof::Assume(x)))
}
pub open spec fn beta(s: State, t: Tm) -> Out<nat> {
    match t {
        Tm::Comb(f,x) => match *f {
            Tm::Abs(n,y,_) => {
                let v = Tm::Var(n,y);
                and_then(apply(s,*f,v), |s: State, redex: Tm| and_then(save_term(s,redex), |s: State, r: nat|
                    and_then(infer(s,Proof::Beta(r)), |s: State, h: nat|
                        if v == *x { Some((s,h)) } else { inst(s,h,seq![(v,*x)]) })))
            },
            _ => None,
        },
        _ => None,
    }
}

pub open spec fn conv(s: State, c: nat, h: nat, d: nat) -> Out<nat> {
    and_then(eq_sides(s,concl(s,h)), |s: State, lr: (Tm,Tm)| {
        let a = type_of(lr.0);
        let eq = Tm::Const(n_eq(),fun_ty(a,fun_ty(a,bool_ty())));
        and_then(refl(s,eq), |s: State, e: nat| and_then(infer(s,Proof::MkComb(e,c)), |s: State, e: nat|
            and_then(infer(s,Proof::MkComb(e,d)), |s: State, e: nat| infer(s,Proof::EqMp(e,h)))))
    })
}

pub open spec fn sym(s: State, h: nat) -> Out<nat> {
    and_then(eq_sides(s,concl(s,h)), |s: State, lr: (Tm,Tm)|
        and_then(refl(s,lr.0), |s: State, e: nat| conv(s,h,e,e)))
}
pub open spec fn cut(s: State, a: nat, b: nat) -> Out<nat> {
    and_then(infer(s,Proof::Deduct(a,b)), |s: State, e: nat| infer(s,Proof::EqMp(e,a)))
}

pub open spec fn split_imp(s: State, t: Tm) -> Out<(Tm,Tm)> {
    match (s.mp,t) {
        (Some(m),Tm::Comb(f,b)) => match *f {
            Tm::Comb(op,a) if *op == m.implies => Some((s,(*a,*b))), _ => None,
        },
        _ => None,
    }
}

pub open spec fn implication(s: State, a: Tm, b: Tm) -> Out<Tm> {
    match s.mp { Some(m) => and_then(apply(s,m.implies,a), |s: State,f: Tm| apply(s,f,b)), None => None }
}

pub open spec fn mp(s: State, i: nat, h: nat) -> Out<nat> {
    match s.mp {
        Some(m) => and_then(split_imp(s,concl(s,i)), |s: State, ab: (Tm,Tm)|
            and_then(inst(s,m.thm,seq![(m.p,ab.0),(m.q,ab.1)]), |s: State, e: nat|
                and_then(cut(s,h,e), |s: State, e: nat| infer(s,Proof::EqMp(e,i))))),
        None => None,
    }
}

}
