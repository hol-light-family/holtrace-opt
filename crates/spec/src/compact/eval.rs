//! Evaluation of proof expressions. `ordinary` has a case for each symbol. It
//! passes a goal to each argument and combines the results by a rule. Symbols that
//! use a theorem as a rule are in `lemma.rs`.
use super::derived;
use super::goals::*;
use super::machine::*;
use super::terms;
use super::wire::*;
use super::Proof;
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub type Run = spec_fn(State,Goal)->Out<nat>;
pub type RunFrom = spec_fn(State,Symbol,Goal)->Out<nat>;

pub open spec fn under(s: State, t: Tm, g: Goal, run: Run) -> Out<nat> {
    and_then(run(State { scope:s.scope.push(t), ..s },g),
        |k: State, h: nat| Some((State { scope: s.scope, ..k },h)))
}

pub open spec fn eq_goal(s: State, a: Tm, b: Tm) -> Out<Goal> {
    and_then(equation(s,a,b), |s: State, t: Tm| Some((s,Goal::Whole(t))))
}

pub open spec fn parts(s: State, g: Goal) -> Out<(Goal,Goal)> {
    match g {
        Goal::Left(Tm::Comb(f,x)) => Some((s,(Goal::Left(*f),Goal::Left(*x)))),
        Goal::Right(Tm::Comb(f,x)) => Some((s,(Goal::Right(*f),Goal::Right(*x)))),
        Goal::Whole(t) => and_then(eq_sides(s,t), |s: State, lr: (Tm,Tm)| match lr {
            (Tm::Comb(f,x),Tm::Comb(h,y)) => and_then(eq_goal(s,*f,*h), |s: State, a: Goal|
                and_then(eq_goal(s,*x,*y), |s: State, b: Goal| Some((s,(a,b))))),
            _ => None,
        }),
        Goal::Any | Goal::Form(_) => Some((s,(Goal::Any,Goal::Any))),
        _ => None,
    }
}

pub open spec fn abs_goal(s: State, g: Goal, fuel: nat) -> Out<(Tm,Goal)> {
    match g {
        Goal::Left(Tm::Abs(n,y,b)) => Some((s,(Tm::Var(n,y),Goal::Left(*b)))),
        Goal::Right(Tm::Abs(n,y,b)) => Some((s,(Tm::Var(n,y),Goal::Right(*b)))),
        Goal::Whole(t) => and_then(eq_sides(s,t), |s: State, lr: (Tm,Tm)| match lr {
            (Tm::Abs(n,y,b),Tm::Abs(m,z,c)) => {
                let v = Tm::Var(n,y);
                if n==m && y==z {
                    and_then(eq_goal(s,*b,*c), |s:State,g:Goal| Some((s,(v,g))))
                } else { Some((s,(v,Goal::Left(*b)))) }
            },
            _ => None,
        }),
        Goal::Any | Goal::Form(_) => and_then(terms::term(s,fuel), |s: State, v: Tm| Some((s,(v,Goal::Any)))),
        _ => None,
    }
}

pub open spec fn trans(s: State, g: Goal, reverse: bool, run: Run) -> Out<nat> {
    let last_first = reverse || g is Right;
    let first = match g {
        Goal::Whole(t) => and_then(eq_sides(s,t), |s: State, lr: (Tm,Tm)| Some((s,
            if last_first { Goal::Right(lr.1) } else { Goal::Left(lr.0) }))),
        _ => Some((s,if reverse { Goal::Any } else { g })),
    };
    and_then(first, |s: State, first: Goal| and_then(run(s,first), |s: State, a: nat|
        and_then(eq_sides(s,concl(s,a)), |s: State, lr: (Tm,Tm)| {
            let second = if last_first {
                match g { Goal::Whole(t) => eq_goal(s,eq_l(t),lr.0), _ => Some((s,Goal::Right(lr.0))) }
            } else {
                match g { Goal::Whole(t) => eq_goal(s,lr.1,eq_r(t)), _ => Some((s,Goal::Left(lr.1))) }
            };
            and_then(second, |s: State, second: Goal| and_then(run(s,second), |s: State, b: nat|
                infer(s,if last_first { Proof::Trans(b,a) } else { Proof::Trans(a,b) })))
        })))
}

pub open spec fn eq_mp(s: State, g: Goal, forward: bool, run: Run) -> Out<nat> {
    if (g is Whole) == forward {
        let first = match g { Goal::Whole(t) => Goal::Right(t), _ => Goal::Any };
        and_then(run(s,first), |s: State, e: nat| and_then(eq_sides(s,concl(s,e)), |s: State, lr: (Tm,Tm)|
            and_then(run(s,Goal::Whole(lr.0)), |s: State, h: nat| infer(s,Proof::EqMp(e,h)))))
    } else {
        and_then(run(s,Goal::Any), |s: State, h: nat| {
            let l = concl(s,h);
            let second = match g { Goal::Whole(t) => eq_goal(s,l,t), _ => Some((s,Goal::Left(l))) };
            and_then(second, |s: State, second: Goal| and_then(run(s,second), |s: State, e: nat| infer(s,Proof::EqMp(e,h))))
        })
    }
}

pub open spec fn deduct(s: State, g: Goal, run: Run) -> Out<nat> {
    let first = match g {
        Goal::Whole(t) => and_then(eq_sides(s,t), |s: State, lr: (Tm,Tm)| under(s,lr.1,Goal::Whole(lr.0),run)),
        Goal::Left(l) => run(s,Goal::Whole(l)), _ => run(s,Goal::Any),
    };
    and_then(first, |s: State, a: nat| {
        let second = match g { Goal::Whole(t) => Goal::Whole(eq_r(t)), _ => Goal::Any };
        and_then(under(s,concl(s,a),second,run), |s:State, b:nat| infer(s,Proof::Deduct(a,b)))
    })
}

pub open spec fn conversion(s: State, g: Goal, run: Run) -> Out<nat> {
    if g is Right {
        and_then(run(s,g), |s: State, d: nat| and_then(eq_sides(s,concl(s,d)), |s: State, rs: (Tm,Tm)|
            and_then(run(s,Goal::Right(rs.0)), |s: State, h: nat| and_then(eq_sides(s,concl(s,h)), |s: State, ar: (Tm,Tm)|
                and_then(run(s,Goal::Left(ar.0)), |s: State, c: nat| derived::conv(s,c,h,d))))))
    } else {
        let first = match g {
            Goal::Left(b) => Some((s,Goal::Right(b))),
            Goal::Whole(t) => and_then(eq_sides(s,t), |s: State, bs: (Tm,Tm)| Some((s,Goal::Right(bs.0)))),
            _ => Some((s,Goal::Any)),
        };
        and_then(first, |s: State, first: Goal| and_then(run(s,first), |s: State, c: nat|
            and_then(eq_sides(s,concl(s,c)), |s: State, ab: (Tm,Tm)| and_then(run(s,Goal::Left(ab.0)), |s: State, h: nat|
                and_then(eq_sides(s,concl(s,h)), |s: State, ar: (Tm,Tm)| {
                    let last = match g { Goal::Whole(t) => eq_goal(s,ar.1,eq_r(t)), _ => Some((s,Goal::Left(ar.1))) };
                    and_then(last,|s: State, last: Goal| and_then(run(s,last), |s: State, d: nat| derived::conv(s,c,h,d)))
                })))))
    }
}

pub open spec fn mp_all(s: State, h: nat, n: nat, run: Run) -> Out<nat>
    decreases n
{
    if n==0 { Some((s,h)) } else {
        and_then(derived::split_imp(s,concl(s,h)), |s: State, ab: (Tm,Tm)|
            and_then(run(s,Goal::Whole(ab.0)), |s: State, a: nat|
                and_then(derived::mp(s,h,a), |s: State, i: nat| mp_all(s,i,(n-1) as nat,run))))
    }
}

pub open spec fn noted(op: u8) -> bool {
    matches!(op,b'e'|b'f'|b'v'|b'w'|b'p'|b'q'|b'z'|b's'|b'o'|b't'|b'y'|b'h'|b'g'|b'x'|b'a'
        |b'm'|b'n'|b'i'|b'j'|b'k'|b'l'|b'{'|b'}'|b'['|b']'|b';'|b',')
}

pub open spec fn ordinary(s: State, x: Symbol, g: Goal, run: Run, fuel: nat) -> Out<nat> {
    match x.op {
        b'#' => get(s,s.thms,x.number as int), b'-' => get(s,s.thms,s.thms.len()-x.number),
        b'_' => run(s,Goal::Any),
        b'r' | b'b' | b'u' => {
            let arg = match g {
                Goal::Left(t) if x.op != b'u' => Some((s,t)),
                Goal::Right(t) if x.op == b'r' => Some((s,t)),
                Goal::Whole(t) if x.op == b'u' => Some((s,t)),
                Goal::Whole(t) => and_then(eq_sides(s,t), |s:State, lr:(Tm,Tm)| Some((s,lr.0))),
                _ => terms::term(s,fuel),
            };
            and_then(arg, |s: State, t: Tm| match x.op {
                b'r' => derived::refl(s,t), b'b' => derived::beta(s,t), _ => derived::assume(s,t),
            })
        },
        b'e' => and_then(parts(s,g), |s: State, gs: (Goal,Goal)| and_then(run(s,gs.0), |s:State,a:nat|
            and_then(run(s,gs.1), |s:State,b:nat| infer(s,Proof::MkComb(a,b))))),
        b'f' => and_then(abs_goal(s,g,fuel), |s:State, p:(Tm,Goal)| and_then(run(s,p.1), |s:State,h:nat|
            and_then(save_term(s,p.0), |s:State,v:nat| infer(s,Proof::Abs(v,h))))),
        b'v' | b'w' => trans(s,g,x.op==b'w',run),
        b'p' | b'q' => eq_mp(s,g,x.op==b'p',run),
        b'z' => deduct(s,g,run),
        b's' | b'o' => and_then(run(s,Goal::Any), |s:State,h:nat|
            and_then(terms::pairs(s,x.number,|s:State|terms::term(s,fuel)),
                |s:State, ps:Seq<(Tm,Tm)>| if x.op==b'o' {derived::ordered_inst(s,h,ps)} else {derived::inst(s,h,ps)})),
        b't' => and_then(run(s,Goal::Any), |s:State,h:nat|
            and_then(terms::pairs(s,x.number,|s:State|terms::ty(s,fuel)),
                |s:State, ps:Seq<(Ty,Ty)>| derived::inst_type(s,h,ps))),
        b'y' => {
            let first = match g {
                Goal::Left(t) => Some((s,Goal::Right(t))), Goal::Right(t) => Some((s,Goal::Left(t))),
                Goal::Whole(t) => and_then(eq_sides(s,t), |s:State,lr:(Tm,Tm)| eq_goal(s,lr.1,lr.0)),
                _ => Some((s,Goal::Any)),
            };
            and_then(first, |s: State,g:Goal| and_then(run(s,g), |s:State,h:nat|derived::sym(s,h)))
        },
        b'h' => and_then(run(s,Goal::Any), |s:State,a:nat|
            and_then(under(s,concl(s,a),g,run), |s:State,b:nat| derived::cut(s,a,b))),
        b'g' => and_then(run(s,g), |s:State,b:nat| and_then(terms::hyp_number(s,fuel), |s:State,n:nat|
            and_then(get(s,kernel(s).ths[b as int].hyps,n as int), |s:State,t:Tm|
                and_then(run(s,hypothesis(t)), |s:State,a:nat| derived::cut(s,a,b))))),
        b'x' => conversion(s,g,run),
        b'a' if s.mp is Some => and_then(run(s,Goal::Any), |s:State,h:nat| mp_all(s,h,x.number,run)),
        b'm' | b'n' => and_then(run(s,Goal::Any), |s:State,a:nat| {
            let next = match g {
                Goal::Whole(t) if x.op == b'n' => and_then(derived::implication(s,concl(s,a),t),
                    |s:State,t:Tm| Some((s,Goal::Whole(t)))),
                _ => Some((s,Goal::Any)),
            };
            and_then(next,|s:State,g:Goal| and_then(run(s,g), |s:State,h:nat|derived::mp(s,h,a)))
        }),
        _ => None,
    }
}


/// Entry points used by the theorem-as-rule instructions. The callbacks
/// evaluate strict subexpressions with a smaller fuel bound.
pub type UseRule = spec_fn(State,u8,nat,Goal,bool,Run,RunFrom,nat)->Out<nat>;
pub type FindRule = spec_fn(State,Goal,Run,RunFrom,nat)->Out<nat>;

pub open spec fn family_op(op: u8) -> bool {
    matches!(op,b'i'|b'j'|b'k'|b'l'|b'{'|b'}'|b'['|b']')
}

pub open spec fn enter(s: State, g: Goal, run: Run, from: RunFrom, use_rule: UseRule, fuel: nat) -> Out<nat>
    decreases fuel
{
    if fuel == 0 { None } else {
        and_then(read(s,fuel), |s:State, x:Symbol|
            if x.op == b'?' {
                argument(s, |s:State| enter(s,g,run,from,use_rule,(fuel-1) as nat))
            } else if family_op(x.op) { use_rule(s,x.op,x.number,g,true,run,from,fuel) }
            else { None })
    }
}

pub open spec fn expression(s: State, g: Goal, use_rule: UseRule, find: FindRule, fuel: nat) -> Out<nat>
    decreases fuel, 1nat
{
    and_then(read(s,fuel), |s:State, x:Symbol| from_symbol(s,x,g,use_rule,find,fuel))
}

pub open spec fn from_symbol(s: State, x: Symbol, g: Goal, use_rule: UseRule, find: FindRule, fuel: nat) -> Out<nat>
    decreases fuel, 0nat
{
    if fuel == 0 { None } else {
        let f = (fuel-1) as nat;
        let run = |s:State,g:Goal| expression(s,g,use_rule,find,f);
        let from = |s:State,x:Symbol,g:Goal| from_symbol(s,x,g,use_rule,find,f);
        dispatch(s, x, g, use_rule, find, run, from, fuel)
    }
}

/// Interpret a symbol using the supplied evaluators for its children.
pub open spec fn dispatch(s: State, x: Symbol, g: Goal, use_rule: UseRule, find: FindRule,
    run: Run, from: RunFrom, fuel: nat) -> Out<nat>
{
    let exact = exact(g);
    match x.op {
        b'?' => argument(s,|s:State| run(s,g)),
        b'.' => match recall(kernel(s).ths,s.recent,s.thms,g) { Some(h) => Some((s,h)), None => None },
        b'*' => and_then(run(s,g), |s:State,h:nat| Some((number_thm(s,h),h))),
        _ => {
            let r = if family_op(x.op) { use_rule(s,x.op,x.number,exact,false,run,from,fuel) }
                else if x.op == b';' { enter(s,exact,run,from,use_rule,fuel) }
                else if x.op == b',' { find(s,exact,run,from,fuel) }
                else { ordinary(s,x,exact,run,fuel) };
            and_then(r, |s:State,h:nat| Some((if noted(x.op) { note(s,h) } else { s },h)))
        },
    }
}

}
