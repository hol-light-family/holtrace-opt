//! Success and refusal at each of the three subgoals of compact conversion.
use holtrace_spec::compact::{derived, eval, goals::Goal, machine::*};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn first(g:Goal) -> Option<Goal> {
    match g {
        Goal::Left(t) | Goal::Right(t) => Some(Goal::Right(t)),
        Goal::Whole(t) => if is_eq(t) { Some(Goal::Right(eq_l(t))) } else { None },
        _ => Some(Goal::Any),
    }
}

pub(crate) open spec fn second(g:Goal,k:State,a:nat) -> Option<Goal> {
    let t=concl(k,a);
    if !is_eq(t) { None }
    else if g is Right { Some(Goal::Right(eq_l(t))) }
    else { Some(Goal::Left(eq_l(t))) }
}

pub(crate) open spec fn last(g:Goal,k:State,b:nat) -> Out<Goal> {
    let t=concl(k,b);
    if !is_eq(t) { None }
    else { match g {
        Goal::Right(_) => Some((k,Goal::Left(eq_l(t)))),
        Goal::Whole(v) => eval::eq_goal(k,eq_r(t),eq_r(v)),
        _ => Some((k,Goal::Left(eq_r(t)))),
    }}
}

pub(crate) open spec fn third_result(g:Goal,k:State,a:nat,b:nat,run:eval::Run) -> Out<nat> {
    match last(g,k,b) {
        Some((k,q)) => match run(k,q) {
            Some((k,d)) => if g is Right { derived::conv(k,d,b,a) } else { derived::conv(k,a,b,d) },
            _ => None,
        },
        _ => None,
    }
}

pub(crate) open spec fn second_result(g:Goal,k:State,a:nat,run:eval::Run) -> Out<nat> {
    match second(g,k,a) {
        Some(q) => match run(k,q) {
            Some((k,b)) => third_result(g,k,a,b,run),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) open spec fn result(g:Goal,s:State,run:eval::Run) -> Out<nat> {
    match first(g) {
        Some(q) => match run(s,q) {
            Some((k,a)) => second_result(g,k,a,run), _ => None,
        },
        _ => None,
    }
}

pub(crate) proof fn agrees(s:State,g:Goal,run:eval::Run)
    ensures result(g,s,run)==eval::conversion(s,g,run)
{
    hide(derived::conv); hide(kernel); hide(equation);
    reveal(second_result); reveal(third_result);
    match g { Goal::Right(_) => {}, Goal::Whole(_) => {}, _ => {} }
}

}
