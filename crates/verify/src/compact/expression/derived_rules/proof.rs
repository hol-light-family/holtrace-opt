//! Relate each failed conversion subgoal to the compact evaluator.
use super::*;

verus! {

pub(super) proof fn conversion_result(s:machine::State,x:Symbol,g:model::Goal,f:nat)
    requires x.op==b'x'
    ensures ordinary(s,x,g,f)==rule::result(g,s,run_child((f-1) as nat))
{
    hide(eval::expression); hide(eval::conversion); hide(rule::result);
    rule::agrees(s,g,run_child((f-1) as nat));
}

pub(super) open spec fn child_run(s:machine::State,g:model::Goal,f:nat)->machine::Out<nat> {
    eval::expression(s,g,family(),find_rule(),(f-1) as nat)
}

pub(super) proof fn conversion_first_goal(s:machine::State,x:Symbol,g:model::Goal,
    f:nat)
    requires x.op==b'x',
        rule::first(g) is None
    ensures ordinary(s,x,g,f) is None
{
    hide(eval::expression); hide(derived::conv); hide(machine::equation); hide(machine::kernel);
    conversion_result(s,x,g,f);
}

pub(super) proof fn conversion_first_proof(s:machine::State,x:Symbol,g:model::Goal,
    first:model::Goal,
    f:nat)
    requires x.op==b'x',
        rule::first(g)==Some(first),
        child_run(s,first,f) is None
    ensures ordinary(s,x,g,f) is None
{
    hide(eval::expression); hide(derived::conv); hide(machine::equation); hide(machine::kernel);
    conversion_result(s,x,g,f);
}

pub(super) proof fn conversion_second_goal(s:machine::State,x:Symbol,g:model::Goal,
    first:model::Goal,
    child:machine::State,
    a:nat,
    f:nat)
    requires x.op==b'x',
        rule::first(g)==Some(first),
        child_run(s,first,f)==Some((child,a)),
        rule::second(g,child,a) is None
    ensures ordinary(s,x,g,f) is None
{
    hide(eval::expression); hide(derived::conv); hide(machine::equation); hide(machine::kernel);
    conversion_result(s,x,g,f);
}

pub(super) proof fn conversion_second_proof(s:machine::State,x:Symbol,g:model::Goal,
    first:model::Goal,
    child:machine::State,
    a:nat,
    second:model::Goal,
    f:nat)
    requires x.op==b'x',
        rule::first(g)==Some(first),
        child_run(s,first,f)==Some((child,a)),
        rule::second(g,child,a)==Some(second),
        child_run(child,second,f) is None
    ensures ordinary(s,x,g,f) is None
{
    hide(eval::expression); hide(derived::conv); hide(machine::equation); hide(machine::kernel);
    conversion_result(s,x,g,f);
}

}
