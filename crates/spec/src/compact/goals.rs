//! Goals, the knowledge about a theorem before its proof is read, and recall, the
//! search for an earlier theorem that fits a goal.
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

/// Knowledge about a theorem. `Form` fixes the conclusion up to the names of bound
/// variables. The format reference calls it *shape*.
pub enum Goal { Any, Left(Tm), Right(Tm), Whole(Tm), Form(Tm) }
/// The part of a conclusion that recall compares
pub enum Side { Left, Right, Statement }

/// Every rule except recall treats `Form` as no knowledge.
pub open spec fn exact(g: Goal) -> Goal {
    match g { Goal::Form(_) => Goal::Any, _ => g }
}

/// t contains an abstraction.
pub open spec fn has_abs(t: Tm) -> bool
    decreases t
{
    match t { Tm::Abs(..) => true, Tm::Comb(f,x) => has_abs(*f) || has_abs(*x), _ => false }
}

/// Hypotheses carry canonical, nameless binders in compact replay.
pub open spec fn hypothesis(t: Tm) -> Goal {
    if has_abs(t) { Goal::Form(t) } else { Goal::Whole(t) }
}

/// The conclusion c fits the goal.
pub open spec fn agrees(g: Goal, c: Tm) -> bool {
    match g {
        Goal::Any => true,
        Goal::Left(t) => is_eq(c) && eq_l(c) == t,
        Goal::Right(t) => is_eq(c) && eq_r(c) == t,
        Goal::Whole(t) => c == t, Goal::Form(t) => nameless(c) == nameless(t),
    }
}

/// The part to search for. The flag asks for a match up to the names of bound
/// variables. For an equation, it is the left side.
pub open spec fn key(g: Goal) -> Option<(Side, Tm, bool)> {
    match g {
        Goal::Any => None,
        Goal::Left(t) => Some((Side::Left,t,false)), Goal::Right(t) => Some((Side::Right,t,false)),
        Goal::Whole(t) | Goal::Form(t) =>
            if is_eq(t) { Some((Side::Left,eq_l(t),g is Form)) }
            else { Some((Side::Statement,t,g is Form)) },
    }
}

/// The conclusion c has this part.
pub open spec fn matches_key(c: Tm, s: Side, t: Tm, form: bool) -> bool {
    let value = match s {
        Side::Left if is_eq(c) => Some(eq_l(c)),
        Side::Right if is_eq(c) => Some(eq_r(c)),
        Side::Statement if !is_eq(c) => Some(c), _ => None,
    };
    match value { None => false, Some(v) => if form { nameless(v) == nameless(t) } else { v == t } }
}

/// The latest theorem with the key of g, if it also fits g. Earlier ones are not
/// tried.
pub open spec fn candidate(ths: Seq<Thm>, ids: Seq<nat>, g: Goal) -> Option<nat>
    decreases ids.len()
{
    if ids.len() == 0 { None } else {
        let h = ids.last();
        match key(g) {
            Some((side,t,form)) if h < ths.len() && matches_key(ths[h as int].c,side,t,form) =>
                if agrees(g,ths[h as int].c) { Some(h) } else { None },
            _ => candidate(ths,ids.drop_last(),g),
        }
    }
}

/// The symbol `.`: recent theorems first, and then the numbered ones
pub open spec fn recall(ths: Seq<Thm>, recent: Seq<nat>, numbered: Seq<nat>, g: Goal) -> Option<nat> {
    match candidate(ths,recent,g) { Some(h) => Some(h), None => candidate(ths,numbered,g) }
}

pub proof fn candidate_agrees(ths: Seq<Thm>, ids: Seq<nat>, g: Goal)
    ensures match candidate(ths,ids,g) {
        Some(h) => h < ths.len() && ids.contains(h) && agrees(g,ths[h as int].c), None => true
    }
    decreases ids.len()
{
    if ids.len() > 0 {
        candidate_agrees(ths,ids.drop_last(),g);
        assert(ids == ids.drop_last().push(ids.last()));
    }
}

}
