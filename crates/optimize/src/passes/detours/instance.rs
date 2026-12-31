//! Several `INST` and `INST_TYPE` in a row become one of each.

use inspect::{Proof, Thm, Tm, Ty};

/// What an `INST` or an `INST_TYPE` replaces.
pub enum Step {
    Terms(Vec<(Tm, Tm)>),
    Types(Vec<(Ty, Ty)>),
}

/// Fewer steps that do the same to the theorem `th`: first the types, then
/// the terms, if that is possible.
///
/// It is not for `INST [z/x]` and then `INST_TYPE`, if the theorem has two
/// variables `x` whose types become equal. The second one must stay.
pub fn merge(p: &mut Proof, th: Thm, steps: Vec<Step>) -> Vec<Step> {
    let new = types_before_terms(p, &steps);
    let one_kind = steps.iter().all(|s| matches!(s, Step::Terms(_))) || steps.iter().all(|s| matches!(s, Step::Types(_)));
    if one_kind || agree(p, th, &steps, &new) {
        new
    } else {
        steps
    }
}

fn types_before_terms(p: &mut Proof, steps: &[Step]) -> Vec<Step> {
    let (mut types, mut terms) = (vec![], vec![]);
    for step in steps {
        match step {
            Step::Terms(pairs) => {
                for (_, t) in &mut terms {
                    *t = p.subst(pairs, *t);
                }
                add_missing(&mut terms, pairs);
            }
            Step::Types(pairs) => {
                for (v, t) in &mut terms {
                    (*v, *t) = (p.subst_types(pairs, *v), p.subst_types(pairs, *t));
                }
                for (_, y) in &mut types {
                    *y = p.type_subst(pairs, *y);
                }
                add_missing(&mut types, pairs);
            }
        }
    }
    vec![Step::Types(types), Step::Terms(terms)]
}

/// Adds the pairs for variables that are not replaced yet.
fn add_missing(all: &mut Vec<(u32, u32)>, pairs: &[(u32, u32)]) {
    let n = all.len();
    for &pair in pairs {
        if all[..n].iter().all(|x| x.0 != pair.0) {
            all.push(pair);
        }
    }
}

/// Do `a` and `b` the same to the theorem, if they do the same to types?
/// Only its free variables can make a difference.
fn agree(p: &mut Proof, th: Thm, a: &[Step], b: &[Step]) -> bool {
    let (hyps, concl) = p.sequent(th);
    let mut free = vec![];
    for &t in p.hyps(hyps).iter().chain([&concl]) {
        p.free_vars(t, &mut free);
    }
    free.into_iter().all(|v| {
        let (x, y) = (apply(p, a, v), apply(p, b, v));
        p.alpha_eq(x, y)
    })
}

/// The steps on a term.
pub fn apply(p: &mut Proof, steps: &[Step], t: Tm) -> Tm {
    steps.iter().fold(t, |t, step| match step {
        Step::Terms(pairs) => p.subst(pairs, t),
        Step::Types(pairs) => p.subst_types(pairs, t),
    })
}
