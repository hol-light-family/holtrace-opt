use super::*;
use super::capture::{capture, Subject};
use super::registry::{Rule, Rules};
use crate::compact::goals::Goal;

fn variable(a: &mut Arena, name: &[u8], ty: u32) -> u32 {
    let n = a.name(name.to_vec()).unwrap();
    a.mk_tm(TmNode::Var(n, ty), ty).unwrap()
}

#[test]
fn registration_replaces_an_alpha_path_and_keeps_the_latest_binder_names() {
    let mut a = Arena::new().unwrap();
    let ty = a.bool_id;
    let x = variable(&mut a, b"x", ty);
    let y = variable(&mut a, b"y", ty);
    let first = a.mk_abs(x, x).unwrap();
    let second = a.mk_abs(y, y).unwrap();
    let mut rules = Rules::new();
    rules.enter(&a, Rule { op: b'j', count: 0, lemma: 3 }, first, Goal::Whole(first));
    assert_eq!(rules.select(&a, Goal::Whole(first)).unwrap().lemma, 3);
    rules.enter(&a, Rule { op: b'j', count: 0, lemma: 7 }, second, Goal::Whole(second));
    assert!(rules.select(&a, Goal::Whole(first)).is_none());
    assert_eq!(rules.select(&a, Goal::Whole(second)).unwrap().lemma, 7);
}

#[test]
fn capture_under_a_binder_distinguishes_named_and_form_subjects() {
    let mut a = Arena::new().unwrap();
    let ty = a.bool_id;
    let x = variable(&mut a, b"x", ty);
    let y = variable(&mut a, b"y", ty);
    let z = variable(&mut a, b"z", ty);
    let pattern = a.mk_abs(x, z).unwrap();
    let subject = a.mk_abs(y, y).unwrap();
    let mut env = Vec::new();
    let mut bound = Vec::new();
    let mut values = Values::new();
    assert!(!capture(&a, pattern, Subject { term: subject, form: true }, &mut env, &mut bound, &mut values));
    assert!(capture(&a, pattern, Subject { term: subject, form: false }, &mut env, &mut bound, &mut values));
    assert_eq!(values.get(&a, z), Some(y));
}

#[test]
fn wildcard_skips_shared_goal_subtrees() {
    let mut a = Arena::new().unwrap();
    let ty = a.bool_id;
    let x = variable(&mut a, b"x", ty);
    let repeated = a.mk_eq(x, x).unwrap();
    let conclusion = a.mk_eq(repeated, repeated).unwrap();

    let mut rules = Rules::new();
    rules.enter(&a, Rule { op: b'j', count: 0, lemma: 1 }, repeated, Goal::Left(x));
    rules.enter(&a, Rule { op: b'j', count: 0, lemma: 2 }, conclusion, Goal::Left(repeated));

    let mut shared = x;
    for _ in 0..40 {
        shared = a.mk_eq(shared, shared).unwrap();
    }
    assert_eq!(rules.select(&a, Goal::Left(shared)).unwrap().lemma, 2);

    let different = a.mk_eq(shared, x).unwrap();
    assert_eq!(rules.select(&a, Goal::Left(different)).unwrap().lemma, 1);
}
