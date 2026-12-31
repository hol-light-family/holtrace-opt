use super::*;
use crate::testing::{count, fuzz, run};

#[test]
fn keeps_random_proofs_right() {
    fuzz(&Lift, 0..3000, 150, 0);
    fuzz(&Lift, 0..60, 2000, 0);
}

/// Two instances of |- (\x. x) x = x that only rename x.
#[test]
fn states_lemmas_with_the_names_of_their_users() {
    let mut p = Proof::new();
    let (b, x) = (p.bool_ty, p.name("x"));
    let x = p.var(x, b);
    let id = p.abs(x, x);
    let redex = p.app(id, x);
    let general = p.beta(redex).unwrap();
    let mut instance = |s: &str| {
        let n = p.name(s);
        let v = p.var(n, b);
        p.inst(general, &[(x, v)]).unwrap()
    };
    let (i, j) = (instance("y"), instance("z"));
    // two uses of the lemma: it can take the name of one of them
    let th = p.deduct(i, j).unwrap();
    let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
    let (before, after) = run(&Lift, &mut Context::new(&Lift), &p, &o);
    assert_eq!((before.proof.len(), after.proof.len()), (4, 3));

    // with the lemma proved twice, both copies take the names of their user
    let y = p.name("y");
    let y = p.var(y, b);
    let id2 = p.abs(y, y);
    let redex = p.app(id2, y);
    let other = p.beta(redex).unwrap();
    let z = p.name("z");
    let z = p.var(z, b);
    let j = p.inst(other, &[(y, z)]).unwrap();
    let th = p.deduct(i, j).unwrap();
    let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
    let (before, after) = run(&Lift, &mut Context::new(&Lift), &p, &o);
    assert_eq!((before.proof.len(), after.proof.len()), (5, 3));
    assert_eq!(count(&after.proof, Rule::Inst), 0);
}

/// Two instances joined by a rule become one instance of the joined lemmas.
#[test]
fn merges_two_instances() {
    let mut p = Proof::new();
    let b = p.bool_ty;
    let mut var = |s: &str| {
        let n = p.name(s);
        p.var(n, b)
    };
    let (x, y, u, v) = (var("x"), var("y"), var("u"), var("v"));
    let mut instances = vec![];
    for (x, t) in [(x, u), (y, v)] {
        let id = p.abs(x, x);
        let redex = p.app(id, x);
        let lemma = p.beta(redex).unwrap();
        let t = p.eq(t, t);
        instances.push(p.inst(lemma, &[(x, t)]).unwrap());
    }
    let th = p.deduct(instances[0], instances[1]).unwrap();
    let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
    let (before, after) = run(&Lift, &mut Context::new(&Lift), &p, &o);
    assert_eq!((before.proof.len(), after.proof.len()), (5, 4));
    assert_eq!(count(&after.proof, Rule::Inst), 1);
}
