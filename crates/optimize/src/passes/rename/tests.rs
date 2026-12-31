use super::*;
use crate::testing::{count, fuzz, run};

#[test]
fn keeps_random_proofs_right() {
    fuzz(&Rename, 0..3000, 150, 0);
    fuzz(&Rename, 0..60, 2000, 0);
}

/// A lemma about x with x := y and x := z, for a theorem that keeps y and z
#[test]
fn states_a_lemma_with_the_name_of_its_user() {
    let mut p = Proof::new();
    let b = p.bool_ty;
    let [x, y, z] = ["x", "y", "z"].map(|s| {
        let n = p.name(s);
        p.var(n, b)
    });
    let id = p.abs(x, x);
    let redex = p.app(id, x);
    let general = p.beta(redex).unwrap();
    let i = p.inst(general, &[(x, y)]).unwrap();
    let j = p.inst(general, &[(x, z)]).unwrap();
    let th = p.deduct(i, j).unwrap();
    let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
    let (before, after) = run(&Rename, &mut Context::new(&Rename), &p, &o);
    // one of the two users can have its way
    assert_eq!((count(&before.proof, Rule::Inst), count(&after.proof, Rule::Inst)), (2, 1));
}

/// A binder must not catch a variable with a new name: `\y. x` with x := y.
#[test]
fn does_not_let_a_binder_catch_a_name() {
    let mut p = Proof::new();
    let b = p.bool_ty;
    let [x, y] = ["x", "y"].map(|s| {
        let n = p.name(s);
        p.var(n, b)
    });
    let f = p.abs(y, x);
    let general = p.refl(f).unwrap();
    let th = p.inst(general, &[(x, y)]).unwrap();
    let o = Outline { named: vec![(th, "th".into())], ..Outline::default() };
    run(&Rename, &mut Context::new(&Rename), &p, &o);
}
