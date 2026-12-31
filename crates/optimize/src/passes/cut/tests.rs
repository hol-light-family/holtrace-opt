use super::*;
use crate::pipeline::State;
use crate::testing::{assert_same_theorems, count, random_proof, run};
use inspect::Tm;

/// `|- f (f (.. l)) = f (f (.. r))` with `depth` MK_COMBs around `eq`.
fn wrap(p: &mut Proof, f: Tm, eq: Thm, depth: usize) -> Thm {
    let f = p.refl(f).unwrap();
    (0..depth).fold(eq, |th, _| p.mk_comb(f, th).unwrap())
}

/// The same eight steps on top of three proofs with different rules, and
/// maybe an INST after them.
fn three_proofs(instances: bool) -> (Proof, Outline) {
    let mut p = Proof::new();
    let (a, name) = (p.name("A"), ["x", "y", "z", "f", "g"].map(|s| p.name(s)));
    let a = p.type_var(a);
    let fun = p.fun_ty(a, a);
    let (x, y, z, f, g) = (p.var(name[0], a), p.var(name[1], a), p.var(name[2], a), p.var(name[3], fun), p.var(name[4], fun));
    let (xy, yz) = (p.eq(x, y), p.eq(y, z));
    let (h, k) = (p.assume(xy).unwrap(), p.assume(yz).unwrap());
    let xz = p.trans(h, k).unwrap();
    let zx = p.eq(z, x);
    let l = p.assume(zx).unwrap();
    let yx = p.trans(k, l).unwrap();
    let yy = p.trans(yx, h).unwrap();
    let lam = p.mk_abs(z, h).unwrap();
    let w = p.refl(y).unwrap();
    let app = p.mk_comb(lam, w).unwrap();
    let named: Vec<Thm> = [xz, yy, app].map(|eq| wrap(&mut p, f, eq, 8)).to_vec();
    let named = if instances { named.into_iter().map(|th| p.inst(th, &[(f, g)]).unwrap()).collect() } else { named };
    let named = named.into_iter().enumerate().map(|(i, th)| (th, format!("thm{i}"))).collect();
    (p, Outline { named, ..Outline::default() })
}

#[test]
fn steps_between_different_proofs_become_a_lemma() {
    for instances in [false, true] {
        let (p, o) = three_proofs(instances);
        let mut cx = Context::new(&Cut);
        assert!(cx.set("min_uses", Value::Int(2)));
        let (before, cut) = run(&Cut, &mut cx, &p, &o);
        let (_, after) = run(&super::super::lemmas::Lemmas, &mut Context::new(&super::super::lemmas::Lemmas), &cut.proof, &cut.outline);
        // `app` has one more
        assert_eq!(count(&before.proof, Rule::Comb), 25);
        assert!(count(&after.proof, Rule::Comb) <= 12, "{}", count(&after.proof, Rule::Comb));
        assert!(after.proof.len() < before.proof.len());
    }
}

#[test]
fn keeps_random_proofs_right() {
    for seed in 0..400 {
        let (p, o) = random_proof(seed, 200);
        let mut before = State::new(&p, &o).unwrap();
        let mut cx = Context::new(&Cut);
        assert!(cx.set("min_uses", Value::Int(2)));
        // a low price makes it choose more pieces
        cx.inference_weight = [0.0, 40.0][seed as usize % 2];
        let after = before.apply(&Cut, &mut cx).unwrap();
        assert_same_theorems(&before, &after);
    }
}
