use super::*;
use crate::testing::{fuzz, random_proof, run};

#[test]
fn keeps_random_proofs_right() {
    fuzz(&Pick, 0..1500, 150, 0);
    fuzz(&Pick, 0..60, 2000, 0);
}

fn vars(p: &mut Proof, names: &[&str]) -> Vec<Tm> {
    let ty = p.bool_ty;
    names.iter().map(|s| (p.name(s), ty)).collect::<Vec<_>>().into_iter().map(|(n, y)| p.var(n, y)).collect()
}

/// a = b, b = c, c = d give a = d in three steps and b = d in two, and the
/// first can use the second.
#[test]
fn finds_steps_that_no_proof_has() {
    let mut p = Proof::new();
    let v = vars(&mut p, &["a", "b", "c", "d"]);
    let mut link = |i: usize, j: usize| {
        let e = p.eq(v[i], v[j]);
        p.assume(e).unwrap()
    };
    let (ab, bc, cd) = (link(0, 1), link(1, 2), link(2, 3));
    let ac = p.trans(ab, bc).unwrap();
    let ad = p.trans(ac, cd).unwrap();
    let bd = p.trans(bc, cd).unwrap();
    let o = Outline { named: vec![(ad, "ad".into()), (bd, "bd".into())], ..Outline::default() };
    let (before, after) = run(&Pick, &mut Context::new(&Pick), &p, &o);
    assert_eq!((before.proof.len(), after.proof.len()), (6, 5));
}

/// A shorter version of the same proof as a source usually helps, and a
/// longer one does no harm.
#[test]
fn uses_other_versions() {
    let mut helped = 0;
    for seed in 0..300 {
        let (p, o) = random_proof(seed, 120);
        let long = crate::pipeline::State::new(&p, &o).unwrap();
        let short = long.clone().apply(&crate::passes::share::Share, &mut Context::new(&crate::passes::share::Share)).unwrap();
        for (a, b) in [(&short, &long), (&long, &short)] {
            let mut cx = Context::new(&Pick);
            cx.sources = vec![std::sync::Arc::new(b.clone())];
            let (_, after) = run(&Pick, &mut cx, &a.proof, &a.outline);
            assert!(after.proof.len() <= a.proof.len(), "seed {seed}");
            helped += (after.proof.len() < a.proof.len()) as u32;
        }
    }
    assert!(helped > 100, "{helped}");
}

/// p = b from a hypothesis and |- b = c do not give p = c from the
/// hypothesis p = c, whichever of the two the search looks at first.
#[test]
fn respects_hypotheses() {
    let mut p = Proof::new();
    let v = vars(&mut p, &["p", "x", "q", "r"]);
    let c = v[1];
    let identity = p.abs(c, c);
    let b = p.app(identity, c);
    let mut named = vec![(p.beta(b).unwrap(), "b = c".into())];
    for (l, r) in [(v[0], b), (v[0], c), (v[0], v[2]), (v[0], v[3])] {
        let e = p.eq(l, r);
        named.push((p.assume(e).unwrap(), p.show(e, 50)));
    }
    let o = Outline { named, ..Outline::default() };
    // both choices cost the same, so which one is left is up to chance
    for rounds in 3..30 {
        let mut cx = Context::new(&Pick);
        cx.set("rounds", Value::Int(rounds));
        let (_, after) = run(&Pick, &mut cx, &p, &o);
        assert_eq!(after.proof.len(), 5);
    }
}
