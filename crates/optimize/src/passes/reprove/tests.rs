//! Tests of the driver, with theories about equations with equal sides.

use super::*;
use crate::testing::run;
use inspect::{Rule, Tm};

/// `t = t` for a t like `f (f x)`, proved in some way.
struct Toy {
    /// the variable that it is about
    letter: &'static str,
    prove: fn(&mut Steps, Thm, Tm) -> Result<Thm>,
}

impl Theory for Toy {
    type Goal = (Thm, Tm);
    const TRIED: &'static str = "tried";
    const PROVED: &'static str = "proved";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<(Thm, Tm)> {
        let (l, r) = s.dest_eq(s.concl(i))?;
        let x = var(s, self.letter);
        (l == r && s.is_free(x, l)).then_some((i, l))
    }
    fn prove(&mut self, s: &mut Steps, &(i, t): &(Thm, Tm)) -> Result<Thm> {
        (self.prove)(s, i, t)
    }
}

/// A pass with toy theories.
macro_rules! toy {
    ($prove:expr) => { toy!("x", $prove) };
    ($($letter:expr, $prove:expr);+) => {
        Reprove {
            name: "toy",
            about: "",
            theories: &[$(|_, _, _| Ok(Some(Box::new(Toy { letter: $letter, prove: $prove })))),+],
        }
    };
}

/// A variable of type bool, and one for functions on it.
fn var(p: &mut Proof, name: &str) -> Tm {
    let (n, ty) = (p.name(name), p.bool_ty);
    p.var(n, ty)
}
fn function(p: &mut Proof) -> Tm {
    let (n, ty) = (p.name("f"), p.bool_ty);
    let ty = p.fun_ty(ty, ty);
    p.var(n, ty)
}

/// `t = t` where t is `f (f (.. x))` with 1000 times f. It is proved from
/// itself `n` times. The proofs of the first k steps belong to step k only, but
/// for one REFL.
fn from_itself(p: &mut Proof, x: Tm, n: usize) -> Thm {
    let f = function(p);
    let t = (0..1000).fold(x, |t, _| p.app(f, t));
    let th = p.refl(t).unwrap();
    longer(p, th, n)
}

/// The same theorem in n + 1 more steps.
fn longer(p: &mut Proof, th: Thm, n: usize) -> Thm {
    let same = p.refl(p.concl(th)).unwrap();
    (0..n).fold(th, |th, _| p.infer(Rule::EqMp, &[same, th]).unwrap())
}

/// This theorem for each letter.
fn long_winded(letters: &[&str], n: usize) -> (Proof, Outline) {
    let mut p = Proof::new();
    let mut o = Outline::default();
    for letter in letters {
        let x = var(&mut p, letter);
        o.named.push((from_itself(&mut p, x, n), letter.to_string()));
    }
    (p, o)
}

/// Runs a pass on this proof: the inferences before and after, how often the
/// theory was tried, and how many proofs it has replaced.
fn try_on(pass: &Reprove, p: &Proof, o: &Outline) -> (Thm, Thm, u64, u64) {
    let mut cx = Context::new(pass);
    let mut p = p.clone();
    let before = p.len();
    let new = pass.run(&mut p, o, &mut cx).unwrap();
    let after = crate::pipeline::State::new(&p, &new).unwrap().proof.len();
    let count = |s| cx.counts.0.get(s).copied().unwrap_or(0);
    (before, after, count("tried"), count("proved"))
}

#[test]
fn a_shorter_proof_replaces_the_old_one() {
    let pass = toy!(|s, _, t| s.refl(t));
    let (p, o) = long_winded(&["x"], 1000);
    assert_eq!(try_on(&pass, &p, &o), (1002, 1, 1, 1));
    run(&pass, &mut Context::new(&pass), &p, &o);
    // fewer inferences than `min_size`
    let (p, o) = long_winded(&["x"], 20);
    assert_eq!(try_on(&pass, &p, &o), (22, 22, 0, 0));
}

#[test]
fn what_a_theory_gets_wrong_changes_nothing() {
    let (p, o) = long_winded(&["x"], 1000);
    let another_statement = toy!(|s, _, _| {
        let y = var(s, "y");
        s.refl(y)
    });
    let another_hypothesis = toy!(|s, _, t| s.assume_eq(t, t).map(|e| e.thm.unwrap()));
    let itself = toy!(|_, i, _| Ok(i));
    let newer = toy!(|s, i, _| Ok((i + 1).min(s.old - 1)));
    let no_proof = toy!(|_, _, _| Err("no idea".into()));
    for pass in [another_statement, another_hypothesis, itself, newer, no_proof] {
        let (before, after, tried, proved) = try_on(&pass, &p, &o);
        assert_eq!((after, proved), (before, 0));
        assert!(tried > 0);
    }
}

/// Every step of the old proof is a theorem that could be tried.
#[test]
fn few_parts_of_a_proof_are_tried_after_a_failure() {
    let (p, o) = long_winded(&["x"], 2000);
    let (_, _, tried, _) = try_on(&toy!(|_, _, _| Err("no idea".into())), &p, &o);
    // from 2000 down to 64 inferences in steps of 10%
    assert!((30..36).contains(&tried), "{tried}");
    let endless = toy!(|s, _, t| {
        let mut th = s.refl(t)?;
        loop {
            th = s.refl(s.concl(th))?;
        }
    });
    let (before, after, tried, _) = try_on(&endless, &p, &o);
    assert_eq!((before, tried), (after, 5));
}

/// The statement for the variable y, in 1002 shared steps.
fn law(s: &mut Steps) -> Result<Thm> {
    let sharing = s.set_sharing(true);
    let (f, y) = (function(s), var(s, "y"));
    let (f, mut th) = (s.refl(f)?, s.refl(y)?);
    for _ in 0..1000 {
        th = s.infer(Rule::Comb, &[f, th])?;
    }
    s.set_sharing(sharing);
    Ok(th)
}

/// The same in one shared step.
fn short_law(s: &mut Steps) -> Result<Thm> {
    let sharing = s.set_sharing(true);
    let (f, y) = (function(s), var(s, "y"));
    let t = (0..1000).fold(y, |t, _| s.app(f, t));
    let th = s.refl(t)?;
    s.set_sharing(sharing);
    Ok(th)
}

/// The statement for another variable, in one more step.
fn by_law(s: &mut Steps, x: &str) -> Result<Thm> {
    let law = law(s)?;
    instance(s, law, x)
}
fn instance(s: &mut Steps, law: Thm, x: &str) -> Result<Thm> {
    let (x, y) = (var(s, x), var(s, "y"));
    s.infer(Rule::Inst, &[law, y, x])
}

#[test]
fn laws_must_save_more_than_they_cost() {
    let replaced = |pass: &Reprove, n: usize, letters: &[&str]| {
        let (p, o) = long_winded(letters, n);
        try_on(pass, &p, &o).3
    };
    // the old proof has two steps more, and the new one takes one
    let enough = WORTH as usize * 1002;
    let one = toy!("u", |s, _, _| by_law(s, "u"));
    assert_eq!((replaced(&one, enough, &["u"]), replaced(&one, enough - 1, &["u"])), (1, 0));
    // two theories that share a law, each of which saves too little for it
    let two = toy!("u", |s, _, _| by_law(s, "u"); "v", |s, _, _| by_law(s, "v"));
    assert_eq!((replaced(&two, enough / 2, &["u", "v"]), replaced(&two, enough / 2 - 1, &["u", "v"])), (2, 0));

    // the law costs nothing if the old proof has it
    let (mut p, mut o) = long_winded(&["u"], 100);
    assert_eq!(try_on(&one, &p, &o).3, 0);
    let th = law(&mut Steps::new(&mut p)).unwrap();
    o.named.push((th, "law".into()));
    assert_eq!(try_on(&one, &p, &o).3, 1);
}

/// The first theory proves nothing, and has the law in 1002 steps.
#[test]
fn a_theory_does_not_use_what_another_one_has_made() {
    let first: Open = |s, _, _| {
        law(s)?;
        Ok(Some(Box::new(Toy { letter: "z", prove: |_, _, _| Err("no idea".into()) })))
    };
    let second: Open = |_, _, _| {
        let prove = |s: &mut Steps, _: Thm, _: Tm| short_law(s).and_then(|law| instance(s, law, "u"));
        Ok(Some(Box::new(Toy { letter: "u", prove })))
    };
    let (p, o) = long_winded(&["u"], 100);
    for theories in [vec![second], vec![first, second]] {
        let pass = Reprove { name: "toy", about: "", theories: theories.leak() };
        assert_eq!(try_on(&pass, &p, &o), (102, 2, 1, 1));
    }
}

/// Five theorems about `f (f (.. (g x)))` with another g each time. All but the
/// first one come from the same theorem, which takes `common + 2` steps. The
/// first two have 202 other steps in common. Then there are 104 steps for each
/// of these two, and 102 for each of the last three.
fn with_common_parts(common: usize) -> (Proof, Outline) {
    let mut p = Proof::new();
    let mut o = Outline::default();
    let (x, y) = (var(&mut p, "x"), var(&mut p, "y"));
    let all = from_itself(&mut p, y, common);
    let same = p.refl(p.concl(all)).unwrap();
    let same = longer(&mut p, same, 200);
    for n in 0..5 {
        let (g, ty) = (p.name(&format!("g{n}")), p.bool_ty);
        let ty = p.fun_ty(ty, ty);
        let g = p.var(g, ty);
        let gx = p.app(g, x);
        let mut th = if n == 0 {
            let f = function(&mut p);
            let t = (0..1000).fold(gx, |t, _| p.app(f, t));
            p.refl(t).unwrap()
        } else {
            p.inst(all, &[(y, gx)]).unwrap()
        };
        if n < 2 {
            let same = p.inst(same, &[(y, gx)]).unwrap();
            th = p.eq_mp(same, th).unwrap();
        }
        o.named.push((longer(&mut p, th, 100), n.to_string()));
    }
    (p, o)
}

/// `t = t` for a t like `f (f (.. (g x)))`, in n + 1 steps, and one that all
/// such proofs share.
fn step_by_step(s: &mut Steps, t: Tm, n: usize) -> Result<Thm> {
    let inside = (0..n).fold(t, |t, _| match s.term(t) {
        inspect::Term::App { arg, .. } => arg,
        _ => unreachable!(),
    });
    let f = function(s);
    let (f, th) = (s.refl(f)?, s.refl(inside)?);
    (0..n).try_fold(th, |th, _| s.infer(Rule::Comb, &[f, th]))
}

#[test]
fn proofs_with_common_parts_are_replaced_together() {
    // a new proof costs 501 steps, and one that all share
    let pass = toy!(|s, _, t| step_by_step(s, t, 500));
    // The first theorem keeps its old proof. One step of it is left, because
    // rebuilding a proof drops steps that change nothing.
    for (common, new, replaced) in [(1500, 1500 + 718, 0), (1597, 1597 + 718, 0), (2000, 4 * 501 + 1 + 1, 4)] {
        let (p, o) = with_common_parts(common);
        run(&pass, &mut Context::new(&pass), &p, &o);
        let old = crate::pipeline::State::new(&p, &o).unwrap().proof.len();
        assert_eq!(old, common as Thm + 718);
        let (_, after, tried, proved) = try_on(&pass, &p, &o);
        assert_eq!((after, tried, proved), (new, 5, replaced));
    }
}
