//! Tests of the pipeline with passes that do what a pass should not do.

use crate::config::Config;
use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::passes::tidy::Tidy;
use crate::pipeline::{memory_mb, Pipeline, Report, State};
use inspect::{Proof, Result, Thm};
use std::time::Instant;

/// A pass that `f` implements. It gets the first named theorem and returns
/// another proof of it.
struct Fake {
    name: &'static str,
    f: fn(&mut Proof, Thm) -> Result<Thm>,
}

impl Pass for Fake {
    fn name(&self) -> &'static str {
        self.name
    }
    fn about(&self) -> &'static str {
        "for tests"
    }
    fn memory(&self) -> f64 {
        // more than there is, if anybody asks
        if self.name == "greedy" {
            1e9
        } else {
            1.0
        }
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let mut new = Tidy.run(p, o, cx)?;
        new.named[0].0 = (self.f)(p, new.named[0].0)?;
        Ok(new)
    }
}

/// Configurations can use these passes in tests.
pub const FAKES: &[&dyn Pass] = &[
    &Fake { name: "longer", f: |p, th| detour(p, th, 100) },
    &Fake { name: "shorter", f: |p, th| shorten(p, th, 10) },
    &Fake { name: "much shorter", f: |p, th| shorten(p, th, 20) },
    &Fake { name: "greedy", f: |_, th| Ok(th) },
    &Fake { name: "panics", f: |_, _| panic!("this is a test") },
    &Fake { name: "large terms", f: with_large_terms },
    &Fake { name: "long comparison", f: with_a_long_comparison },
];

/// The same theorem, in `n` more steps and a REFL.
fn detour(p: &mut Proof, th: Thm, n: usize) -> Result<Thm> {
    let same = p.refl(p.concl(th))?;
    (0..n).try_fold(th, |th, _| p.eq_mp(same, th))
}

/// The theorem of [`long_winded`] with at most 51 - `n` steps after ASSUME.
fn shorten(p: &mut Proof, _: Thm, n: usize) -> Result<Thm> {
    let name = p.name("x");
    let x = p.var(name, p.bool_ty);
    let th = p.assume(x)?;
    detour(p, th, 50 - n)
}

/// The same theorem in five more steps. One of them is an INST that walks
/// 2^26 nodes.
fn with_large_terms(p: &mut Proof, th: Thm) -> Result<Thm> {
    let [x, y] = ["x", "y"].map(|s| {
        let n = p.name(s);
        p.var(n, p.bool_ty)
    });
    let t = (0..24).fold(x, |t, _| p.eq(t, t));
    let large = p.refl(t)?;
    let large = p.inst(large, &[(x, y)])?;
    let e = p.deduct(large, th)?;
    p.eq_mp(e, large)
}

/// The same theorem in five more steps. One of them compares `\x. t` with
/// `\y. t'`, which have almost 2^26 nodes each.
fn with_a_long_comparison(p: &mut Proof, th: Thm) -> Result<Thm> {
    let [a, b] = ["x", "y"].map(|s| {
        let n = p.name(s);
        let v = p.var(n, p.bool_ty);
        let t = (0..24).fold(v, |t, _| p.eq(t, t));
        let t = p.abs(v, t);
        p.refl(t)
    });
    let same = p.trans(a?, b?)?;
    let e = p.deduct(same, th)?;
    p.eq_mp(e, same)
}

/// `x |- x` in 52 steps; one is needed.
fn long_winded() -> State {
    let mut p = Proof::new();
    let n = p.name("x");
    let x = p.var(n, p.bool_ty);
    let th = p.assume(x).unwrap();
    let th = detour(&mut p, th, 50).unwrap();
    State::new(&p, &Outline { named: vec![(th, "x".into())], ..Outline::default() }).unwrap()
}

/// The number of inferences at the end.
fn run(steps: &str, change: impl Fn(&mut Config)) -> (u64, Vec<Report>) {
    let mut config = Config::parse(&format!("steps = [{steps}]")).unwrap();
    change(&mut config);
    let (s, reports) = Pipeline::new(&config, Instant::now(), &|_| ()).run(long_winded());
    assert_eq!(s.size.inferences, s.proof.len() as u64);
    (s.size.inferences, reports)
}

#[test]
fn a_longer_proof_is_dropped() {
    let (n, reports) = run("\"tidy\"", |_| ());
    assert!(n == 1 && reports[0].used, "{n}");
    let (n, reports) = run("\"tidy\", \"longer\"", |_| ());
    assert_eq!((n, reports[1].used, reports[1].after.inferences), (1, false, 102));
    // in a group, the next pass gets it; the group is judged at the end
    let (n, reports) = run("\"tidy\", { together = [\"longer\", \"tidy\"] }, { together = [\"longer\"] }", |_| ());
    let used: Vec<(bool, u64)> = reports.iter().map(|r| (r.used, r.before.inferences)).collect();
    assert_eq!((n, &used[..]), (1, &[(true, 52), (true, 1), (true, 102), (true, 1)][..]));
}

#[test]
fn a_pass_that_panics_changes_nothing() {
    let (n, reports) = run("\"panics\", \"tidy\"", |_| ());
    assert_eq!((n, reports[0].used), (1, false));
    assert_eq!(reports[0].error.as_deref(), Some("internal error: this is a test"));
    assert!(reports[1].used && reports[1].error.is_none());
}

/// The result has fewer inferences than the input.
#[test]
fn terms_that_are_too_large_as_trees_are_refused() {
    let (n, reports) = run("\"large terms\"", |_| ());
    assert_eq!((n, reports[0].used), (52, false));
    assert!(reports[0].error.as_ref().is_some_and(|e| e.contains("too large")));
    let (n, reports) = run("\"large terms\"", |c| (c.walk_factor, c.replay_factor) = (1000.0, 1000.0));
    assert!(n < 10 && reports[0].used, "{n}");
}

#[test]
fn a_result_that_takes_too_long_to_replay_is_refused() {
    let (n, reports) = run("\"long comparison\"", |_| ());
    assert_eq!((n, reports[0].used), (52, false));
    assert!(reports[0].error.as_ref().is_some_and(|e| e.contains("too long")));
    let (n, reports) = run("\"long comparison\"", |c| c.replay_factor = 1000.0);
    assert!(n < 10 && reports[0].used, "{n}");
    let size = reports[0].after;
    assert!(size.compared > 1 << 25 && size.walk == 0, "{size:?}");
}

#[test]
fn the_best_branch_counts() {
    let branches = ["\"tidy\"", "\"longer\"", "\"panics\""];
    for threads in [1, 3] {
        for k in 0..3 {
            let [a, b, c] = [0, 1, 2].map(|i| branches[(i + k) % 3]);
            let (n, reports) = run(&format!("{{ best_of = [[{a}], [{b}], [{c}]] }}"), |config| config.threads = threads);
            assert_eq!((n, reports.len()), (1, 3), "{threads} threads, {a} first");
        }
        let (n, _) = run("\"tidy\", { best_of = [[\"longer\"], [\"panics\"]] }", |config| config.threads = threads);
        assert_eq!(n, 1);
    }
}

/// Both branches improve the proof, and the better one is taken.
#[test]
fn the_better_of_two_improvements_counts() {
    for order in ["[\"shorter\"], [\"much shorter\"]", "[\"much shorter\"], [\"shorter\"]"] {
        for threads in [1, 2] {
            let (n, _) = run(&format!("{{ best_of = [{order}] }}"), |c| c.threads = threads);
            assert_eq!(n, 32, "{order}, {threads} threads");
        }
    }
}

#[test]
fn steps_are_repeated() {
    let (_, reports) = run("{ pass = \"longer\", repeat = 3 }", |_| ());
    assert_eq!(reports.len(), 3);
    let (n, reports) = run("{ pass = \"tidy\", until = \"fixpoint\" }", |_| ());
    assert_eq!((n, reports.len()), (1, 2));
}

#[test]
fn the_time_limit_ends_the_run_and_is_reported() {
    let steps = "steps = [\"tidy\", \"tidy\"]";
    for (seconds, passes) in [(0.0, 2), (1e-9, 0)] {
        let mut config = Config::parse(steps).unwrap();
        config.seconds = seconds;
        let pipeline = Pipeline::new(&config, Instant::now(), &|_| ());
        let (_, reports) = pipeline.run(long_winded());
        assert_eq!((reports.len(), pipeline.limit_reached()), (passes, passes == 0));
    }
}

#[test]
fn no_pass_runs_above_the_memory_limit() {
    if memory_mb().is_some() {
        let (n, reports) = run("\"tidy\"", |c| c.memory_mb = 1);
        assert_eq!((n, reports.len()), (52, 0));
        let (n, _) = run("\"tidy\"", |c| c.memory_mb = 1 << 30);
        assert_eq!(n, 1);
    }
}

#[test]
fn a_pass_without_enough_memory_is_left_out() {
    if memory_mb().is_some() {
        for limit in [0, 1 << 30] {
            let (n, reports) = run("\"greedy\", \"tidy\"", |c| c.memory_mb = limit);
            assert_eq!((n, reports.len()), (1, 2));
            assert!(reports[0].error.as_ref().is_some_and(|e| e.contains("too little memory")));
        }
    }
}
