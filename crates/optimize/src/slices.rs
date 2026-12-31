//! Shortens a large proof in slices, many at the same time.
//!
//! Nearly everything that the passes do runs on one thread, and it takes time
//! and memory in proportion to the proof. So a large proof is cut into slices
//! of consecutive inferences, and each becomes a proof of its own:
//!
//! ```text
//!   1: ASSUME p      2: ..      3: ASSUME q  |  4: DEDUCT 1 3      5: ..
//! ```
//!
//! The second slice starts with 1 and 3 as *given* theorems
//! ([`Rule::Given`]), and the first one names them, so that its passes keep
//! them. Every slice has all axioms and definitions before its end. In the
//! end, the slices are copied one after another into a new proof, in which the
//! given theorems are those that the slices before have proved.
//!
//! What it costs: no pass sees two slices together. A lemma that is of use in
//! several slices is proved in each of them. A second round with larger
//! slices finds most of that, because the proof is much shorter by then.
//! Large slices can be cut into small ones themselves, so that the results of
//! the first round are joined in all large slices at the same time.
//!
//! Why it is sound: a given theorem has no proof, but it never gets into the
//! result. There, every inference follows from premises that are there
//! already: the kernel runs it, or takes over what it said in the slice if the
//! premises say exactly the same (see [`inspect::join`]). As after every pass,
//! all inferences are run again before the output gets its name. If a slice came back with something else than it should
//! prove, the result would lack a premise, and the slices would be dropped.
//!
//! The cuts depend on the proof only, not on the number of threads.

use crate::outline::{definitions, restate, Copier, Outline};
use crate::pipeline::State;
use inspect::join::Joiner;
use inspect::util::{in_parallel, mix, with_big_stack, Bits, FastMap, IdTable, NONE};
use inspect::{Proof, Result, Rule, Thm};
use std::ops::Range;

/// A cut may be this share of a slice away from where it should be, to find
/// a place that fewer theorems cross.
const PLAY: f64 = 0.125;

/// The slices of a proof.
pub struct Slices<'a> {
    base: &'a State,
    ranges: Vec<Range<Thm>>,
    /// The last inference that uses each theorem, or the length of the proof
    /// if it is a result or justifies a type definition.
    last_use: Vec<Thm>,
}

impl<'a> Slices<'a> {
    /// Cuts the proof into slices of about `size` inferences on average. All
    /// of them take about the same time, which depends on the terms as well.
    pub fn new(base: &'a State, size: u32) -> Slices<'a> {
        let (p, o) = (&base.proof, &base.outline);
        let mut last_use = vec![0; p.len() as usize];
        for i in 0..p.len() {
            o.premises(p, i).iter().for_each(|&j| last_use[j as usize] = i);
        }
        o.named.iter().for_each(|x| last_use[x.0 as usize] = p.len());
        // Every slice has all earlier definitions, and so the premises of type
        // definitions as given theorems. A pass may use them.
        for i in (0..p.len()).filter(|&i| p.rule(i) == Rule::TypeDef) {
            last_use[o.premises(p, i)[0] as usize] = p.len();
        }
        let ranges = cut(p, &last_use, count(p.len(), size));
        Slices { base, ranges, last_use }
    }

    /// The number of slices.
    pub fn count(&self) -> usize {
        self.ranges.len()
    }

    /// Shortens all slices with `shorten`, `jobs` at a time, and joins them with
    /// `threads`. `shorten` also gets the number of the slice.
    /// `shorten` may give the named theorems other bound names or fewer
    /// hypotheses.
    pub fn shorten(self, jobs: usize, threads: usize, shorten: impl Fn(usize, State) -> State + Sync) -> Result<State> {
        let slices = in_parallel(jobs, self.ranges.iter().cloned().enumerate().collect(), |(k, r)| {
            with_big_stack(|| self.slice(r).map(|s| shorten(k, s)))
        });
        self.join(slices.into_iter().collect::<Result<_>>()?, threads)
    }

    /// One slice as a proof. Named is what later ones or the results need;
    /// the name is the number in the whole proof.
    fn slice(&self, r: Range<Thm>) -> Result<State> {
        let p = &self.base.proof;
        let mut c = Joiner::new(p, Proof::new());
        for i in (0..r.end).filter(|&i| i >= r.start || p.rule(i).is_definition()) {
            line(&mut c, p, i)?;
        }
        let passed_on = r.clone().filter(|&i| self.last_use[i as usize] >= r.end && !p.rule(i).is_fixed());
        let named = passed_on.map(|i| (c.thm(i), i.to_string())).collect();
        State::extract(&mut c.finish(), &Outline { named, loose: true, ..Outline::default() }, 1)
    }

    /// Joins what the results need of the slices, one after another.
    fn join(self, mut slices: Vec<State>, threads: usize) -> Result<State> {
        let (p, o) = (&self.base.proof, &self.base.outline);
        let needed = self.needed(&mut slices)?;
        let mut to = Proof::new();
        let mut built = IdTable::default();
        // theorems and definitions of the whole proof in the new one
        let mut done: FastMap<Thm, Thm> = FastMap::default();
        let mut defined: Vec<Thm> = vec![];
        for (s, needed) in slices.into_iter().zip(needed) {
            let from = &s.proof;
            let mut c = Joiner::new(from, to);
            for (i, &j) in definitions(from).iter().zip(&defined) {
                c.link(*i, j)?;
            }
            for i in needed.iter() {
                if c.thm(i) != NONE {
                    continue;
                }
                if from.rule(i) == Rule::Given {
                    let k = from.arg(i, 0);
                    if p.rule(k) == Rule::Given && !done.contains_key(&k) {
                        done.insert(k, c.given(i, p.arg(k, 0))?);
                    }
                    let th = done.get(&k).ok_or("a slice does not prove what a later one needs")?;
                    c.link(i, *th)?;
                } else if from.rule(i).is_definition() {
                    defined.push(c.definition(i)?);
                } else {
                    // every sequent is proved once
                    let next = c.proof().len();
                    let mut hash = 0;
                    let th = c.infer(i, |to, (h, t)| {
                        hash = mix(h, t, 0);
                        built.find(hash, |j| to.hyps_id(j) == h && to.known_alpha(to.concl(j)) == Some(t))
                    })?;
                    if th == next {
                        built.insert(hash, th);
                    }
                }
            }
            for (i, name) in &s.outline.named {
                done.insert(number(name)?, c.thm(*i));
            }
            to = c.finish();
        }
        drop(built);
        // the results have to say exactly what they said
        let mut c = Copier::into(p, to);
        let mut named = vec![];
        for (i, name) in &o.named {
            let new = match (p.rule(*i).is_fixed(), done.get(i)) {
                (false, Some(&new)) => new,
                (false, None) => return Err("the slices do not prove a result".into()),
                (true, _) => {
                    let all = definitions(p);
                    let of = if p.rule(*i) == Rule::TypeDefRep { p.arg(*i, 0) } else { *i };
                    let k = all.binary_search(&of).map_err(|_| "a named line of an unknown kind")?;
                    match p.rule(*i) {
                        Rule::TypeDefRep => c.to.type_def_rep(defined[k])?,
                        _ => defined[k],
                    }
                }
            };
            let new = match o.loose {
                true => new,
                false => {
                    let old = c.given(*i, *i)?;
                    restate(&mut c.to, new, old)?
                }
            };
            named.push((new, name.clone()));
        }
        State::extract(&mut c.to, &Outline { named, loose: o.loose, ..Outline::default() }, threads)
    }

    /// The lines of each slice that the results need. Drops the names of
    /// theorems that no later slice needs any more.
    fn needed(&self, slices: &mut [State]) -> Result<Vec<Bits>> {
        let p = &self.base.proof;
        let mut wanted = Bits::new(p.len() as usize);
        self.base.outline.named.iter().for_each(|x| wanted.set(x.0));
        let mut all = vec![];
        for (s, r) in slices.iter_mut().zip(&self.ranges).rev() {
            let mut named = vec![];
            for (i, name) in s.outline.named.drain(..) {
                if wanted.get(number(&name)?) {
                    named.push((i, name));
                }
            }
            s.outline.named = named;
            let q = &s.proof;
            let mut lines = Bits::new(q.len() as usize);
            s.outline.named.iter().for_each(|x| lines.set(x.0));
            // earlier slices have copied the earlier definitions
            let earlier = (0..r.start).filter(|&i| p.rule(i).is_definition()).count();
            for &i in &definitions(q)[earlier..] {
                lines.set(i);
            }
            for i in (0..q.len()).rev() {
                if !lines.get(i) {
                    continue;
                }
                let premises = q.premises(i).iter();
                premises.filter(|&&j| !q.rule(j).is_definition()).for_each(|&j| lines.set(j));
                if q.rule(i) == Rule::Given {
                    wanted.set(q.arg(i, 0));
                }
            }
            all.push(lines);
        }
        all.reverse();
        Ok(all)
    }
}

/// Copies line `i`; premises that are not there become given theorems. What is
/// given in the whole proof is given in its slices, by its number there.
fn line(c: &mut Joiner, p: &Proof, i: Thm) -> Result<Thm> {
    if c.thm(i) != NONE {
        return Ok(c.thm(i));
    }
    for &j in p.premises(i) {
        if c.thm(j) == NONE {
            match p.rule(j) {
                Rule::TypeDefRep => c.infer(j, |_, _| None)?,
                _ => c.given(j, j)?,
            };
        }
    }
    match p.rule(i) {
        Rule::Given => c.given(i, i),
        rule if rule.is_definition() => c.definition(i),
        _ => c.infer(i, |_, _| None),
    }
}

fn number(name: &str) -> Result<Thm> {
    name.parse().map_err(|_| "a slice has changed a name".into())
}

/// How many slices of about `size` inferences a proof of `n` has.
pub fn count(n: u32, size: u32) -> usize {
    ((n as u64 + size as u64 / 2) / size.max(1) as u64).max(1) as usize
}

/// Cuts a proof into `count` slices of about the same cost, each at a place
/// near the ideal one that the fewest theorems cross.
fn cut(p: &Proof, last_use: &[Thm], count: usize) -> Vec<Range<Thm>> {
    if count <= 1 {
        return std::iter::once(0..p.len()).collect();
    }
    let n = p.len() as usize;
    // Lines and new terms so far. The numbers of terms grow in the order of
    // the lines that first use them.
    let mut cost = Vec::with_capacity(n + 1);
    let (mut terms, mut crossing) = (0u64, vec![0i64; n + 1]);
    for i in 0..n {
        cost.push(i as u64 + terms);
        terms = terms.max(p.concl(i as Thm) as u64 + 1);
        if last_use[i] as usize > i {
            // it crosses the places after i, up to the one before its last use
            crossing[i + 1] += 1;
            if let Some(x) = crossing.get_mut(last_use[i] as usize + 1) {
                *x -= 1;
            }
        }
    }
    cost.push(n as u64 + terms);
    let mut now = 0;
    for x in &mut crossing {
        now += *x;
        *x = now;
    }
    let each = cost[n] as f64 / count as f64;
    let place = |c: f64| cost.partition_point(|&x| (x as f64) < c).min(n);
    let mut at = vec![0];
    for k in 1..count {
        let range = place((k as f64 - PLAY) * each)..place((k as f64 + PLAY) * each).max(1);
        // the first of the best
        at.extend(range.filter(|&i| i < n).min_by_key(|&i| crossing[i]));
    }
    at.push(n);
    at.dedup();
    at.windows(2).map(|w| w[0] as Thm..w[1] as Thm).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Config;
    use crate::pipeline::{Pipeline, Report};
    use crate::testing::{assert_same_theorems, logic::random_deduction, random_proof};
    use std::time::Instant;

    fn random_state(seed: u64, n: usize) -> State {
        let (p, o) = if seed.is_multiple_of(2) { random_proof(seed, n) } else { random_deduction(seed, n / 3) };
        State::new(&p, &o).unwrap()
    }

    /// Runs steps on slices of `size` inferences. No pass may fail in one.
    fn in_slices(s: &State, size: u32, jobs: usize, steps: &str) -> State {
        let config = Config { threads: 1, ..Config::parse(&format!("steps = [{steps}]")).unwrap() };
        let shorten = |_: usize, s: State| {
            let (s, reports) = Pipeline::new(&config, Instant::now(), &|_| ()).run(s);
            reports.iter().for_each(|r| assert_eq!(r.error, None, "{}", r.pass));
            let failed = |r: &Report| r.slices.iter().flat_map(|s| &s.steps).any(|r| r.error.is_some());
            assert!(!reports.iter().any(failed));
            s
        };
        Slices::new(s, size).shorten(jobs, 1 + jobs % 3, shorten).unwrap()
    }

    fn check(before: &State, after: &State) {
        assert_same_theorems(before, after);
        let (p, q) = (&before.proof, &after.proof);
        assert!((0..q.len()).all(|i| q.rule(i) != Rule::Given));
        let statements = |p: &Proof| definitions(p).iter().map(|&i| p.show_thm(i, 1000)).collect::<Vec<_>>();
        assert_eq!(statements(p), statements(q));
        crate::outline::run_again(q, &after.outline, 1).unwrap();
    }

    #[test]
    fn slices_prove_the_same() {
        let all = "\"detours\", \"beta\", \"sink\", \"orient\", \"share\", { together = [\"cut\", \"lemmas\"] }, \"lift\", \
                   \"binders\", \"group\", \"patterns\", \"rename\"";
        for seed in 0..40 {
            let s = random_state(seed, 300);
            for size in [20, 70] {
                let new = in_slices(&s, size, 1, all);
                check(&s, &new);
                let again = in_slices(&s, size, 3, all);
                assert_eq!(new.proof.differs_from(&again.proof), None, "the result depends on the threads");
                check(&s, &in_slices(&new, 2 * size, 2, all));
            }
        }
    }

    /// Slices of slices: what is given to the large one is given to the small
    /// ones as well.
    #[test]
    fn slices_can_be_cut_again() {
        for seed in 0..40 {
            let s = random_state(seed, 400);
            let steps = "{ slices = 25, steps = [\"detours\", \"share\", { together = [\"cut\", \"lemmas\"] }] }, \"sink\", \"rename\"";
            let new = in_slices(&s, 130, 1, steps);
            check(&s, &new);
            let again = in_slices(&s, 130, 3, steps);
            assert_eq!(new.proof.differs_from(&again.proof), None, "the result depends on the threads");
        }
        for pass in crate::pass::PASSES.iter().filter(|p| p.name() != "pick") {
            for seed in 0..4 {
                let s = random_state(seed, 300);
                check(&s, &in_slices(&s, 100, 2, &format!("{{ slices = 25, steps = [{{ together = [{:?}] }}] }}", pass.name())));
            }
        }
    }

    /// Each pass alone, so that it sees given theorems in all places.
    #[test]
    fn every_pass_can_work_on_a_slice() {
        for pass in crate::pass::PASSES.iter().filter(|p| p.name() != "pick") {
            for seed in 0..6 {
                let s = random_state(seed, 200);
                check(&s, &in_slices(&s, 30, 2, &format!("{{ together = [{:?}] }}", pass.name())));
            }
        }
    }

    #[test]
    fn slices_cover_the_proof() {
        for seed in 0..100 {
            let s = random_state(seed, 400);
            let n = s.proof.len();
            for size in [1, 7, 50, 1000] {
                let r = Slices::new(&s, size).ranges;
                assert!(r.len() <= count(n, size) && r.iter().all(|r| r.start < r.end));
                assert!(r[0].start == 0 && r[r.len() - 1].end == n && r.windows(2).all(|w| w[0].end == w[1].start));
            }
            let sizes: Vec<_> = Slices::new(&s, 50).ranges.iter().map(|r| r.end - r.start).collect();
            assert!(sizes.iter().all(|&n| n < 150), "{sizes:?}");
        }
        assert_eq!([0, 9, 14, 15, 24, 25].map(|n| count(n, 10)), [1, 1, 1, 2, 2, 3]);
    }

    /// If a slice comes back with something else, there is no result.
    #[test]
    fn a_wrong_slice_is_refused() {
        let s = random_state(1, 300);
        let swapped = |_: usize, mut s: State| {
            let named = &mut s.outline.named;
            if named.len() > 1 {
                let last = named.len() - 1;
                (named[0].0, named[last].0) = (named[last].0, named[0].0);
            }
            s
        };
        assert!(Slices::new(&s, 50).shorten(1, 1, swapped).is_err());
        let forgotten = |_: usize, mut s: State| {
            s.outline.named.clear();
            s
        };
        assert!(Slices::new(&s, 50).shorten(1, 1, forgotten).is_err());
    }

    /// A given theorem cannot get into a trace.
    #[test]
    fn given_theorems_are_not_written() {
        let s = random_state(2, 400);
        let slices = Slices::new(&s, s.proof.len() / 3);
        let part = slices.slice(slices.ranges[1].clone()).unwrap();
        assert!((0..part.proof.len()).any(|i| part.proof.rule(i) == Rule::Given));
        let e = crate::trace::write::write(&part.proof, &part.outline, None, &mut vec![]);
        assert!(e.is_err_and(|e| e.0.contains("no proof")));
        let e = crate::trace::layout::write(&part.proof, &part.outline, None, 1, &mut vec![]);
        assert!(e.is_err_and(|e| e.0.contains("no proof")));
    }

    /// As a step of a configuration. Slices report what they did.
    #[test]
    fn a_step_for_slices() {
        let steps = "steps = [{ slices = 100, steps = [\"share\", \"panics\"] }, { slices = 1000, steps = [\"rename\"] }]";
        let s = random_state(3, 600);
        let run = |threads| {
            let config = Config { threads, ..Config::parse(steps).unwrap() };
            Pipeline::new(&config, Instant::now(), &|_| ()).run(s.clone())
        };
        let ((a, reports), (b, _)) = (run(1), run(4));
        check(&s, &a);
        assert_eq!(a.proof.differs_from(&b.proof), None);
        let n = count(s.proof.len(), 100);
        assert!(n > 1 && reports.len() == 2, "a short proof is not cut");
        assert_eq!((reports[0].pass, reports[1].pass), ("slices", "rename"));
        assert_eq!((reports[0].slices.len(), reports[0].counts.0["passes that failed in a slice"]), (n, n as u64));
        assert!(reports[0].slices.iter().all(|s| s.steps.len() == 2 && s.after.inferences <= s.before.inferences));
    }
}
