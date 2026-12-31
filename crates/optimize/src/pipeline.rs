//! Runs the configured passes and keeps what is better.

use crate::config::{Config, Objective, Step, ONCE, PRUNE};
use crate::outline::{compact, restate_all, Outline};
use crate::pass::{self, Context, Counts, Pass};
use crate::slices::{self, Slices};
use crate::trace::claims::compared;
use crate::trace::measure::measure;
use crate::trace::write::Size;
use inspect::{Error, Proof, Result};
use std::collections::BTreeMap;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::Arc;
use std::time::{Duration, Instant};

/// A proof between two passes: compact, with its size. After a pass on it,
/// it sleeps until the next one, see [`Proof::wake`].
#[derive(Clone)]
pub struct State {
    pub proof: Proof,
    pub outline: Outline,
    pub size: Size,
}

/// What one run of a pass did.
#[derive(Clone, Debug)]
pub struct Report {
    pub pass: &'static str,
    pub before: Size,
    pub after: Size,
    pub time: Duration,
    /// Was the result used? Inside `together` and `best_of` it is used for
    /// the next step, but may be dropped later.
    pub used: bool,
    pub counts: Counts,
    /// why the pass failed
    pub error: Option<String>,
    /// for a step that works on slices: what happened to each of them
    pub slices: Vec<SliceReport>,
}

/// What happened to a slice of the proof.
#[derive(Clone, Debug)]
pub struct SliceReport {
    /// after the start of the step
    pub start: Duration,
    pub time: Duration,
    pub before: Size,
    pub after: Size,
    pub steps: Vec<Report>,
}

impl State {
    pub fn new(proof: &Proof, outline: &Outline) -> Result<State> {
        Self::extract(&mut proof.clone(), outline, 1)
    }

    /// What the outline needs from a proof, which gets a few more terms.
    pub(crate) fn extract(proof: &mut Proof, outline: &Outline, threads: usize) -> Result<State> {
        let (mut proof, outline) = compact(proof, outline, threads)?;
        proof.wake(threads);
        Self::compact(proof, outline, threads)
    }

    /// For a proof that is compact already, as after pruning and reading.
    pub fn compact(mut proof: Proof, outline: Outline, threads: usize) -> Result<State> {
        let mut size = measure(&proof, &outline, threads);
        size.compared = compared(&mut proof);
        Ok(State { proof, outline, size })
    }

    /// The state after a pass. The caller decides whether it is better;
    /// `self` stays as it is.
    pub fn apply(&mut self, pass: &dyn Pass, cx: &mut Context) -> Result<State> {
        let outline = &self.outline;
        self.proof.wake(cx.threads);
        self.proof.temporarily(|proof| {
            let run = std::panic::AssertUnwindSafe(|| {
                let mut new = pass.run(proof, outline, cx)?;
                restate_all(proof, outline, &mut new)?;
                State::extract(proof, &new, cx.threads)
            });
            std::panic::catch_unwind(run).unwrap_or_else(|e| {
                let what = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
                Err(Error::from(format!("internal error: {}", what.unwrap_or_default())))
            })
        })?
    }
}

/// What the pipeline tells while it runs.
pub enum Event<'a> {
    /// a pass starts
    Start(&'static str),
    Done(&'a Report),
    /// slice number .. of .. is done
    Slice(usize, usize, &'a SliceReport),
}

/// Runs a pass on `s`, or on a copy if somebody else has it, too. The copy
/// goes away with the terms that the pass has made.
fn apply(s: &mut Arc<State>, pass: &dyn Pass, cx: &mut Context) -> Result<State> {
    match Arc::get_mut(s) {
        Some(s) => s.apply(pass, cx),
        None => State::clone(s).apply(pass, cx),
    }
}

/// Versions of the proof that later passes can use.
type Kept = BTreeMap<String, Arc<State>>;

/// Nanoseconds that nobody would notice.
const SHORT_REPLAY: f64 = 5e7;

/// What a branch needs at most while it runs, if the memory in use before it
/// counts 1. Two proofs of 2 million inferences took 2.8 and 4.2.
const BRANCH_MEMORY: u64 = 5;

/// What a slice needs while it runs and for its result, if its share of the
/// memory in use before counts 1. It was 2.3 for proofs of 31 and 38 million
/// inferences in one round of slices, and 4.0 for one of 332 million, whose
/// slices were cut again.
const SLICE_MEMORY: f64 = 4.0;

/// Runs a configuration on one proof.
pub struct Pipeline<'a> {
    pub config: &'a Config,
    pub started: Instant,
    /// called before and after every pass, from any thread
    pub progress: &'a (dyn Fn(Event) + Sync),
    walk_limit: std::sync::OnceLock<u64>,
    /// by the estimate for the time to replay a proof
    replay_limit: std::sync::OnceLock<f64>,
    /// Is this one of many that run at the same time on parts of a proof?
    /// Then the memory in use tells nothing about the needs of a pass.
    is_slice: bool,
    limited: std::sync::atomic::AtomicBool,
}

impl<'a> Pipeline<'a> {
    pub fn new(config: &'a Config, started: Instant, progress: &'a (dyn Fn(Event) + Sync)) -> Self {
        Pipeline {
            config,
            started,
            progress,
            walk_limit: Default::default(),
            replay_limit: Default::default(),
            is_slice: false,
            limited: Default::default(),
        }
    }

    /// The result is never worse than `s` under the configured objective.
    pub fn run(&self, s: State) -> (State, Vec<Report>) {
        // small inputs may grow a little in any case
        self.walk_limit.set((self.config.walk_factor * (s.size.walk + (1 << 20)) as f64) as u64).unwrap_or(());
        self.replay_limit.set(self.config.replay_factor * (Objective::REPLAY.cost(s.size) + SHORT_REPLAY)).unwrap_or(());
        let mut reports = vec![];
        let mut s = Arc::new(s);
        self.steps(&mut s, &self.config.steps, false, self.config.threads, &mut Kept::new(), &mut reports);
        let mut s = Arc::unwrap_or_clone(s);
        s.proof.wake(self.config.threads);
        (s, reports)
    }

    fn deadline(&self) -> Option<Instant> {
        (self.config.seconds > 0.0).then(|| self.started + Duration::from_secs_f64(self.config.seconds))
    }

    /// Is a limit reached?
    fn stop(&self) -> bool {
        let stop = self.deadline().is_some_and(|d| Instant::now() > d) || self.over_memory(1);
        if stop {
            self.limited.store(true, Relaxed);
        }
        stop
    }

    /// Were steps left out because of a limit in the configuration?
    pub fn limit_reached(&self) -> bool {
        self.limited.load(Relaxed)
    }

    fn over_memory(&self, copies: u64) -> bool {
        self.config.memory_mb > 0 && memory_mb().is_some_and(|m| m * copies > self.config.memory_mb)
    }

    /// Is there less memory than the program needs for a pass? Without a limit
    /// in the configuration, what the system can give counts.
    fn too_large_for(&self, pass: &dyn Pass) -> bool {
        let Some(used) = memory_mb().filter(|_| !self.is_slice) else { return false };
        limit_mb(self.config, used).is_some_and(|m| used as f64 * pass.memory() > m as f64)
    }

    /// Runs steps one after another. Better proofs replace `start`, so that
    /// large ones do not stay in memory, and the result is None. If
    /// `tentative`, `start` stays for the caller to compare with. Then the
    /// result of a pass is used even if it is worse, and the last one is
    /// returned, or None if there is none.
    fn steps(
        &self,
        start: &mut Arc<State>,
        steps: &[Step],
        tentative: bool,
        threads: usize,
        kept: &mut Kept,
        reports: &mut Vec<Report>,
    ) -> Option<Arc<State>> {
        let mut now: Option<Arc<State>> = None;
        // the share that the last step saved
        let mut saved = 1.0;
        for step in steps {
            let repeat = match step {
                Step::Pass { repeat, .. } | Step::Group { repeat, .. } => *repeat,
                Step::BestOf { .. } | Step::Slices { .. } | Step::Keep { .. } => ONCE,
            };
            if repeat.if_saved > 0.0 && saved < repeat.if_saved {
                continue;
            }
            let before = self.config.minimise.cost(now.as_ref().unwrap_or(start).size);
            for _ in 0..repeat.times {
                if self.stop() {
                    // a half-finished attempt is worth nothing
                    return None;
                }
                let s = now.as_mut().unwrap_or(start);
                let old = s.size;
                let new = match step {
                    Step::Pass { pass, options, from, .. } => {
                        let sources = from.iter().filter_map(|n| kept.get(n).cloned()).collect();
                        self.pass(s, (pass, options), sources, tentative, threads, reports)
                    }
                    Step::Group { steps, together: false, .. } => self.steps(s, steps, tentative, threads, kept, reports),
                    Step::Group { steps, together: true, .. } => self.best_of(s, std::slice::from_ref(steps), threads, kept, reports),
                    Step::Slices { size, steps } if slices::count(s.proof.len(), *size) > 1 => {
                        self.slices(s, *size, steps, tentative, threads, reports)
                    }
                    Step::Slices { steps, .. } => self.steps(s, steps, tentative, threads, kept, reports),
                    Step::BestOf { branches } => self.best_of(s, branches, threads, kept, reports),
                    Step::Keep { name } => {
                        kept.insert(name.clone(), s.clone());
                        None
                    }
                };
                match new {
                    Some(new) if tentative => now = Some(new),
                    Some(new) => *start = new,
                    None => {}
                }
                if repeat.fixpoint && now.as_ref().unwrap_or(start).size == old {
                    break;
                }
            }
            if !matches!(step, Step::Keep { .. }) {
                saved = 1.0 - self.config.minimise.cost(now.as_ref().unwrap_or(start).size) / before.max(1.0);
            }
        }
        now
    }

    /// Runs all branches from the same start and returns the best result if
    /// it is better than the start. What the branches kept stays, also from
    /// those that lost. The first of equal ones wins, so the number of
    /// threads makes no difference. If the branches could exceed the memory
    /// limit together, they run one after another.
    fn best_of(
        &self,
        start: &mut Arc<State>,
        branches: &[Vec<Step>],
        threads: usize,
        kept: &mut Kept,
        reports: &mut Vec<Report>,
    ) -> Option<Arc<State>> {
        let parallel = threads.min(branches.len());
        let together = parallel > 1 && !self.over_memory(1 + BRANCH_MEMORY * parallel as u64);
        let results: Vec<(Option<Arc<State>>, Kept, Vec<Report>)> = if together {
            let each = (threads / branches.len()).max(1);
            let next = std::sync::Mutex::new(branches.iter().enumerate());
            // a function, so that no branch runs while the lock is held
            let take = || next.lock().unwrap().next();
            let done = std::sync::Mutex::new(vec![]);
            let start = &*start;
            let before = &*kept;
            std::thread::scope(|scope| {
                for _ in 0..parallel {
                    scope.spawn(|| {
                        inspect::util::with_big_stack(|| {
                            while let Some((i, b)) = take() {
                                let (mut k, mut r) = (before.clone(), vec![]);
                                let new = self.steps(&mut start.clone(), b, true, each, &mut k, &mut r);
                                done.lock().unwrap().push((i, (new, k, r)));
                            }
                        })
                    });
                }
            });
            let mut done = done.into_inner().unwrap();
            done.sort_by_key(|d| d.0);
            done.into_iter().map(|d| d.1).collect()
        } else {
            let mut results = vec![];
            for b in branches {
                let (mut k, mut r) = (kept.clone(), vec![]);
                let new = self.steps(start, b, true, threads, &mut k, &mut r);
                results.push((new, k, r));
            }
            results
        };
        let mut best: Option<Arc<State>> = None;
        for (new, k, r) in results {
            kept.extend(k);
            reports.extend(r);
            if let Some(new) = new {
                if self.config.minimise.better(new.size, best.as_ref().unwrap_or(start).size) {
                    best = Some(new);
                }
            }
        }
        best
    }

    /// Runs the steps on slices of the proof, see [`crate::slices`]. The report
    /// is as if that were a pass.
    fn slices(
        &self,
        s: &mut Arc<State>,
        size: u32,
        steps: &[Step],
        tentative: bool,
        threads: usize,
        reports: &mut Vec<Report>,
    ) -> Option<Arc<State>> {
        const NAME: &str = "slices";
        (self.progress)(Event::Start(NAME));
        let begin = Instant::now();
        let slices = Slices::new(s, size);
        let jobs = self.jobs(slices.count(), threads);
        let config = Config { steps: steps.to_vec(), threads: threads.div_ceil(jobs), ..self.config.clone() };
        let count = slices.count();
        let done = std::sync::Mutex::new(BTreeMap::new());
        let result = slices.shorten(jobs, threads, |k, s| {
            let (start, before) = (begin.elapsed(), s.size);
            let quiet = |_: Event| ();
            let inner = Pipeline { is_slice: true, ..Pipeline::new(&config, self.started, &quiet) };
            let (s, reports) = inner.run(s);
            self.limited.fetch_or(inner.limit_reached(), Relaxed);
            let report = SliceReport { start, time: begin.elapsed() - start, before, after: s.size, steps: reports };
            (self.progress)(Event::Slice(k + 1, count, &report));
            done.lock().unwrap().insert(k, report);
            s
        });
        let slices: Vec<SliceReport> = done.into_inner().unwrap().into_values().collect();
        let mut counts = Counts::default();
        counts.add_many("slices", slices.len() as u64);
        let failed = slices.iter().flat_map(|s| &s.steps).filter(|r| r.error.is_some());
        counts.add_many("passes that failed in a slice", failed.count() as u64);
        let new = self.done(s, NAME, begin, result, counts, tentative, reports);
        if let Some(r) = reports.last_mut() {
            r.slices = slices;
        }
        new
    }

    /// How many slices can run at the same time. The memory in use is about
    /// that of the whole proof.
    fn jobs(&self, slices: usize, threads: usize) -> usize {
        let most = threads.min(slices);
        if self.is_slice {
            // the slice around these has the memory for them
            return most;
        }
        let Some(used) = memory_mb() else { return most };
        let Some(limit) = limit_mb(self.config, used) else { return most };
        let each = SLICE_MEMORY * used as f64 / slices as f64;
        ((limit.saturating_sub(used) as f64 / each) as usize).clamp(1, most)
    }

    /// Why checkers would need too long for a result of this size.
    fn too_slow(&self, size: Size) -> Option<&'static str> {
        if self.walk_limit.get().is_some_and(|&l| size.walk > l) {
            Some("the terms are too large as trees")
        } else if self.replay_limit.get().is_some_and(|&l| Objective::REPLAY.cost(size) > l) {
            Some("the result takes too long to replay")
        } else {
            None
        }
    }

    fn pass(
        &self,
        s: &mut Arc<State>,
        (name, options): (&str, &[(String, pass::Value)]),
        sources: Vec<Arc<State>>,
        tentative: bool,
        threads: usize,
        reports: &mut Vec<Report>,
    ) -> Option<Arc<State>> {
        if name == PRUNE || self.config.disable.iter().any(|d| d == name) {
            return None;
        }
        let pass = pass::find(name)?;
        (self.progress)(Event::Start(pass.name()));
        let begin = Instant::now();
        let mut cx = Context::new(pass);
        for (k, v) in options {
            cx.set(k, v.clone());
        }
        cx.threads = threads;
        cx.deadline = self.deadline();
        cx.sources = sources;
        cx.inference_weight = self.config.minimise.inference_weight();
        cx.walk_limit = self.walk_limit.get().copied().unwrap_or(u64::MAX);
        let result = match self.too_large_for(pass) {
            true => Err("there is too little memory for this pass".into()),
            false => apply(s, pass, &mut cx),
        };
        self.done(s, pass.name(), begin, result, cx.counts, tentative, reports)
    }

    /// Reports a result, and returns it if it is to be used.
    #[allow(clippy::too_many_arguments)]
    fn done(
        &self,
        s: &State,
        pass: &'static str,
        begin: Instant,
        result: Result<State>,
        counts: Counts,
        tentative: bool,
        reports: &mut Vec<Report>,
    ) -> Option<Arc<State>> {
        let (new, error) = match result {
            Ok(new) => match self.too_slow(new.size) {
                Some(why) => (None, Some(why.into())),
                None => (Some(new), None),
            },
            Err(e) => (None, Some(e.to_string())),
        };
        let used = new.as_ref().is_some_and(|n| tentative || self.config.minimise.better(n.size, s.size));
        let after = new.as_ref().map_or(s.size, |n| n.size);
        let report = Report { pass, before: s.size, after, time: begin.elapsed(), used, counts, error, slices: vec![] };
        (self.progress)(Event::Done(&report));
        reports.push(report);
        new.filter(|_| used).map(Arc::new)
    }
}

/// The memory that the program may have: the limit in the configuration, or
/// what it uses and what the system can give.
fn limit_mb(config: &Config, used: u64) -> Option<u64> {
    match config.memory_mb {
        0 => available_mb().map(|m| used + m),
        m => Some(m),
    }
}

/// May the program use this many MB more? Yes if the system does not tell.
pub fn has_room(config: &Config, more: u64) -> bool {
    memory_mb().is_none_or(|used| limit_mb(config, used).is_none_or(|m| used + more <= m))
}

/// Resident memory of this process, where the system tells.
pub fn memory_mb() -> Option<u64> {
    status_mb("VmRSS:")
}

/// The most resident memory that this process has had so far.
pub fn peak_memory_mb() -> Option<u64> {
    status_mb("VmHWM:")
}

/// The memory that programs can still get without swapping.
fn available_mb() -> Option<u64> {
    entry_mb("/proc/meminfo", "MemAvailable:")
}

fn status_mb(key: &str) -> Option<u64> {
    entry_mb("/proc/self/status", key)
}

fn entry_mb(file: &str, key: &str) -> Option<u64> {
    let s = std::fs::read_to_string(file).ok()?;
    let kb: u64 = s.lines().find_map(|l| l.strip_prefix(key))?.split_whitespace().next()?.parse().ok()?;
    Some(kb >> 10)
}
