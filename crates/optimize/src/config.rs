//! The configuration: which passes run, in which order and how often.
//!
//! It is a TOML file. A step is one of
//!
//! ```toml
//! "share"                                    # a pass
//! { pass = "cut", min_uses = 3 }             # a pass with options
//! { steps = [..], repeat = 3 }               # a group
//! { steps = [..], until = "fixpoint" }       # until nothing changes
//! { together = [..] }                        # only the end result counts
//! { best_of = [[..], [..]] }                 # the best result, or none
//! { together = [..], if_saved = 0.01 }       # only if the step before saved 1%
//! { slices = 5000000, steps = [..] }         # in slices of this many inferences
//! { keep = "x" }                             # remember this version as x
//! { pass = "pick", from = "x" }              # and use it as a source
//! ```
//!
//! `slices` shortens many parts of the proof at the same time, see
//! [`crate::slices`]. If the proof has less than one and a half times as
//! many inferences, it is the same as a group.
//!
//! Outside `together` and `best_of`, the result of every pass is dropped
//! unless it is better than what the pass started from.

use crate::pass::{self, Value};
use crate::trace::write::Size;
use inspect::{Error, Result};
use std::fmt::Write;
use std::ops::RangeInclusive;

/// What to make small: a price per inference, per byte, per node walked in
/// substitutions and per node compared. Equal prices are decided by bytes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Objective {
    pub inferences: f64,
    pub bytes: f64,
    pub walk: f64,
    pub compared: f64,
}

impl Objective {
    pub const INFERENCES: Objective = Objective { inferences: 1.0, bytes: 0.0, walk: 0.0, compared: 0.0 };
    pub const BYTES: Objective = Objective { inferences: 0.0, bytes: 1.0, walk: 0.0, compared: 0.0 };
    /// Nanoseconds, fitted to replay times of a Rust checker for HOLTrace on
    /// 120 traces. A rough model: single traces are off by up to a factor of 3.
    pub const REPLAY: Objective = Objective { inferences: 0.0, bytes: 40.0, walk: 1.0, compared: 8.0 };

    pub fn named(s: &str) -> Option<Self> {
        Some(match s {
            "inferences" => Self::INFERENCES,
            "bytes" => Self::BYTES,
            "replay" => Self::REPLAY,
            _ => return None,
        })
    }
    pub fn cost(&self, s: Size) -> f64 {
        self.inferences * s.inferences as f64 + self.bytes * s.bytes as f64 + self.walk * s.walk as f64 + self.compared * s.compared as f64
    }
    pub fn better(&self, new: Size, old: Size) -> bool {
        let (n, o) = (self.cost(new), self.cost(old));
        n < o || n == o && new.bytes < old.bytes
    }
    /// The price of an inference in bytes for passes that weigh both.
    pub fn inference_weight(&self) -> f64 {
        if self.bytes > 0.0 {
            (self.inferences / self.bytes).clamp(5.0, 40.0)
        } else {
            40.0
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    Pass {
        pass: String,
        options: Vec<(String, Value)>,
        from: Vec<String>,
        repeat: Repeat,
    },
    Group {
        steps: Vec<Step>,
        repeat: Repeat,
        together: bool,
    },
    BestOf {
        branches: Vec<Vec<Step>>,
    },
    /// Runs the steps on slices of the proof with about `size` inferences.
    Slices {
        size: u32,
        steps: Vec<Step>,
    },
    /// Remember the proof under a name, for passes that use several versions.
    Keep {
        name: String,
    },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Repeat {
    pub times: u32,
    /// stop when a round changes nothing
    pub fixpoint: bool,
    /// Leave the step out if the one before it in the same list saved a
    /// smaller share than this; 0: never.
    pub if_saved: f64,
}

pub const ONCE: Repeat = Repeat { times: 1, fixpoint: false, if_saved: 0.0 };
const DEFAULT_MAX: u32 = 10;

#[derive(Clone, Debug, PartialEq)]
pub struct Config {
    pub minimise: Objective,
    /// Reorder the lines of the output so that numbers become short.
    pub relay: bool,
    /// Limits; 0 means none.
    pub seconds: f64,
    pub memory_mb: u64,
    pub threads: usize,
    /// Results in which substitutions walk this many times as many term
    /// nodes as in the input are refused. Some checkers walk terms as trees,
    /// and a term can be small when shared and huge as a tree.
    pub walk_factor: f64,
    /// Results that take this many times as long to replay as the input, by
    /// the estimate [`Objective::REPLAY`], are refused.
    pub replay_factor: f64,
    pub disable: Vec<String>,
    pub steps: Vec<Step>,
}

/// More threads than this help little: most of the rest runs on one.
const MOST_THREADS: usize = 8;

fn default_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get().min(MOST_THREADS))
}

/// Name and file.
pub const PRESETS: &[(&str, &str)] = &[
    ("fast", include_str!("../presets/fast.toml")),
    ("default", include_str!("../presets/default.toml")),
    ("max", include_str!("../presets/max.toml")),
    ("inferences", include_str!("../presets/inferences.toml")),
    ("joint", include_str!("../presets/joint.toml")),
    ("compact", include_str!("../presets/compact.toml")),
    ("large", include_str!("../presets/large.toml")),
];

/// Limits for the time that the program accepts. `Instant` has no room for
/// much larger ones. This is more than 30 years.
pub const SECONDS: RangeInclusive<f64> = 0.0..=1e9;

impl Config {
    pub fn preset(name: &str) -> Result<Config> {
        match PRESETS.iter().find(|p| p.0 == name) {
            Some(p) => Config::parse(p.1),
            None => {
                let all: Vec<_> = PRESETS.iter().map(|p| p.0).collect();
                Err(format!("no preset {name:?}; there are {}", all.join(", ")).into())
            }
        }
    }

    pub fn parse(text: &str) -> Result<Config> {
        let table: toml::Table = text.parse().map_err(|e| Error::from(format!("configuration: {e}")))?;
        let mut c = Config {
            minimise: Objective::INFERENCES,
            relay: true,
            seconds: 0.0,
            memory_mb: 0,
            threads: default_threads(),
            walk_factor: 10.0,
            replay_factor: 2.0,
            disable: vec![],
            steps: vec![],
        };
        for (key, v) in &table {
            let bad = || Error::from(format!("configuration: bad value for {key:?}"));
            match key.as_str() {
                "minimise" => {
                    c.minimise = match v {
                        toml::Value::String(s) => Objective::named(s).ok_or_else(bad)?,
                        toml::Value::Table(t) => {
                            let get = |k: &str| t.get(k).map_or(Some(0.0), number).filter(|x| *x >= 0.0).ok_or_else(bad);
                            if t.keys().any(|k| !["inferences", "bytes", "walk", "compared"].contains(&k.as_str())) {
                                return Err(bad());
                            }
                            let (walk, compared) = (get("walk")?, get("compared")?);
                            Objective { inferences: get("inferences")?, bytes: get("bytes")?, walk, compared }
                        }
                        _ => return Err(bad()),
                    }
                }
                "relay" => c.relay = v.as_bool().ok_or_else(bad)?,
                "seconds" => c.seconds = number(v).filter(|s| SECONDS.contains(s)).ok_or_else(bad)?,
                "walk_factor" => c.walk_factor = number(v).filter(|x| *x >= 1.0).ok_or_else(bad)?,
                "replay_factor" => c.replay_factor = number(v).filter(|x| *x >= 1.0).ok_or_else(bad)?,
                "memory_mb" => c.memory_mb = v.as_integer().and_then(|x| x.try_into().ok()).ok_or_else(bad)?,
                "threads" => c.threads = v.as_integer().and_then(|x| x.try_into().ok()).filter(|&n| n > 0).ok_or_else(bad)?,
                "disable" => {
                    let names = v.as_array().ok_or_else(bad)?;
                    c.disable = names.iter().map(|s| s.as_str().map(str::to_owned).ok_or_else(bad)).collect::<Result<_>>()?;
                }
                "steps" => c.steps = steps(v)?,
                _ => return Err(format!("configuration: unknown key {key:?}").into()),
            }
        }
        c.disable.iter().try_for_each(|n| known(n))?;
        check_sources(&c.steps, &mut vec![])?;
        Ok(c)
    }

    /// Replaces the steps by a plain list of passes, `a,b,c`.
    pub fn set_passes(&mut self, list: &str) -> Result<()> {
        self.steps = list.split(',').filter(|s| !s.is_empty()).map(|s| pass_step(s, vec![], vec![], ONCE)).collect::<Result<_>>()?;
        Ok(())
    }

    pub fn set_disabled(&mut self, name: &str) -> Result<()> {
        known(name)?;
        self.disable.push(name.into());
        Ok(())
    }

    /// Is pruning all there is to do?
    pub fn only_prunes(&self) -> bool {
        !self.steps.is_empty() && self.steps.iter().all(|s| matches!(s, Step::Pass { pass, .. } if pass == PRUNE))
    }

    /// The configuration as TOML.
    pub fn print(&self) -> String {
        let mut s = String::new();
        let m = self.minimise;
        let name = ["inferences", "bytes", "replay"].into_iter().find(|n| Objective::named(n) == Some(m));
        // writing to a string cannot fail
        let _ = match name {
            Some(n) => writeln!(s, "minimise = {n:?}"),
            None => {
                let Objective { inferences, bytes, walk, compared } = m;
                let prices = [("inferences", inferences), ("bytes", bytes), ("walk", walk), ("compared", compared)];
                writeln!(s, "minimise = {{ {} }}", prices.map(|(k, x)| format!("{k} = {x:?}")).join(", "))
            }
        };
        let _ = writeln!(s, "relay = {}", self.relay);
        let _ = writeln!(s, "seconds = {:?}\nmemory_mb = {}\nthreads = {}", self.seconds, self.memory_mb, self.threads);
        let _ = writeln!(s, "walk_factor = {:?}\nreplay_factor = {:?}", self.walk_factor, self.replay_factor);
        let _ = writeln!(s, "disable = {:?}", self.disable);
        s.push_str("steps = [\n");
        print_steps(&self.steps, 1, &mut s);
        s.push_str("]\n");
        s
    }
}

/// Pruning always runs first, so as a step it does nothing.
pub const PRUNE: &str = "prune";

fn known(name: &str) -> Result<()> {
    if name == PRUNE || pass::find(name).is_some() {
        Ok(())
    } else {
        Err(format!("no pass {name:?}; --list-passes shows them").into())
    }
}

/// Is every `from` the name of an earlier `keep`?
fn check_sources<'a>(steps: &'a [Step], kept: &mut Vec<&'a str>) -> Result<()> {
    for step in steps {
        match step {
            Step::Keep { name } => kept.push(name),
            Step::Pass { from, .. } => {
                if let Some(n) = from.iter().find(|n| !kept.contains(&n.as_str())) {
                    return Err(format!("configuration: from = {n:?}, but no step before keeps it").into());
                }
            }
            Step::Group { steps, .. } => check_sources(steps, kept)?,
            // a version of the whole proof is of no use for a slice, nor one
            // of a slice for the rest
            Step::Slices { steps, .. } => check_sources(steps, &mut vec![])?,
            Step::BestOf { branches } => {
                // branches cannot see what the others keep
                let before = kept.clone();
                for b in branches {
                    let mut own = before.clone();
                    check_sources(b, &mut own)?;
                    kept.extend(&own[before.len()..]);
                }
            }
        }
    }
    Ok(())
}

fn number(v: &toml::Value) -> Option<f64> {
    v.as_float().or(v.as_integer().map(|i| i as f64))
}

fn steps(v: &toml::Value) -> Result<Vec<Step>> {
    v.as_array().ok_or("configuration: a list of steps is expected")?.iter().map(step).collect()
}

fn step(v: &toml::Value) -> Result<Step> {
    let t = match v {
        toml::Value::String(s) => return pass_step(s, vec![], vec![], ONCE),
        toml::Value::Table(t) => t,
        _ => return Err("configuration: a step is a name or a table".into()),
    };
    let mut repeat = ONCE;
    if let Some(u) = t.get("until") {
        if u.as_str() != Some("fixpoint") {
            return Err("configuration: until = \"fixpoint\" is the only choice".into());
        }
        repeat = Repeat { times: DEFAULT_MAX, fixpoint: true, ..ONCE };
    }
    for key in ["repeat", "max"] {
        if let Some(n) = t.get(key) {
            repeat.times = n.as_integer().and_then(|n| n.try_into().ok()).ok_or(format!("configuration: bad {key}"))?;
        }
    }
    if let Some(x) = t.get("if_saved") {
        repeat.if_saved = number(x).filter(|x| (0.0..1.0).contains(x)).ok_or("configuration: if_saved is a share, as 0.01")?;
    }
    let rest = || {
        t.iter().filter(|(k, _)| {
            !["until", "repeat", "max", "if_saved", "pass", "from", "steps", "together", "best_of", "keep", "slices"].contains(&k.as_str())
        })
    };
    if let Some(k) = t.get("keep") {
        let name = k.as_str().filter(|_| t.len() == 1).ok_or("configuration: { keep = \"NAME\" }")?;
        return Ok(Step::Keep { name: name.into() });
    }
    if let Some(n) = t.get("slices") {
        let size = n.as_integer().and_then(|n| n.try_into().ok()).filter(|&n| n > 0).ok_or("configuration: slices = N")?;
        let list = t.get("steps").filter(|_| t.len() == 2).ok_or("configuration: { slices = N, steps = [..] }")?;
        return Ok(Step::Slices { size, steps: steps(list)? });
    }
    let kinds = (t.get("pass"), t.get("steps"), t.get("together"), t.get("best_of"));
    if kinds.0.is_none() {
        if let Some((k, _)) = rest().next() {
            return Err(format!("configuration: unknown key {k:?} in a step").into());
        }
    }
    match kinds {
        (Some(p), None, None, None) => {
            let name = p.as_str().ok_or("configuration: pass = \"NAME\"")?;
            let options = rest()
                .map(|(k, v)| match v {
                    toml::Value::Boolean(b) => Ok((k.clone(), Value::Bool(*b))),
                    toml::Value::Integer(i) => Ok((k.clone(), Value::Int(*i))),
                    toml::Value::Float(x) => Ok((k.clone(), Value::Float(*x))),
                    _ => Err(Error::from(format!("configuration: bad value for option {k:?}"))),
                })
                .collect::<Result<_>>()?;
            let from = match t.get("from") {
                None => vec![],
                Some(toml::Value::String(s)) => vec![s.clone()],
                Some(toml::Value::Array(a)) => {
                    a.iter().map(|s| s.as_str().map(str::to_owned)).collect::<Option<_>>().ok_or("configuration: from = [\"NAME\", ..]")?
                }
                Some(_) => return Err("configuration: from = \"NAME\"".into()),
            };
            pass_step(name, options, from, repeat)
        }
        (None, Some(s), None, None) => Ok(Step::Group { steps: steps(s)?, repeat, together: false }),
        (None, None, Some(s), None) => Ok(Step::Group { steps: steps(s)?, repeat, together: true }),
        (None, None, None, Some(_)) if t.len() > 1 => Err("configuration: { best_of = [[..], [..]] } takes no other key".into()),
        (None, None, None, Some(b)) => {
            let branches = b.as_array().ok_or("configuration: best_of needs a list of lists of steps")?;
            Ok(Step::BestOf { branches: branches.iter().map(steps).collect::<Result<_>>()? })
        }
        _ => Err("configuration: a step has one of pass, steps, together, best_of, keep".into()),
    }
}

/// Checks the name and the options right away, not when the pass runs.
fn pass_step(name: &str, options: Vec<(String, Value)>, from: Vec<String>, repeat: Repeat) -> Result<Step> {
    known(name)?;
    if name == PRUNE && !(options.is_empty() && from.is_empty()) {
        return Err("configuration: prune has no options".into());
    }
    if let Some(p) = pass::find(name) {
        let mut cx = pass::Context::new(p);
        for (k, v) in &options {
            if !cx.set(k, v.clone()) {
                return Err(format!("pass {name}: no option {k} that can be {v}").into());
            }
        }
    }
    Ok(Step::Pass { pass: name.into(), options, from, repeat })
}

fn print_steps(steps: &[Step], depth: usize, s: &mut String) {
    let pad = "  ".repeat(depth);
    let suffix = |r: &Repeat| {
        let times = match r {
            Repeat { times: 1, fixpoint: false, .. } => String::new(),
            Repeat { times, fixpoint: false, .. } => format!(", repeat = {times}"),
            Repeat { times, fixpoint: true, .. } => format!(", until = \"fixpoint\", max = {times}"),
        };
        if r.if_saved > 0.0 {
            format!("{times}, if_saved = {:?}", r.if_saved)
        } else {
            times
        }
    };
    for step in steps {
        match step {
            Step::Pass { pass, options, from, repeat } => {
                let mut options: String = options.iter().map(|(k, v)| format!(", {k} = {v}")).collect();
                if !from.is_empty() {
                    options.push_str(&format!(", from = {from:?}"));
                }
                s.push_str(&format!("{pad}{{ pass = {pass:?}{options}{} }},\n", suffix(repeat)));
            }
            Step::Group { steps, repeat, together } => {
                s.push_str(&format!("{pad}{{ {} = [\n", if *together { "together" } else { "steps" }));
                print_steps(steps, depth + 1, s);
                s.push_str(&format!("{pad}]{} }},\n", suffix(repeat)));
            }
            Step::Slices { size, steps } => {
                s.push_str(&format!("{pad}{{ slices = {size}, steps = [\n"));
                print_steps(steps, depth + 1, s);
                s.push_str(&format!("{pad}] }},\n"));
            }
            Step::Keep { name } => s.push_str(&format!("{pad}{{ keep = {name:?} }},\n")),
            Step::BestOf { branches } => {
                s.push_str(&format!("{pad}{{ best_of = [\n"));
                for b in branches {
                    s.push_str(&format!("{pad}  [\n"));
                    print_steps(b, depth + 2, s);
                    s.push_str(&format!("{pad}  ],\n"));
                }
                s.push_str(&format!("{pad}] }},\n"));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn presets_parse_and_print() {
        for (name, _) in PRESETS {
            let c = Config::preset(name).unwrap();
            assert_eq!(Config::parse(&c.print()).unwrap(), c, "{name}");
        }
    }

    #[test]
    fn all_prices_are_printed() {
        let c = Config::parse("minimise = { bytes = 1, compared = 0.5 }\nreplay_factor = 3").unwrap();
        assert!(c.print().contains("minimise = { inferences = 0.0, bytes = 1.0, walk = 0.0, compared = 0.5 }"));
        assert_eq!(Config::parse(&c.print()).unwrap(), c);
        let size = Size { inferences: 7, bytes: 10, walk: 100, compared: 4 };
        assert_eq!((c.minimise.cost(size), Objective::REPLAY.cost(size)), (12.0, 532.0));
    }

    #[test]
    fn mistakes_are_reported() {
        for bad in [
            "steps = [\"nonsense\"]",
            "steps = [{ pass = \"tidy\", nonsense = 1 }]",
            "nonsense = 1",
            "steps = [{ steps = [], best_of = [] }]",
            "steps = [{ steps = [], if_saved = 2 }]",
            "steps = [{ best_of = [], if_saved = 0.1 }]",
            "steps = [{ best_of = [[\"tidy\"]], repeat = 2 }]",
            "steps = [{ pass = \"prune\", nonsense = 1 }]",
            "steps = [{ slices = 0, steps = [] }]",
            "steps = [{ slices = 10 }]",
            "steps = [{ slices = 10, steps = [], repeat = 2 }]",
            "steps = [{ keep = \"x\" }, { slices = 10, steps = [{ pass = \"pick\", from = \"x\" }] }]",
            "minimise = \"beauty\"",
            "minimise = { beauty = 1 }",
            "walk_factor = 0.5",
            "replay_factor = 0.5",
            "steps = [{ pass = \"pick\", from = \"x\" }]",
            "steps = [{ best_of = [[{ keep = \"x\" }], [{ pass = \"pick\", from = \"x\" }]] }]",
        ] {
            assert!(Config::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn groups() {
        let c =
            Config::parse("steps = [{ best_of = [[\"tidy\"], []] }, { together = [\"tidy\"], until = \"fixpoint\", max = 3 }]").unwrap();
        let kept = "steps = [{ keep = \"x\" }, { pass = \"pick\", from = \"x\", rounds = 3 }]";
        let kept = Config::parse(kept).unwrap();
        assert_eq!(Config::parse(&kept.print()).unwrap(), kept);
        assert!(matches!(&c.steps[1], Step::Group { together: true, repeat: Repeat { times: 3, fixpoint: true, .. }, .. }));
    }
}
