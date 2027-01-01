//! The command line.

mod usage;

use inspect::{Error, Proof, Result};
use optimize::config::{Config, Objective, PRESETS, SECONDS};
use optimize::convert;
use optimize::merge::{Merged, Merger};
use optimize::outline::{run_again, Outline};
use optimize::pass::PASSES;
use optimize::pipeline::{has_room, memory_mb, peak_memory_mb, Event, Pipeline, Report, State};
use optimize::rebuild::REFUSED;
use optimize::split::{write_delta_for, Split};
use optimize::theory::{difference_for, further_axiom, meaning, meaning_in_any_order, theory, theory_with, Theory};
use optimize::trace::claims::Claims;
use optimize::trace::distinct::ready_for_claims;
use optimize::trace::pieces::{self, Map};
use optimize::trace::read::{self, read_back, Reader};
use optimize::trace::write::Size;
use optimize::trace::{claims_by_default, layout, prune::prune, prune::prune_only, write, HEADER_CLAIMS};
use std::collections::BTreeSet;
use std::fs::File;
use std::io::{BufRead, BufReader, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

/// Prints a line for the user. A closed or full standard error must not stop a
/// run of hours, as `eprintln!` would.
macro_rules! tell {
    ($($x:tt)*) => {{
        let _ = writeln!(std::io::stderr(), $($x)*);
    }};
}

#[derive(Clone, Copy, PartialEq)]
enum Command {
    Shrink,
    Prune,
    Merge,
    Split,
    Validate,
    Compare,
    Compact,
    Expand,
}

struct Args {
    command: Command,
    input: String,
    output: String,
    names: Vec<String>,
    config: Config,
    stats: Option<String>,
    quiet: bool,
    verify: bool,
    #[cfg_attr(not(feature = "verify"), allow(dead_code))]
    alpha: bool,
    /// read the output again?
    check: bool,
    /// None: as the input
    claims: Option<bool>,
    /// were passes chosen on the command line?
    passes: bool,
    read_weight: f64,
    families: bool,
    base: Vec<String>,
    any_order: bool,
}

impl Args {
    /// All files, for commands that take several.
    fn inputs(&self) -> impl Iterator<Item = &String> {
        std::iter::once(&self.input).chain(&self.names)
    }
    /// Does the output state its theorems, if these files are the inputs?
    fn claims<'a>(&self, mut inputs: impl Iterator<Item = &'a String>) -> Result<bool> {
        match self.claims {
            Some(c) => Ok(c),
            None => inputs.try_fold(false, |c, f| Ok(c || has_claims(f)?)).map(|c| claims_by_default(Some(c))),
        }
    }
}

/// Why the program stops, with its exit status.
#[cfg_attr(test, derive(Debug))]
enum Failure {
    /// 1: `validate`, `compare` or --verify has an answer, and it is no.
    #[cfg_attr(not(feature = "verify"), allow(dead_code))]
    Differs(String),
    /// 2: anything else, such as a mistake in the arguments or no file.
    Other(Error),
}

impl From<Error> for Failure {
    fn from(e: Error) -> Self {
        Failure::Other(e)
    }
}
impl From<String> for Failure {
    fn from(e: String) -> Self {
        Failure::Other(e.into())
    }
}
impl From<&'static str> for Failure {
    fn from(e: &'static str) -> Self {
        Failure::Other(e.into())
    }
}

/// More than any machine has, and few enough to start.
const THREADS: std::ops::RangeInclusive<usize> = 1..=1024;

/// The end of a command.
type End<T = ()> = std::result::Result<T, Failure>;

fn main() {
    let words = std::env::args_os().skip(1).map(|a| a.into_string().map_err(|a| format!("{a:?} is not in UTF-8").into()));
    let args = words.collect::<Result<_>>().and_then(parse).and_then(|args| args.map(can_write).transpose());
    let r = args.map_err(Failure::from).and_then(|args| match args {
        Some(args) => inspect::util::try_with_big_stack(|| match args.command {
            Command::Shrink | Command::Prune => shrink(&args),
            Command::Merge => merge(&args),
            Command::Split => split(&args),
            Command::Validate => validate(&args),
            Command::Compare => compare(&args),
            Command::Compact => compact(&args),
            Command::Expand => expand(&args),
        })
        .unwrap_or_else(|e| Err(format!("cannot start a thread with a large stack: {e}").into())),
        None => Ok(()),
    });
    let (why, status) = match r {
        Ok(()) => return,
        Err(Failure::Differs(e)) => (e, 1),
        Err(Failure::Other(e)) => (e.to_string(), 2),
    };
    tell!("holtrace-opt: {why}");
    std::process::exit(status);
}

/// Fails if the output cannot be written, before hours of work and not after.
fn can_write(args: Args) -> Result<Args> {
    let is_word = !args.input.contains(['.', '/']);
    if args.command == Command::Shrink && is_word && !Path::new(&args.input).exists() {
        return Err(format!("no command or file {}; --help shows the commands", args.input).into());
    }
    if let Some(f) = &args.stats {
        if args.config.only_prunes() {
            return Err("--stats reports on passes, and this run only prunes".into());
        }
        let there = places(Path::new(f));
        if args.inputs().chain([&args.output]).any(|g| !places(Path::new(g)).is_disjoint(&there)) {
            return Err(format!("--stats {f} would replace the input or the output").into());
        }
        drop(Output::create(f)?);
    }
    match args.command {
        Command::Validate | Command::Compare => {}
        Command::Split => {
            std::fs::create_dir_all(&args.output).map_err(|e| format!("{}: {e}", args.output))?;
            Output::create(&Path::new(&args.output).join("parts.mk").to_string_lossy())?;
        }
        _ => drop(Output::create(&args.output)?),
    }
    Ok(args)
}

/// None if there is nothing left to do.
fn parse(mut args: Vec<String>) -> Result<Option<Args>> {
    let command = match args.first().map(String::as_str) {
        Some("prune") => Command::Prune,
        Some("merge") => Command::Merge,
        Some("split") => Command::Split,
        Some("validate") => Command::Validate,
        Some("compare") => Command::Compare,
        Some("compact") => Command::Compact,
        Some("expand") => Command::Expand,
        _ => Command::Shrink,
    };
    let mut about = &usage::COMMANDS[0];
    if let Some(c) = args.first().and_then(|a| usage::Command::find(a)) {
        about = c;
        args.remove(0);
    }
    // a mistake in the arguments: also say how the command is used
    let wrong = |what: String| Error::from(format!("{what}\nusage: {}", about.line()));
    let mut config = None;
    let (mut output, mut stats, mut words) = (None, None, vec![]);
    let (mut quiet, mut print, mut verify, mut check) = (false, false, false, true);
    let mut alpha = false;
    let mut claims = None;
    let (mut passes, mut read_weight, mut families, mut base, mut any_order) = (false, 0.03, true, vec![], false);
    // an option for new common files of `split`?
    let mut common_files = false;
    let mut changes: Vec<(String, String)> = vec![];
    let mut it = args.into_iter();
    while let Some(word) = it.next() {
        if word == "--" {
            words.extend(it);
            break;
        }
        if !word.starts_with('-') || word == "-" {
            words.push(word);
            continue;
        }
        // --name=value
        let (a, mut given) = match word.split_once('=') {
            Some((a, v)) if a.starts_with("--") => (a, Some(v.to_string())),
            _ => (word.as_str(), None),
        };
        let a = match a {
            "-o" => "--output",
            "-h" => "--help",
            "-V" => "--version",
            _ => a,
        };
        let Some(option) = usage::OPTIONS.iter().find(|o| o.name == a) else {
            return Err(wrong(format!("unknown option {word}; --help shows all")));
        };
        if !about.has(a) {
            let name = if about.name.is_empty() { "a run without a command" } else { about.name };
            return Err(wrong(format!("{a} is no option of {name}")));
        }
        if option.value.is_empty() && given.is_some() {
            return Err(wrong(format!("{a} takes no value")));
        }
        let mut value = || given.take().or_else(|| it.next()).ok_or_else(|| wrong(format!("{a} needs a value")));
        match a {
            "--help" => {
                say(&about.help())?;
                return Ok(None);
            }
            "--version" => {
                say(concat!("holtrace-opt ", env!("CARGO_PKG_VERSION"), "\n"))?;
                return Ok(None);
            }
            "--list-passes" => {
                say(&list_passes())?;
                return Ok(None);
            }
            "--output" => output = Some(value()?),
            "--stats" => stats = Some(value()?),
            "--quiet" => quiet = true,
            // the comparison would only fail after all the work
            "--verify" if cfg!(not(feature = "verify")) => return Err(NO_VERIFIED.into()),
            "--verify" => verify = true,
            "--alpha" => alpha = true,
            "--no-check" => check = false,
            "--claims" => claims = Some(true),
            "--no-claims" => claims = Some(false),
            "--print-config" => print = true,
            "--base" => base.push(value()?),
            "--no-families" => (families, common_files) = (false, true),
            "--any-order" => any_order = true,
            "--read-weight" => {
                let v = value()?;
                common_files = true;
                read_weight = v.parse().ok().filter(|w| (0.0..=1e6).contains(w)).ok_or_else(|| format!("bad value for {a}: {v}"))?;
            }
            "--preset" => {
                config = Some(Config::preset(&value()?)?);
                passes = true;
            }
            "--config" => {
                passes = true;
                let f = value()?;
                let text = std::fs::read_to_string(&f).map_err(|e| format!("{f}: {e}"))?;
                config = Some(Config::parse(&text)?);
            }
            "--passes" | "--disable" | "--minimise" | "--seconds" | "--memory-mb" | "--threads" => changes.push((a.to_string(), value()?)),
            _ => return Err(wrong(format!("unknown option {a}; --help shows all"))),
        }
    }
    if command == Command::Split {
        let chosen = passes || changes.iter().any(|c| c.0 == "--passes");
        if !base.is_empty() && (chosen || print || !changes.is_empty()) {
            return Err(wrong(
                "no passes and no limits with --base: it stays as it is, and the inputs are shrunk one by one before".into(),
            ));
        }
        if !base.is_empty() && common_files {
            return Err(wrong("--read-weight and --no-families are for new common files, and --base has those".into()));
        }
        if !chosen && (print || !changes.is_empty()) {
            let name = changes.first().map_or("--print-config", |c| &c.0);
            return Err(wrong(format!("{name} needs passes: add --preset, --config or --passes")));
        }
    }
    let mut config = match config {
        Some(c) => c,
        None => Config::preset("default")?,
    };
    for (key, v) in changes {
        let bad = || Error::from(format!("bad value for {key}: {v}"));
        match key.as_str() {
            "--passes" => {
                config.set_passes(&v)?;
                passes = true;
            }
            "--disable" => config.set_disabled(&v)?,
            "--minimise" => config.minimise = Objective::named(&v).ok_or_else(bad)?,
            "--seconds" => config.seconds = v.parse().ok().filter(|s| SECONDS.contains(s)).ok_or_else(bad)?,
            "--memory-mb" => config.memory_mb = v.parse().map_err(|_| bad())?,
            _ => config.threads = v.parse().ok().filter(|n| THREADS.contains(n)).ok_or_else(bad)?,
        }
    }
    if any_order && base.is_empty() {
        return Err("--any-order is for --base; without it, all inputs keep their order".into());
    }
    if any_order && verify {
        return Err("no --verify with --any-order: it compares the order, too".into());
    }
    if command == Command::Expand && words.len() > 1 {
        return Err(wrong(format!("expand writes all theorems of its input; it takes no name like {}", words[1])));
    }
    if print {
        say(&config.print())?;
        return Ok(None);
    }
    if words.is_empty() {
        return Err(wrong("no input".into()));
    }
    let input = words.remove(0);
    if command == Command::Compare && !words.is_empty() {
        output = Some(words.remove(0));
    }
    if command == Command::Validate {
        output = Some(String::new());
    }
    let output = output
        .ok_or_else(|| wrong(if command == Command::Compare { "compare needs two traces".into() } else { "no output: use -o".into() }))?;
    if config.memory_mb > 0 && memory_mb().is_none() {
        tell!("holtrace-opt: warning: this system does not tell how much memory is in use; the memory limit has no effect");
    }
    Ok(Some(Args {
        command,
        input,
        output,
        names: words,
        config,
        stats,
        quiet,
        verify,
        alpha,
        check,
        claims,
        passes,
        read_weight,
        families,
        base,
        any_order,
    }))
}

/// Prints a text. A reader that stops early, such as `head`, is no error.
fn say(text: &str) -> Result<()> {
    match std::io::stdout().lock().write_all(text.as_bytes()) {
        Err(e) if e.kind() != ErrorKind::BrokenPipe => Err(format!("standard output: {e}").into()),
        _ => Ok(()),
    }
}

fn list_passes() -> String {
    let mut text = String::from("prune\n    drops lines that the theorems do not need; always runs first\n");
    for p in PASSES {
        text += &format!("{}\n    {}\n", p.name(), p.about());
        for o in p.options() {
            text += &format!("    {} = {}: {}\n", o.name, o.default, o.about);
        }
    }
    text + &format!("\nPresets: {}\n", PRESETS.iter().map(|p| p.0).collect::<Vec<_>>().join(", "))
}

fn shrink(args: &Args) -> End {
    let started = Instant::now();
    if args.command == Command::Prune || args.config.only_prunes() {
        let mut out = Output::create(&args.output)?;
        let blame = |e: Error| {
            let file = if e.0.starts_with("cannot write") { &args.output } else { &args.input };
            format!("{file}: {e}")
        };
        let claims = args.claims([&args.input].into_iter())?;
        if claims == has_claims(&args.input)? {
            prune(&mut open(&args.input)?, &args.names, args.config.threads, &mut out.file).map_err(blame)?;
            if args.check {
                // The lines come from the input, which no kernel has seen. So there
                // is nothing to compare, and an error is most likely one of the input.
                read::read(&out.text()?)
                    .map_err(|e| format!("{}: the lines for these theorems are no proof: {e}; nothing is written", args.input))?;
            }
        } else {
            // only a kernel knows the theorems, and which terms are only in claims
            let mut lines = vec![];
            prune(&mut open(&args.input)?, &args.names, args.config.threads, &mut lines).map_err(blame)?;
            let (mut p, mut o) = read::read(&lines).map_err(|e| format!("{}: {e}", args.input))?;
            drop(lines);
            if claims {
                let s = ready_for_claims(State::compact(p, o, args.config.threads)?, args.config.threads)?;
                (p, o) = (s.proof, s.outline);
            }
            let stated = claims.then(|| Claims::new(&mut p));
            layout::write(&p, &o, stated.as_ref(), args.config.threads, &mut out.file).map_err(blame)?;
            if args.check {
                let said = theory(&p, &o.named);
                drop((p, stated));
                out.compare(claims, &said)?;
            }
        }
        if args.verify {
            compare_traces(&args.input, &out.temporary, &args.names)?;
            tell_verified(args);
        }
        return Ok(out.finish()?);
    }

    // read what the theorems need, and note what it says
    let claims = args.claims([&args.input].into_iter())?;
    let (proof, outline, input_bytes) = read_needed(&args.input, &args.names, args.config.threads)?;
    let bound_hypothesis = bound_hypothesis_error(&args.input, &proof, &outline);
    if !cfg!(feature = "verify") {
        if let Some(error) = bound_hypothesis {
            return Err(error.into());
        }
    }
    // Check the output independently when hypothesis spelling can change.
    let verify = args.verify || bound_hypothesis.is_some();
    let said = theory(&proof, &outline.named);
    let s = State::compact(proof, outline, args.config.threads)?;
    let before = s.size;
    if !args.quiet {
        show_line("read", before, before, started.elapsed().as_secs_f64(), "");
    }

    let lines = Progress::default();
    let progress = |e: Event| {
        if !args.quiet {
            lines.show(e)
        }
    };
    let pipeline = Pipeline::new(&args.config, started, &progress);
    let (s, reports) = pipeline.run(s);
    let limited = pipeline.limit_reached();
    if limited && !args.quiet {
        tell!("limit of time or memory reached: the other passes are left out");
    }

    // the lines of the input may be better as they were
    let pruned = (claims == has_claims(&args.input)?).then_some(Size { bytes: input_bytes, ..before });
    let after = write_better(args, s, claims, pruned, &said, verify)?;
    if !args.quiet {
        show_line("written", before, after, started.elapsed().as_secs_f64(), "");
    }
    if let Some(f) = &args.stats {
        let mut out = Output::create(f)?;
        let text = stats(before, after, started.elapsed().as_secs_f64(), limited, &reports);
        out.file.write_all(text.as_bytes()).map_err(|e| format!("{f}: {e}"))?;
        out.finish()?;
    }
    Ok(())
}

fn open(input: &str) -> Result<File> {
    File::open(input).map_err(|e| format!("{input}: {e}").into())
}

/// Writes the proof `s`, with claims or without them, or the pruned input if
/// that has the size `pruned` and `s` is not better. Fails if the file does not
/// say what `said` says. Returns the size of what is written.
fn write_better(args: &Args, mut s: State, claims: bool, pruned: Option<Size>, said: &Theory, verify: bool) -> End<Size> {
    if claims {
        s = ready_for_claims(s, args.config.threads)?;
    }
    run_unless_checked(args, &s)?;
    let mut bytes = vec![];
    let stated = claims.then(|| Claims::new(&mut s.proof));
    // what the check on several threads compares with
    let mut written: Option<(Proof, Map)> = None;
    let mut after = if args.config.relay && !claims && args.check && args.config.threads > 1 {
        let (size, map) = layout::write_with_map(&s.proof, &s.outline, args.config.threads, &mut bytes)?;
        if has_room(&args.config, CHECK_MB * args.config.threads as u64) {
            s.proof.sleep();
            written = Some((std::mem::take(&mut s.proof), map));
        }
        size
    } else if args.config.relay {
        layout::write(&s.proof, &s.outline, stated.as_ref(), args.config.threads, &mut bytes)?
    } else {
        write::write(&s.proof, &s.outline, stated.as_ref(), &mut bytes)?
    };
    after.compared = s.size.compared;
    drop((s, stated));
    let mut out = Output::create(&args.output)?;
    if let Some(pruned) = pruned.filter(|&p| !args.config.minimise.better(after, p)) {
        let mut lines = vec![];
        prune_only(&mut open(&args.input)?, &args.names, args.config.threads, &mut lines)?;
        // the claims of the input may have another order of hypotheses than
        // those of HOL Light, which other checkers want
        if !claims || read_back(&lines, claims).is_ok() {
            (bytes, after) = (lines, pruned);
            written = None;
        }
    }
    out.file.write_all(&bytes).map_err(|e| format!("{}: {e}", args.output))?;
    drop(bytes);
    match &written {
        _ if !args.check => {}
        Some((p, map)) => out.compare_with(p, map, args.config.threads, said)?,
        None => out.compare(claims, said)?,
    }
    drop(written);
    if verify {
        compare_parts(&args.input, &[&out.temporary], &args.names, true)?;
        tell_verified(args);
    }
    out.finish()?;
    Ok(after)
}

fn tell_verified(args: &Args) {
    if !args.quiet {
        tell!("verified");
    }
}

/// Runs the inferences of the result, unless they are run when the output is
/// read again. Passes hand on copies of inferences that were run before.
fn run_unless_checked(args: &Args, s: &State) -> Result<()> {
    if !args.check {
        run_again(&s.proof, &s.outline, args.config.threads).map_err(|e| format!("internal error: {e}; nothing is written"))?;
    }
    Ok(())
}

/// The inputs in one proof, their size together, and what each of them says.
fn read_all(args: &Args, started: Instant) -> Result<(Merged, Size, Vec<Theory>)> {
    let mut m = Merger::default();
    let mut sum = Size::default();
    let mut said = vec![];
    for f in args.inputs() {
        let (p, o, bytes) = read_needed(f, &[], args.config.threads)?;
        if let Some(error) = bound_hypothesis_error(f, &p, &o) {
            return Err(error.into());
        }
        m.add(&p, &o).map_err(|e| format!("{f}: {e}"))?;
        sum.inferences += p.len() as u64;
        sum.bytes += bytes;
        said.push(meaning(&p, &o.named));
        if !args.quiet {
            let size = Size { inferences: p.len() as u64, bytes, ..Size::default() };
            show_line("read", size, size, started.elapsed().as_secs_f64(), f);
        }
    }
    Ok((m.finish()?, sum, said))
}

fn merge(args: &Args) -> End {
    let started = Instant::now();
    let claims = args.claims(args.inputs())?;
    let (mut m, sum, said) = read_all(args, started)?;
    if claims {
        m.add_claims();
    }
    let mut bytes = vec![];
    let size = m.write(&mut bytes).map_err(|e| format!("these inputs do not fit into one file, but `split` may help: {e}"))?;
    let names: Vec<Vec<String>> = m.inputs.iter().map(|x| x.names.clone()).collect();
    drop(m);
    let mut out = Output::create(&args.output)?;
    out.file.write_all(&bytes).map_err(|e| format!("{}: {e}", args.output))?;
    drop(bytes);
    if args.check {
        // does it say what each input says?
        let (p, o) = out.read_back(claims)?;
        for ((f, names), said) in args.inputs().zip(&names).zip(&said) {
            let named: Vec<_> = o.named.iter().filter(|n| names.contains(&n.1)).cloned().collect();
            if let Some(d) = difference_for(&p, &named, said) {
                return Err(format!("internal error: the output would not say what {f} says ({d}); nothing is written").into());
            }
        }
        if let Some(t) = further_axiom(&p, &said) {
            return Err(format!("internal error: no input has the axiom {t} of the output; nothing is written").into());
        }
    }
    if args.verify {
        verify_merged(&args.inputs().map(String::as_str).collect::<Vec<_>>(), &out.temporary, &args.output)?;
        tell_verified(args);
    }
    out.finish()?;
    if !args.quiet {
        show_line("written", sum, size, started.elapsed().as_secs_f64(), "");
    }
    Ok(())
}

/// A file of `split`.
struct PartFile {
    path: String,
    /// the file that it continues
    after: Option<usize>,
    /// the input whose rest it has
    input: Option<usize>,
    /// if this run writes it
    new: Option<Output>,
}

fn split(args: &Args) -> End {
    let started = Instant::now();
    let stem = |f: &String| Path::new(f).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let stems: Vec<String> = args.inputs().map(stem).collect();
    // parts.mk separates names by blanks and has a colon after the first one
    if let Some(s) = stems.iter().find(|s| s.contains(|c: char| c.is_whitespace() || c == ':')) {
        return Err(format!("{s}: a name with a blank or a colon does not fit into parts.mk; rename the input").into());
    }
    for f in &args.base {
        let name = name_from(Path::new(&args.output), Path::new(f))?;
        if name.contains(char::is_whitespace) {
            return Err(format!("{name}: a name with a blank does not fit into parts.mk; move the file of --base").into());
        }
    }
    let mut seen = BTreeSet::new();
    if let Some(s) = stems.iter().find(|s| !seen.insert(*s)) {
        return Err(format!("two inputs for {s}.delta").into());
    }
    let mut total = Size::default();
    let mut show = |file: &PartFile, size: Size| {
        total.inferences += size.inferences;
        total.bytes += size.bytes;
        if !args.quiet {
            show_line("", size, size, started.elapsed().as_secs_f64(), &file.path);
        }
    };
    let create = |name: String, after: Option<usize>, input: Option<usize>| -> Result<PartFile> {
        std::fs::create_dir_all(&args.output).map_err(|e| format!("{}: {e}", args.output))?;
        let path = Path::new(&args.output).join(name).to_string_lossy().into_owned();
        Ok(PartFile { new: Some(Output::create(&path)?), path, after, input })
    };
    let delta = |k: usize, after| create(format!("{}.delta", stems[k]), Some(after), Some(k));
    let meaning = if args.any_order { meaning_in_any_order } else { meaning };

    keep_used_files(args, &stems)?;
    let mut files: Vec<PartFile> = vec![];
    let (mut sum, mut said, mut names) = (Size::default(), vec![], vec![]);
    let claims;
    if args.base.is_empty() {
        claims = args.claims(args.inputs())?;
        let mut m;
        (m, sum, said) = read_all(args, started)?;
        names.extend(m.inputs.iter().map(|x| x.names.clone()));
        if args.passes {
            let lines = Progress::default();
            let progress = |e: Event| {
                if !args.quiet {
                    lines.show(e)
                }
            };
            let s = State::compact(m.proof, m.outline, args.config.threads)?;
            let (s, _) = Pipeline::new(&args.config, started, &progress).run(s);
            run_unless_checked(args, &s)?;
            (m.proof, m.outline) = (s.proof, s.outline);
        }
        if claims {
            m.add_claims();
        }
        let mut parts = Split::new(&m, args.read_weight, args.families)?;
        parts.threads = args.config.threads;
        let mut open = vec![];
        for (k, x) in parts.pieces.iter().enumerate() {
            let mut f = match x.after {
                None => create("base.50".into(), None, None)?,
                Some(after) if x.last => delta(x.inputs[0], after)?,
                after => create(format!("family-{}.50", files.iter().filter(|f| f.input.is_none()).count()), after, None)?,
            };
            close(&mut open, x.after);
            let (size, numbers) = parts.write(k, open.last().map(|x| &x.1), f.file()?)?;
            show(&f, size);
            files.push(f);
            open.push((k, numbers));
        }
    } else {
        let mut base = Reader::new(Proof::new());
        for (k, path) in args.base.iter().enumerate() {
            files.push(PartFile { path: path.clone(), after: k.checked_sub(1), input: None, new: None });
            files[k].read_base(&mut base)?;
        }
        claims = base.claims();
        if args.claims.is_some_and(|c| c != claims) {
            return Err(format!("the base has {}claims, and a delta must be the same", if claims { "" } else { "no " }).into());
        }
        let last = files.len() - 1;
        for (k, path) in args.inputs().enumerate() {
            let (p, o, bytes) = read_needed(path, &[], args.config.threads)?;
            if let Some(error) = bound_hypothesis_error(path, &p, &o) {
                return Err(error.into());
            }
            if let Some((_, name)) = o.named.iter().find(|n| base.named.iter().any(|b| b.1 == n.1)) {
                return Err(format!("{path}: the base has a theorem {name} already").into());
            }
            sum.inferences += p.len() as u64;
            sum.bytes += bytes;
            said.push(meaning(&p, &o.named));
            names.push(o.named.iter().map(|n| n.1.clone()).collect());
            let mut f = delta(k, last)?;
            let size = write_delta_for(&base, &p, &o, args.any_order, f.file()?).map_err(|e| format!("{path}: {e}"))?;
            show(&f, size);
            files.push(f);
        }
    }

    // Read them again as a checker does, joined for each input: do they say
    // what it says?
    let inputs: Vec<&String> = args.inputs().collect();
    for (k, f) in files.iter().enumerate() {
        let Some(input) = f.input else { continue };
        let parts = chain(&files, Some(k));
        if args.check {
            let text = parts.iter().map(|&j| files[j].text()).collect::<Result<Vec<_>>>()?.concat();
            let (p, o) =
                read_back(&text, claims).map_err(|e| format!("internal error: {} and the files before it are no trace: {e}", f.path))?;
            drop(text);
            // a file before may have theorems of its own
            let named: Vec<_> = o.named.into_iter().filter(|n| names[input].contains(&n.1)).collect();
            if let Some(d) = meaning(&p, &named).difference(&said[input]) {
                let input = inputs[input];
                return Err(format!("internal error: the output would not say what {input} says ({d}); nothing is written").into());
            }
        }
        if args.verify {
            let parts: Vec<&str> = parts.into_iter().map(|j| files[j].now()).collect();
            compare_parts(inputs[input], &parts, &names_in(inputs[input])?, false)?;
        }
    }
    if args.verify {
        tell_verified(args);
    }
    // other runs can add proofs to the same directory at the same time
    let _lock = lock(&args.output)?;
    keep_used_files(args, &stems)?;
    let list = list_parts(args, &files, &stems)?;
    files.into_iter().filter_map(|f| f.new).chain([list]).try_for_each(Output::finish)?;
    if !args.quiet {
        show_line("written", sum, total, started.elapsed().as_secs_f64(), "");
    }
    Ok(())
}

impl PartFile {
    /// where it is for now
    fn now(&self) -> &str {
        self.new.as_ref().map_or(&self.path, |o| &o.temporary)
    }
    fn file(&mut self) -> Result<&mut File> {
        self.new.as_mut().map(|o| &mut o.file).ok_or_else(|| "not a file to write".into())
    }
    fn text(&self) -> Result<Vec<u8>> {
        if let Some(new) = &self.new {
            return new.text();
        }
        std::fs::read(self.now()).map_err(|e| format!("{}: {e}", self.path).into())
    }
    /// Reads a file of `--base` after the files that it continues. Fails if no
    /// further file can continue it.
    fn read_base(&self, r: &mut Reader) -> Result<()> {
        let text = self.text()?;
        let first = self.after.is_none();
        if text.last().is_some_and(|&c| c != b'\n') {
            return Err(format!("{}: no file can continue this one, because its last line does not end", self.path).into());
        }
        let done = if first { r.read(&text) } else { r.read_part(&text) };
        done.map_err(|e| format!("{}: {e}", self.path))?;
        match r.is_numbered() {
            true => Ok(()),
            false => Err(format!("{}: no file can continue this one, because it does not state all of its theorems", self.path).into()),
        }
    }
}

/// This file after those that it continues.
fn chain(files: &[PartFile], last: Option<usize>) -> Vec<usize> {
    let mut all: Vec<usize> = std::iter::successors(last, |&k| files[k].after).collect();
    all.reverse();
    all
}

/// Waits until no other run replaces files in this directory. The lock ends with
/// the result. Its file stays: another run may wait for it.
fn lock(directory: &str) -> Result<File> {
    let path = Path::new(directory).join("parts.lock");
    let lock = || {
        let f = File::options().write(true).create(true).truncate(false).open(&path)?;
        f.lock().map(|()| f)
    };
    lock().map_err(|e| format!("{}: {e}", path.display()).into())
}

/// The proofs in the file `parts.mk` of this directory, if there is one, and
/// the names of their files.
fn listed_parts(directory: &str) -> Result<Vec<(String, String)>> {
    let path = Path::new(directory).join("parts.mk");
    if !path.exists() {
        return Ok(vec![]);
    }
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(text.lines().filter_map(|l| l.split_once(": ")).map(|(a, b)| (a.into(), b.into())).collect())
}

/// The place of a file without links in the path to it, and the file that is
/// there.
fn places(path: &Path) -> BTreeSet<PathBuf> {
    let parent = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let place = std::fs::canonicalize(parent).ok().zip(path.file_name()).map(|(d, name)| d.join(name));
    std::fs::canonicalize(path).into_iter().chain(place).collect()
}

/// Fails if the output would replace a file that is used further: an input, one
/// of `--base`, or one that `parts.mk` lists for a proof that is not an input.
fn keep_used_files(args: &Args, stems: &[String]) -> Result<()> {
    let output = Path::new(&args.output);
    let mut used: Vec<(PathBuf, String)> = args.base.iter().map(|f| (f.into(), "it is a file of --base".into())).collect();
    used.extend(args.inputs().map(|f| (f.into(), "it is an input".into())));
    for (proof, parts) in listed_parts(&args.output)? {
        if !stems.iter().any(|s| proof == format!("{s}.50")) {
            used.extend(parts.split(' ').map(|f| (output.join(f), format!("{proof} needs it, too, see parts.mk"))));
        }
    }
    let used: Vec<(BTreeSet<PathBuf>, String)> = used.into_iter().map(|(f, why)| (places(&f), why)).collect();
    // there are fewer families than inputs
    let shared = if args.base.is_empty() { stems.len() } else { 0 };
    let shared = (0..shared).map(|k| if k == 0 { "base.50".into() } else { format!("family-{k}.50") });
    for name in stems.iter().map(|s| format!("{s}.delta")).chain(["parts.mk".into()]).chain(shared) {
        let new = output.join(name);
        let there = places(&new);
        if let Some((_, why)) = used.iter().find(|u| !u.0.is_disjoint(&there)) {
            return Err(format!("the output would replace {}, but {why}; use another directory or name", new.display()).into());
        }
    }
    Ok(())
}

/// The name of a file for a reader in this directory.
fn name_from(directory: &Path, file: &Path) -> Result<String> {
    let real = |p: &Path| std::fs::canonicalize(p).map_err(|e| format!("{}: {e}", p.display()));
    let (here, file) = (real(directory)?, real(file)?);
    Ok(file.strip_prefix(&here).unwrap_or(&file).to_string_lossy().into_owned())
}

/// Writes a file with a line for each proof, which has the names of its files
/// in their order. It keeps the lines of other proofs.
fn list_parts(args: &Args, files: &[PartFile], stems: &[String]) -> Result<Output> {
    let path = Path::new(&args.output).join("parts.mk").to_string_lossy().into_owned();
    let mut lines = listed_parts(&args.output)?;
    let name = |f: &PartFile| -> Result<String> {
        // a file of this run has a name in this directory, but is not there yet
        match f.new {
            None => name_from(Path::new(&args.output), Path::new(&f.path)),
            Some(_) => Ok(Path::new(&f.path).file_name().unwrap_or_default().to_string_lossy().into_owned()),
        }
    };
    for (k, f) in files.iter().enumerate() {
        if let Some(input) = f.input {
            let proof = format!("{}.50", stems[input]);
            let parts = chain(files, Some(k)).into_iter().map(|j| name(&files[j])).collect::<Result<Vec<_>>>()?.join(" ");
            match lines.iter_mut().find(|l| l.0 == proof) {
                Some(line) => line.1 = parts,
                None => lines.push((proof, parts)),
            }
        }
    }
    let mut out = Output::create(&path)?;
    let text: String = lines.into_iter().map(|(proof, parts)| format!("{proof}: {parts}\n")).collect();
    out.file.write_all(text.as_bytes()).map_err(|e| format!("{path}: {e}"))?;
    Ok(out)
}

/// Leaves only this file, and those that it continues, on the stack.
fn close<T>(open: &mut Vec<(usize, T)>, last: Option<usize>) {
    while open.last().is_some_and(|x| Some(x.0) != last) {
        open.pop();
    }
}

/// Does the first line say that the trace has claims?
fn has_claims(file: &str) -> Result<bool> {
    let mut line = vec![];
    let f = File::open(file).map_err(|e| format!("{file}: {e}"))?;
    BufReader::new(f).read_until(b'\n', &mut line).map_err(|e| format!("{file}: {e}"))?;
    Ok(line.trim_ascii_end() == HEADER_CLAIMS)
}

const NO_VERIFIED: &str = "built without the feature \"verify\"";

/// Compares two traces with the verified kernel, as they are: neither
/// `prune` nor anything else of this program prepares them. No names: all.
fn compare_traces(input: &str, output: &str, names: &[String]) -> End {
    compare_parts(input, &[output], names, false)
}

/// The names of the theorems in this file. The verified checker reads them
/// itself, so that no other part of this program decides what is compared.
#[cfg(feature = "verify")]
fn names_in(file: &str) -> End<Vec<String>> {
    let f = File::open(file).map_err(|e| format!("{file}: {e}"))?;
    verify::names(BufReader::with_capacity(1 << 20, f)).map_err(|e| match e {
        verify::Refusal::Differs(e) | verify::Refusal::Unclear(e) => format!("{file}: {e}").into(),
    })
}

#[cfg(not(feature = "verify"))]
fn names_in(_: &str) -> End<Vec<String>> {
    Err(NO_VERIFIED.into())
}

/// Does the output of a merge have the theorems of all inputs, no others, and
/// only their axioms?
fn verify_merged(inputs: &[&str], output: &str, name: &str) -> End {
    let proved: BTreeSet<String> = names_in(output)?.into_iter().collect();
    let (mut all, mut further) = (BTreeSet::new(), true);
    for input in inputs {
        let names = names_in(input)?;
        if let Some(n) = names.iter().find(|n| !proved.contains(*n)) {
            return Err(Failure::Differs(format!("{input}, {output}: the output has no theorem named {n}")));
        }
        further &= !compare_merged(input, output, name, &names)?;
        all.extend(names);
    }
    if let Some(n) = proved.difference(&all).next() {
        return Err(Failure::Differs(format!("{output}: no input has a theorem named {n}")));
    }
    // else it has only the axioms of one input
    if further {
        compare_axioms(inputs, output)?;
    }
    Ok(())
}

/// Has this file only axioms of the inputs?
#[cfg(feature = "verify")]
fn compare_axioms(inputs: &[&str], output: &str) -> End {
    let open = |f: &str| File::open(f).map(|x| BufReader::with_capacity(1 << 20, x)).map_err(|e| format!("{f}: {e}"));
    let files = inputs.iter().map(|f| open(f)).collect::<std::result::Result<Vec<_>, _>>()?;
    verify::axioms_of(files, open(output)?).map_err(|e| match e {
        verify::Refusal::Differs(e) => Failure::Differs(format!("{output}: {e}")),
        verify::Refusal::Unclear(e) => e.into(),
    })
}

#[cfg(not(feature = "verify"))]
fn compare_axioms(_: &[&str], _: &str) -> End {
    Err(NO_VERIFIED.into())
}

/// The same for one input of a merge. The output may have axioms of the others.
/// Then what the theorems of this input need is written to a file next to
/// `name`, and compared with the input and with the output. The result tells if
/// the output has only axioms of this input.
fn compare_merged(input: &str, output: &str, name: &str, names: &[String]) -> End<bool> {
    if compare_traces(input, output, names).is_ok() {
        return Ok(true);
    }
    let mut part = Output::create(name)?;
    prune_only(&mut File::open(output).map_err(|e| format!("{output}: {e}"))?, names, 1, &mut part.file)?;
    compare_traces(input, &part.temporary, names)?;
    // here, a mistake in either file is one of the output
    compare_traces(output, &part.temporary, names).map_err(|e| match e {
        Failure::Other(e) => Failure::Differs(e.0.into_owned()),
        e => e,
    })?;
    Ok(false)
}

/// The same for an output in several files, one after the other.
#[cfg(feature = "verify")]
fn compare_parts(input: &str, output: &[&str], names: &[String], alpha: bool) -> End {
    use std::io::Read;
    let open = |file: &str| File::open(file).map_err(|e| format!("{file}: {e}"));
    let mut all: Box<dyn Read> = Box::new(std::io::empty());
    for file in output {
        all = Box::new(all.chain(open(file)?));
    }
    let (old, new) = (BufReader::with_capacity(1 << 20, open(input)?), BufReader::with_capacity(1 << 20, all));
    compare_readers(old, new, names, input, &output.join(" + "), alpha)
}

#[cfg(feature = "verify")]
fn compare_readers(
    old: impl std::io::BufRead,
    new: impl std::io::BufRead,
    names: &[String],
    input: &str,
    output: &str,
    alpha: bool,
) -> End {
    let result = if alpha { verify::compare_alpha(old, new, names) } else { verify::compare(old, new, names) };
    result.map_err(|e| match e {
        verify::Refusal::Differs(e) => Failure::Differs(format!("{input}, {output}: {e}")),
        verify::Refusal::Unclear(e) => format!("{input}, {output}: {e}").into(),
    })
}

/// Read an ordinary trace for comparison, expanding compact input as needed.
#[cfg(feature = "verify")]
fn ordinary(file: &str) -> Result<Box<dyn std::io::BufRead>> {
    let mut f = BufReader::with_capacity(1 << 20, open(file)?);
    let start = f.fill_buf().map_err(|e| format!("{file}: {e}"))?;
    if !start.starts_with(b"HOLTrace-c ") {
        return Ok(Box::new(f));
    }
    let mut data = Vec::new();
    std::io::Read::read_to_end(&mut f, &mut data).map_err(|e| format!("{file}: {e}"))?;
    let lines = compact::expand_compact_bytes(&data, false).map_err(|e| format!("{file}: {e}"))?;
    Ok(Box::new(std::io::Cursor::new(lines)))
}

/// The command `validate`: replays one trace and prints what it proves.
#[cfg(feature = "verify")]
fn validate(args: &Args) -> End {
    let input = BufReader::with_capacity(1 << 20, open(&args.input)?);
    let valid = verify::validate(input, &args.names).map_err(|e| match e {
        verify::Refusal::Differs(e) => Failure::Differs(format!("{}: not valid: {e}", args.input)),
        verify::Refusal::Unclear(e) => {
            let file = args.names.iter().find(|n| Path::new(n).is_file());
            let hint = file.map_or(String::new(), |n| format!("; to compare it with the file {n}, use `compare`"));
            format!("{}: {e}{hint}", args.input).into()
        }
    })?;
    if args.quiet {
        return Ok(());
    }
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    match valid.write(&args.names, &mut out).and_then(|()| out.flush()) {
        Err(e) if e.kind() != ErrorKind::BrokenPipe => Err(format!("standard output: {e}").into()),
        _ => Ok(()),
    }
}

/// The command `compare`: do two traces prove the same?
#[cfg(feature = "verify")]
fn compare(args: &Args) -> End {
    compare_readers(ordinary(&args.input)?, ordinary(&args.output)?, &args.names, &args.input, &args.output, args.alpha)
}

#[cfg(not(feature = "verify"))]
fn validate(_: &Args) -> End {
    Err(NO_VERIFIED.into())
}

#[cfg(not(feature = "verify"))]
fn compare(_: &Args) -> End {
    Err(NO_VERIFIED.into())
}

#[cfg(not(feature = "verify"))]
fn compare_parts(_: &str, _: &[&str], _: &[String], _: bool) -> End {
    Err(NO_VERIFIED.into())
}

/// Reads what the theorems need. Also returns the length of this text.
fn read_needed(input: &str, names: &[String], threads: usize) -> Result<(Proof, Outline, u64)> {
    let mut pruned = vec![];
    prune_only(&mut File::open(input).map_err(|e| format!("{input}: {e}"))?, names, threads, &mut pruned)
        .map_err(|e| format!("{input}: {e}"))?;
    read_for_rewrite(input, &pruned, threads)
}

fn read_for_rewrite(input: &str, data: &[u8], threads: usize) -> Result<(Proof, Outline, u64)> {
    let (proof, outline) = read::read_with(data, threads).map_err(|e| format!("{input}: {e}"))?;
    if outline.named.is_empty() {
        return Err(format!("{input}: {}", optimize::trace::prune::NO_NAMES).into());
    }
    Ok((proof, outline, data.len() as u64))
}

fn bound_hypothesis_error(input: &str, proof: &Proof, outline: &Outline) -> Option<String> {
    let name = outline.named.iter().find(|n| proof.hyps(proof.hyps_id(n.0)).iter().any(|&h| !proof.is_named(h)))?;
    Some(format!("{input}: {} has a hypothesis with bound variables; this is not supported", name.1))
}

fn compact_candidate(args: &Args, source: &[u8], started: Instant) -> Result<Vec<u8>> {
    let (proof, outline, input_bytes) = read_for_rewrite(&args.input, source, args.config.threads)?;
    if let Some(error) = bound_hypothesis_error(&args.input, &proof, &outline) {
        return Err(error.into());
    }
    let s = State::compact(proof, outline, args.config.threads)?;
    if !args.quiet {
        show_line("read", s.size, s.size, started.elapsed().as_secs_f64(), &format!("from {input_bytes} bytes"));
    }
    let (bytes, said) = convert::compact(s)?;
    if args.check {
        convert::compare(&bytes, &said)?;
    }
    Ok(bytes)
}

fn compact(args: &Args) -> End {
    let started = Instant::now();
    let mut source = Vec::new();
    if args.names.is_empty() {
        source = std::fs::read(&args.input).map_err(|e| format!("{}: {e}", args.input))?;
    } else {
        prune_only(
            &mut File::open(&args.input).map_err(|e| format!("{}: {e}", args.input))?,
            &args.names,
            args.config.threads,
            &mut source,
        )?;
    }
    let candidate = compact_candidate(args, &source, started);
    #[cfg(feature = "verify")]
    let bytes = {
        let (proposal, detail) = match candidate {
            Ok(bytes) => (Some(bytes), None),
            Err(e) => (None, Some(e)),
        };
        let proposed = proposal.clone();
        let bytes = match (compact::compact_bytes(&source, proposal), &detail) {
            (Ok(bytes), _) => bytes,
            // The ordinary reader can identify the duplicate name or malformed claim.
            (Err(compact::CanonicalError::Record(_, compact::ReadError::Syntax(_) | compact::ReadError::Inference)), Some(_)) => {
                return Err(detail.unwrap().into());
            }
            (Err(reason), _) => return Err(format!("{}: {reason}", args.input).into()),
        };
        if proposed.is_none_or(|p| p != bytes) {
            let why = detail.map_or("the checker did not accept the shorter file".to_string(), |e| e.to_string());
            tell!("warning: {why}");
            tell!("warning: {} has every step written out and is larger than usual", args.output);
        }
        bytes
    };
    #[cfg(not(feature = "verify"))]
    let bytes = candidate?;
    let mut out = Output::create(&args.output)?;
    out.file.write_all(&bytes).map_err(|e| format!("{}: {e}", args.output))?;
    if args.check || args.verify {
        out.check_bytes(&bytes)?;
    }
    #[cfg(feature = "verify")]
    if args.verify {
        if !args.names.is_empty() {
            compare_readers(
                BufReader::new(open(&args.input)?),
                std::io::Cursor::new(&source),
                &args.names,
                &args.input,
                &args.output,
                false,
            )?;
        }
        tell_verified(args);
    }
    out.finish()?;
    if !args.quiet {
        tell!("written    {} bytes, {:.2} s", bytes.len(), started.elapsed().as_secs_f64());
    }
    Ok(())
}

#[cfg(feature = "verify")]
fn expand(args: &Args) -> End {
    let started = Instant::now();
    let source = std::fs::read(&args.input).map_err(|e| format!("{}: {e}", args.input))?;
    let claimed = args.claims.unwrap_or(claims_by_default(None));
    let bytes = compact::expand_compact_bytes(&source, claimed).map_err(|e| format!("{}: {e}", args.input))?;
    let mut out = Output::create(&args.output)?;
    out.file.write_all(&bytes).map_err(|e| format!("{}: {e}", args.output))?;
    if args.check {
        out.check_bytes(&bytes)?;
    }
    out.finish()?;
    if !args.quiet {
        tell!("written    {} bytes, {:.2} s", bytes.len(), started.elapsed().as_secs_f64());
    }
    Ok(())
}

#[cfg(not(feature = "verify"))]
fn expand(args: &Args) -> End {
    let started = Instant::now();
    let data = std::fs::read(&args.input).map_err(|e| format!("{}: {e}", args.input))?;
    let mut s = convert::expand(&data).map_err(|e| format!("{}: {e}", args.input))?;
    let claims = args.claims.unwrap_or(claims_by_default(None));
    if claims {
        s = ready_for_claims(s, args.config.threads)?;
    }
    run_unless_checked(args, &s)?;
    if !args.quiet {
        show_line("replayed", s.size, s.size, started.elapsed().as_secs_f64(), &format!("from {} bytes", data.len()));
    }
    let mut out = Output::create(&args.output)?;
    let stated = claims.then(|| Claims::new(&mut s.proof));
    layout::write(&s.proof, &s.outline, stated.as_ref(), args.config.threads, &mut out.file)?;
    if args.check {
        let said = theory(&s.proof, &s.outline.named);
        drop((s, stated));
        out.compare(claims, &said)?;
    }
    Ok(out.finish()?)
}

/// The memory for each thread that checks pieces of a file.
const CHECK_MB: u64 = 200;

/// Fails if an output says something else than it should.
fn same(output: &Theory, said: &Theory) -> Result<()> {
    match output.difference(said) {
        Some(d) => Err(format!("internal error: the output says something else ({d}); nothing is written").into()),
        None => Ok(()),
    }
}

/// A file that gets its name only when it is complete.
struct Output {
    file: File,
    temporary: String,
    name: String,
}

impl Output {
    fn create(name: &str) -> Result<Output> {
        let path = Path::new(name);
        if path.is_dir() {
            return Err(format!("{name} is a directory").into());
        }
        if path.file_name().is_none() {
            return Err(format!("{name:?} is no name for a file").into());
        }
        // it would become a file, and a reader of a pipe would get nothing
        if path.exists() && !path.is_file() {
            return Err(format!("{name} is no regular file").into());
        }
        // a file of this name may belong to somebody else
        let mut temporary = format!("{name}.part");
        for k in 2.. {
            match File::create_new(&temporary) {
                Ok(file) => return Ok(Output { file, temporary, name: name.into() }),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => temporary = format!("{name}.part{k}"),
                Err(e) => return Err(format!("{temporary}: {e}").into()),
            }
        }
        unreachable!("there is always a free name")
    }
    fn text(&self) -> Result<Vec<u8>> {
        #[cfg(test)]
        tests::damage(&self.temporary);
        std::fs::read(&self.temporary).map_err(|e| format!("{}: {e}", self.temporary).into())
    }
    fn check_bytes(&self, expected: &[u8]) -> Result<()> {
        if self.text()? != expected {
            return Err("internal error: output differs from the converted bytes; nothing is written".into());
        }
        Ok(())
    }
    /// Runs every inference of the file, as a checker does.
    fn read_back(&self, claims: bool) -> Result<(Proof, Outline)> {
        read_back(&self.text()?, claims).map_err(|e| format!("internal error: the output is no trace ({e}); nothing is written").into())
    }
    /// Fails if the file does not say this.
    fn compare(&self, claims: bool, said: &Theory) -> Result<()> {
        let (p, o) = self.read_back(claims)?;
        same(&theory(&p, &o.named), said)
    }
    /// The same for a file that was written from `p`, on several threads.
    fn compare_with(&self, p: &Proof, map: &Map, threads: usize, said: &Theory) -> Result<()> {
        let x = pieces::check(&self.text()?, p, map, threads)
            .map_err(|e| format!("internal error: the output is not what was written ({e}); nothing is written"))?;
        same(&theory_with(p, &x.definitions, &x.named), said)?;
        match cfg!(feature = "check-copies") {
            true => self.compare(false, said),
            false => Ok(()),
        }
    }
    fn finish(mut self) -> Result<()> {
        std::fs::rename(&self.temporary, &self.name).map_err(|e| format!("{}: {e}", self.name))?;
        // another run may use this name now
        self.temporary.clear();
        Ok(())
    }
}

impl Drop for Output {
    /// Removes what is left of a failed run.
    fn drop(&mut self) {
        if !self.temporary.is_empty() {
            let _ = std::fs::remove_file(&self.temporary);
        }
    }
}

fn show_line(what: &str, before: Size, after: Size, seconds: f64, note: &str) {
    tell!("{what:10} {}", sizes(before, after, seconds, note));
}

fn sizes(before: Size, after: Size, seconds: f64, note: &str) -> String {
    let percent = 100.0 * (after.inferences as f64 / before.inferences.max(1) as f64 - 1.0);
    format!("{:>10} inferences {percent:>+7.2}% {:>11} bytes {seconds:>8.2} s  {note}", after.inferences, after.bytes)
}

/// Shows the name of a pass when it starts, and the rest of its line when it
/// is done. So a log file has one line for each pass, and its last line tells
/// what is running. If passes run at the same time, a line can end early with
/// `..`; the whole line follows later.
#[derive(Default)]
struct Progress {
    /// the thread whose line is not complete
    open: std::sync::Mutex<Option<std::thread::ThreadId>>,
}

impl Progress {
    fn show(&self, e: Event) {
        let _ = write!(std::io::stderr(), "{}", self.text(e));
    }
    fn text(&self, e: Event) -> String {
        let me = Some(std::thread::current().id());
        // nothing can fail while this is locked
        let mut open = self.open.lock().unwrap_or_else(|e| e.into_inner());
        let mine = *open == me;
        let end = if open.is_some() && (!mine || matches!(e, Event::Start(_))) { "..\n" } else { "" };
        match e {
            Event::Start(pass) => {
                *open = me;
                format!("{end}{pass:10} ")
            }
            Event::Done(r) => {
                *open = None;
                let name = if mine { String::new() } else { format!("{:10} ", r.pass) };
                format!("{end}{name}{}\n", report(r))
            }
            Event::Slice(k, n, s) => {
                *open = None;
                format!("{end}{:10} {}\n", format!(" {k}/{n}"), sizes(s.before, s.after, s.time.as_secs_f64(), ""))
            }
        }
    }
}

fn report(r: &Report) -> String {
    let note = match &r.error {
        Some(e) => format!("failed, skipped: {e}"),
        None if !r.used => "not better, dropped".into(),
        None => String::new(),
    };
    let note = match r.counts.0.get(REFUSED) {
        Some(n) => format!("{note} ({n} {REFUSED})"),
        None => note,
    };
    sizes(r.before, r.after, r.time.as_secs_f64(), &note)
}

fn stats(before: Size, after: Size, seconds: f64, limited: bool, reports: &[Report]) -> String {
    let size = |s: Size| {
        let Size { inferences, bytes, walk, compared } = s;
        let replay = Objective::REPLAY.cost(s) * 1e-9;
        format!(
            "{{\"inferences\": {inferences}, \"bytes\": {bytes}, \"walk\": {walk}, \"compared\": {compared}, \"replay_seconds\": {replay:.3}}}"
        )
    };
    let text = |s: &str| {
        format!(
            "\"{}\"",
            s.chars()
                .flat_map(|c| if c == '"' || c == '\\' {
                    vec!['\\', c]
                } else if c < ' ' {
                    vec![' ']
                } else {
                    vec![c]
                })
                .collect::<String>()
        )
    };
    fn steps(reports: &[Report], size: &dyn Fn(Size) -> String, text: &dyn Fn(&str) -> String) -> Vec<String> {
        let step = |r: &Report| {
            let counts: Vec<String> = r.counts.0.iter().map(|(k, n)| format!("{}: {n}", text(k))).collect();
            let error = r.error.as_ref().map_or("null".into(), |e| text(e));
            let slices = r.slices.iter().map(|s| {
                format!(
                    ",\n      {{\"start\": {:.3}, \"seconds\": {:.3}, \"before\": {}, \"after\": {}, \"steps\": [\n{}]}}",
                    s.start.as_secs_f64(),
                    s.time.as_secs_f64(),
                    size(s.before),
                    size(s.after),
                    steps(&s.steps, size, text).join(",\n")
                )
            });
            let slices = match slices.collect::<String>() {
                s if s.is_empty() => s,
                s => format!(", \"slices\": [{}]", &s[1..]),
            };
            format!(
                "    {{\"pass\": {}, \"used\": {}, \"seconds\": {:.3}, \"before\": {}, \"after\": {}, \"counts\": {{{}}}, \"error\": {error}{slices}}}",
                text(r.pass),
                r.used,
                r.time.as_secs_f64(),
                size(r.before),
                size(r.after),
                counts.join(", ")
            )
        };
        reports.iter().map(step).collect()
    }
    let steps = steps(reports, &size, &text);
    format!(
        "{{\n  \"input\": {},\n  \"output\": {},\n  \"seconds\": {seconds:.3},\n  \"limit_reached\": {limited},\n  \"memory_mb\": {},\n  \"steps\": [\n{}\n  ]\n}}\n",
        size(before),
        size(after),
        peak_memory_mb().map_or("null".into(), |m| m.to_string()),
        steps.join(",\n")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// |- t = t as the theorem A, for the variable x or for \x. x
    const VARIABLE: &str = "HOLTrace 1 noclaims\nb0 bool\nd0 x\nR0\n/0 A\n";
    const FUNCTION: &str = "HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\nd0 x\nf1 0 0\nR1\n/0 A\n";

    fn state(trace: &str) -> State {
        let (proof, outline) = read::read(trace.as_bytes()).unwrap();
        State::compact(proof, outline, 1).unwrap()
    }

    /// What `f` writes for the input FUNCTION with these options.
    fn written(name: &str, options: &[&str], f: impl FnOnce(&Args) -> End) -> End<String> {
        written_by(name, options, f)
    }

    /// The same with a command as the first word.
    fn written_by(name: &str, words: &[&str], f: impl FnOnce(&Args) -> End) -> End<String> {
        let dir = std::env::temp_dir().join(format!("holtrace-main-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let [input, output] = ["in", "out"].map(|n| dir.join(n).to_str().unwrap().to_owned());
        std::fs::write(&input, FUNCTION).unwrap();
        let words = [words, &[&input, "-o", &output, "--quiet"]].concat();
        let args = parse(words.into_iter().map(String::from).collect()).unwrap().unwrap();
        let r = f(&args).map(|()| std::fs::read_to_string(&output).unwrap_or_default());
        assert!(r.is_ok() || !Path::new(&output).is_file());
        std::fs::remove_dir_all(&dir).unwrap();
        r
    }

    /// Writes VARIABLE instead of the input, as if a pass were wrong.
    fn wrong(name: &str, options: &[&str]) -> End<String> {
        written(name, options, |args| {
            let claims = args.claims([&args.input].into_iter())?;
            write_better(args, state(VARIABLE), claims, None, &theory_of(FUNCTION), args.verify).map(drop)
        })
    }

    fn theory_of(trace: &str) -> Theory {
        let s = state(trace);
        theory(&s.proof, &s.outline.named)
    }

    #[test]
    fn a_wrong_proof_is_not_written() {
        for form in ["--no-claims", "--claims"] {
            let r = wrong("check", &[form]);
            assert!(matches!(r, Err(Failure::Other(e)) if e.0.contains("the output says something else")));
        }
        // so only the comparison stands in the way
        assert!(wrong("no-check", &["--no-check"]).unwrap().contains("/!A"));
    }

    type Change = fn(&str) -> String;

    thread_local! {
        /// a change of every output before it is read again
        static DAMAGE: std::cell::Cell<Option<Change>> = const { std::cell::Cell::new(None) };
    }

    pub fn damage(file: &str) {
        if let Some(f) = DAMAGE.get() {
            std::fs::write(file, f(&std::fs::read_to_string(file).unwrap())).unwrap();
        }
    }

    /// Every command reads its output again and notices another name for the
    /// theorem, or an axiom that no input has.
    #[test]
    fn every_command_compares_its_output() {
        type Run = fn(&Args) -> End;
        let commands: [(&str, Run, &[&str]); 5] = [
            ("shrink", shrink, &[]),
            ("prune", shrink, &["--claims"]),
            ("merge", merge, &[]),
            ("split", split, &[]),
            ("compact", compact, &[]),
        ];
        let renamed: Change = |t| t.strip_suffix("A\n").map_or(t.into(), |t| format!("{t}B\n"));
        let with_axiom: Change = |t| format!("{t}X0\n");
        for (name, f, options) in commands {
            for change in [renamed, with_axiom] {
                let words = [&[name][usize::from(name == "shrink")..], options].concat();
                let r = written_by(&format!("again-{name}"), &words, |args| {
                    DAMAGE.set(Some(change));
                    let r = f(args);
                    DAMAGE.set(None);
                    r
                });
                assert!(matches!(&r, Err(Failure::Other(e)) if e.0.starts_with("internal error")), "{name}: {r:?}");
            }
        }
        // `expand` needs another input
        written_by("again-expand", &["compact"], |args| {
            compact(args)?;
            let again = |change| {
                let words = ["expand", &args.output, "-o", &args.input, "--quiet", "--no-claims"];
                let args = parse(words.map(String::from).to_vec()).unwrap().unwrap();
                DAMAGE.set(change);
                let r = expand(&args);
                DAMAGE.set(None);
                r
            };
            for change in [renamed, with_axiom] {
                assert!(matches!(again(Some(change)), Err(Failure::Other(e)) if e.0.starts_with("internal error")));
            }
            again(None)
        })
        .unwrap();
    }

    /// A theorem that no inference proves.
    #[test]
    fn no_check_still_runs_all_inferences() {
        let r = written("given", &["--no-check"], |args| {
            let mut s = state(VARIABLE);
            let (b, n) = (s.proof.bool_ty, s.proof.name("x"));
            let x = s.proof.var(n, b);
            s.outline.named[0].0 = s.proof.given_from(0, x, &[]).unwrap();
            write_better(args, s, false, None, &theory_of(FUNCTION), args.verify).map(drop)
        });
        assert!(matches!(&r, Err(Failure::Other(e)) if e.0.starts_with("internal error")), "{r:?}");
    }

    #[test]
    #[cfg(feature = "verify")]
    fn verify_finds_a_wrong_proof_alone() {
        let r = wrong("verify", &["--no-check", "--verify"]);
        assert!(matches!(r, Err(Failure::Differs(e)) if e.contains("the output says something else")));
    }

    #[test]
    fn the_pruned_input_is_written_unless_the_proof_is_better() {
        // every step is the same, so the size that is given decides
        let size = state(FUNCTION).size;
        let write = |name: &str, pruned| {
            written(name, &[], |args| write_better(args, state(FUNCTION), false, Some(pruned), &theory_of(FUNCTION), args.verify).map(drop))
                .unwrap()
        };
        let mut pruned = vec![];
        prune_only(&mut std::io::Cursor::new(FUNCTION), &[], 1, &mut pruned).unwrap();
        let pruned = String::from_utf8(pruned).unwrap();
        assert_eq!(write("smaller", Size { bytes: 1, ..size }), pruned);
        assert_ne!(write("larger", Size { bytes: 1 << 20, ..size }), pruned);
    }

    #[test]
    fn an_output_is_compared_with_what_it_should_say() {
        written("compare", &[], |args| {
            let mut out = Output::create(&args.output)?;
            out.file.write_all(FUNCTION.as_bytes()).unwrap();
            assert!(out.compare(false, &theory_of(FUNCTION)).is_ok());
            for other in [VARIABLE, &FUNCTION.replace("/0 A", "/0 B"), &FUNCTION.replace("/0 A", "/0 A\n/0 B")] {
                assert!(out.compare(false, &theory_of(other)).unwrap_err().to_string().contains("says something else"), "{other}");
            }
            Ok(out.finish()?)
        })
        .unwrap();
    }

    /// The checker finds the names in the inputs, whatever a merge has lost.
    #[cfg(feature = "verify")]
    #[test]
    fn a_merge_has_the_names_of_its_inputs() {
        let dir = std::env::temp_dir().join(format!("holtrace-main-names-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let write = |name: &str, text: &str| {
            let file = dir.join(name).to_str().unwrap().to_owned();
            std::fs::write(&file, text).unwrap();
            file
        };
        let trace = |names: &str| {
            let names: String = names.chars().map(|n| format!("/0 {n}\n")).collect();
            VARIABLE.replace("/0 A\n", &names)
        };
        let (a, b) = (write("a", &trace("AB")), write("b", &trace("C")));
        let merged = |text: &str| match verify_merged(&[&a, &b], &write("merged", text), &a) {
            Ok(()) => "yes".into(),
            Err(Failure::Differs(e)) => e,
            Err(Failure::Other(e)) => panic!("no answer: {}", e.0),
        };
        assert_eq!(merged(&trace("ABC")), "yes");
        assert!(merged(&trace("AC")).contains("no theorem named B"), "{}", merged(&trace("AC")));
        assert!(merged(&trace("ABCD")).contains("no input has a theorem named D"));
        // an axiom of one input, here x, is none of the other
        let c = write("c", &(trace("C") + "X0\n/1 X\n"));
        let text = trace("ABC") + "X0\n/1 X\n";
        let all = write("merged", &text);
        assert!(verify_merged(&[&a, &c], &all, &a).is_ok());
        assert!(matches!(verify_merged(&[&a, &b], &all, &a), Err(Failure::Differs(_))));
        // no theorem needs the axiom z
        let d = write("d", &(trace("D") + "d0 y\nX1\n/1 Y\n"));
        let no_other = |text: &str| match verify_merged(&[&c, &d], &write("merged", text), &a) {
            Err(Failure::Differs(e)) => e.contains("no input has the axiom |- (z:bool)"),
            r => panic!("{r:?}"),
        };
        let both = trace("CD") + "X0\n/1 X\nd0 y\nX1\n/2 Y\n";
        assert!(verify_merged(&[&c, &d], &write("merged", &both), &a).is_ok());
        assert!(no_other(&(both + "d0 z\nX2\n")));
        // c is \v. v or \w. w, and no theorem needs the axiom c z
        let with = |v: &str| {
            format!("HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\nb2 1 0 fun\nb2 1 2 fun\nd0 {v}\nf1 0 0\nc3 =\ne2 2 1\n")
                + "d1 c\ne2 2 4\ne0 5 1\nC6 c\nc1 c\nd0 z\ne0 7 8\nX9\nR8\n/2 A\n"
        };
        let (v, w) = (write("v", &with("v")), write("w", &with("w")));
        assert!(verify_merged(&[&v], &v, &a).is_ok());
        assert!(matches!(verify_merged(&[&v], &w, &a), Err(Failure::Differs(e)) if e.contains("no input has the axiom |- c (z:bool)")));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn progress_names_a_pass_when_it_starts() {
        let r = Report {
            pass: "share",
            before: Size::default(),
            after: Size::default(),
            time: Default::default(),
            used: true,
            counts: Default::default(),
            error: None,
            slices: vec![],
        };
        let p = Progress::default();
        let rest = format!("{}\n", report(&r));
        assert_eq!(p.text(Event::Start("share")), "share      ");
        assert_eq!(p.text(Event::Done(&r)), rest);
        // another thread in between
        assert_eq!(p.text(Event::Start("share")), "share      ");
        std::thread::scope(|s| {
            s.spawn(|| {
                assert_eq!(p.text(Event::Start("cut")), "..\ncut        ");
            });
        });
        assert_eq!(p.text(Event::Done(&r)), format!("..\nshare      {rest}"));
    }
}
