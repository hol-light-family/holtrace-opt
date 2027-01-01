//! The command line from outside: options, exit status and messages.

mod common;

use common::{run, start, stops, text, Dir};

/// v = v, as the theorem `name`
fn small(name: &str) -> String {
    start("v") + &format!("R0\n/0 {name}\n")
}

#[test]
fn an_option_of_another_command_is_an_error() {
    let dir = Dir::new("other-option");
    let (a, out) = (dir.write("a.50", &small("A")), dir.path("out"));
    let from = ["compact", &a, "-o", &out];
    for (args, reason) in [
        (&["merge", &a, "-o", &out, "--preset", "joint"][..], "--preset is no option of merge\nusage: holtrace-opt merge INPUT.50.."),
        (&["merge", &a, "-o", &out, "--stats", "s"], "--stats is no option of merge"),
        (&["split", &a, "-o", &out, "--stats", "s"], "--stats is no option of split"),
        (&["prune", &a, "-o", &out, "--preset", "max"], "--preset is no option of prune"),
        (&["compare", &a, &a, "--seconds", "1"], "--seconds is no option of compare"),
        (&[&a, "-o", &out, "--no-families"], "--no-families is no option of a run without a command"),
        (&[&from[..], &["--threads", "2"]].concat(), "--threads is no option of compact"),
        (&[&from[..], &["--claims"]].concat(), "--claims is no option of compact"),
        (&["compare", &a, &a, "--no-claims"], "--no-claims is no option of compare"),
        (&["validate", &a, "--alpha"], "--alpha is no option of validate"),
        (&["split", &a, "-o", &out, "--disable", "cut"], "--disable needs passes"),
        (&["split", &a, "-o", &out, "--seconds=5"], "--seconds needs passes"),
        (&["split", &a, "-o", &out, "--base", &a, "--passes", "cut"], "no passes and no limits with --base"),
        (&["split", &a, "-o", &out, "--base", &a, "--seconds", "5"], "no passes and no limits with --base"),
        (&["split", &a, "-o", &out, "--base", &a, "--no-families"], "are for new common files"),
        (&["split", &a, "-o", &out, "--base", &a, "--read-weight", "1"], "are for new common files"),
    ] {
        stops(&run(args), 2, reason);
        assert!(!std::path::Path::new(&out).exists(), "{args:?}");
    }
}

#[test]
fn mistakes_in_the_arguments_are_named() {
    let dir = Dir::new("mistakes");
    let (a, out) = (dir.write("a.50", &small("A")), dir.path("out"));
    for (args, reason) in [
        (&[&a, "-o", &out, "-q"][..], "unknown option -q"),
        (&[&a, "-o", &out, "--foo=1"], "unknown option --foo=1"),
        (&[&a, "-o", &out, "--quiet=1"], "--quiet takes no value"),
        (&[&a, "-o"], "--output needs a value"),
        (&[&a, "-o", &out, "--preset", "foo"], "there are fast, default, max"),
        (&[&a], "no output: use -o\nusage: holtrace-opt INPUT.50 -o"),
        (&["prune"], "no input\nusage: holtrace-opt prune"),
        (&["compare", &a], "compare needs two traces\nusage: holtrace-opt compare"),
        (&["prune", &a, "-o", &out, "B"], "a.50: the input has no theorem named B"),
        (&["expand", &a, "-o", &out], "a.50: not a HOLTrace-c file"),
    ] {
        stops(&run(args), 2, reason);
    }
}

#[test]
fn a_value_can_follow_an_equals_sign() {
    let dir = Dir::new("equals");
    let (a, b, c) = (dir.write("a.50", &small("--A")), dir.path("b=1.50"), dir.path("c.50"));
    // after --, a name can start with -
    for args in [&[&a, "-o", &b, "--preset", "fast", "--", "--A"][..], &[&format!("--output={c}"), "--preset=fast", &a]] {
        let o = run(args);
        assert!(o.status.success(), "{}", text(&o));
    }
    assert_eq!(std::fs::read(&b).unwrap(), std::fs::read(&c).unwrap());
}

#[test]
#[cfg(feature = "verify")]
fn validate_tells_a_difference_from_a_question_without_answer() {
    let dir = Dir::new("status");
    let (a, b) = (dir.write("a.50", &small("A")), dir.write("b.50", &small("B")));
    let both = dir.write("both.50", &(small("A") + "/0 B\n"));
    // x |- x = x is another theorem
    let other = dir.write("other.50", &(start("v") + "e0 3 1\nU4\n/0 A\n"));
    let wrong = dir.write("wrong.50", &(start("v") + "R0\nP0 0\n/1 A\n"));
    assert_eq!(run(&["compare", &a, &a]).status.code(), Some(0));
    assert_eq!(run(&["compare", &both, &a, "A"]).status.code(), Some(0));
    stops(&run(&["compare", &a, &other]), 1, "the output says something else");
    stops(&run(&["compare", &both, &a]), 1, "the output has no theorem named B");
    stops(&run(&["compare", &a, &both]), 1, "the input has no theorem named B");
    stops(&run(&["compare", &both, &a, "B"]), 1, "the output has no theorem named B");
    stops(&run(&["compare", &a, &wrong]), 1, "output: line");
    stops(&run(&["compare", &wrong, &a]), 2, "input: line");
    stops(&run(&["compare", &a, &b, "C"]), 2, "the input has no theorem named C");
    stops(&run(&["compare", &a, &dir.path("none")]), 2, "none: ");
    stops(&run(&["compare", &a, &dir.write("text", "hello\n")]), 2, "not a HOLTrace 1 file");
}

/// Different theorems must not look the same.
#[test]
#[cfg(feature = "verify")]
fn validate_prints_statements_without_ambiguity() {
    let dir = Dir::new("statements");
    let shows = |trace: &str| {
        let o = run(&["validate", &dir.write("a.50", trace)]);
        assert!(o.status.success(), "{}", text(&o));
        String::from_utf8(o.stdout).unwrap()
    };
    // the inner x hides the outer one, which has another type
    let types = "HOLTrace 1 noclaims\nb0 bool\nb0 ind\nb2 0 0 fun\nb2 0 1 fun\nb2 1 2 fun\nb2 1 3 fun\n";
    let s = shows(&format!("{types}d0 x\nd1 x\nf2 0 0\nf3 0 1\nf4 1 2\nf5 1 3\nR4\nR5\n/0 INNER\n/1 OUTER\n"));
    let same = |t: &str| format!(r"|- (\x:ind. \x:bool. {t}) = (\x:ind. \x:bool. {t})");
    assert!(s.contains(&format!("INNER: {}\n", same("x"))) && s.contains(&format!("OUTER: {}\n", same("(x:ind)"))), "{s}");

    // a comma binds more tightly than an equation; `,` is \x y. x here
    let types = "HOLTrace 1 noclaims\nb0bool\nb2 0 0 fun\nb2 0 1 fun\nb2 2 0 fun\nb2 2 3 fun\n";
    let terms = "d0 x\nd0 y\nf1 1 0\nf2 0 2\nd2 ,\nc4 =\ne3 5 4\ne0 6 3\nC7 ,\nc2 ,\nc2 =\n";
    let pairs = "e1 9 0\ne0 A 1\ne1 8 B\ne0 C 0\ne1 8 1\ne0 E 0\ne0 A F\ne1 8 F\nRD\nR@\n/1 LEFT\n/2 RIGHT\n";
    let s = shows(&format!("{types}{terms}{pairs}"));
    let [x, y] = ["(x:bool)", "(y:bool)"];
    assert!(s.contains(&format!("LEFT: |- ({x} = {y}) , {x} = ({x} = {y}) , {x}\n")), "{s}");
    assert!(s.contains(&format!("RIGHT: |- ({x} = {y} , {x}) = ({x} = {y} , {x})\n")), "{s}");

    // nothing but the type of @ tells these apart
    let s = shows(
        &(String::from("HOLTrace 1 noclaims\nb0 bool\nb0 ind\nb2 0 0 fun\nb2 1 0 fun\nb2 2 0 fun\nb2 3 1 fun\n")
            + "c4 @\nc5 @\nR0\nR1\n/0 BOOL\n/1 IND\n"),
    );
    assert!(s.contains("BOOL: |- (const (@):(bool->bool)->bool) = ") && s.contains("IND: |- (const (@):(ind->bool)->ind) = "), "{s}");

    // a type variable can have the name of a type, or a name that looks like a type
    let shown = |ty: &str| shows(&format!("HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\n{ty}\nd!x\nR0\n/0 A\n"));
    for (ty, text) in
        [("b0 bool", "bool"), ("abool", "'bool"), ("b2 0 0 fun", "bool->bool"), ("abool->bool", "\"bool->bool\""), ("aB", "B")]
    {
        let s = shown(ty);
        assert!(s.contains(&format!("A: |- (x:{text}) = (x:{text})\n")), "{s}");
    }

    // each type contains the one before it twice
    let s = shows(&format!("HOLTrace 1 noclaims\nb0bool\n{}d!x\nR!\n/!A\n", "b2!!fun\n".repeat(40)));
    assert!(s.contains("... (too long)") && s.len() < 2_000_000, "{} bytes", s.len());
}

/// A line for a term or a type definition states types, and they must be right.
#[test]
#[cfg(feature = "verify")]
fn validate_checks_the_types_that_lines_state() {
    let dir = Dir::new("stated-types");
    let status = |trace: &str| run(&["validate", "--quiet", &dir.write("a.50", trace)]).status.code();
    // \x. x, applied to x
    let terms = |abs: &str, app: &str| format!("HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\nd0 x\nf{abs} 0 0\ne{app} 1 0\nR2\n/0 A\n");
    assert_eq!(status(&terms("1", "0")), Some(0));
    assert_eq!(status(&terms("0", "0")), Some(1));
    assert_eq!(status(&terms("1", "1")), Some(1));

    let missing = dir.write("missing.50", "HOLTrace 1 noclaims\nb0 bool\nd0 x\nR\n/0 A\n");
    stops(&run(&["validate", &missing]), 2, "line 4: syntax error");

    // an inference can have several claims, and all must be right
    let claims =
        |second: &str| format!("HOLTrace 1\nb0 bool\nb2 0 0 fun\nb2 0 1 fun\nd0 x\nc2 =\ne1 1 0\ne0 2 0\nR0\nt3\n{second}\n/1 A\n");
    assert_eq!(status(&claims("t3")), Some(0));
    assert_eq!(status(&claims("t0")), Some(1));
    assert_eq!(status(&claims("t0 3")), Some(1));
    assert_eq!(status(&claims("t")), Some(2));

    let good = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/rewrite-passes/reprove/original.50");
    let good = std::fs::read_to_string(good).unwrap();
    let line = good.lines().find(|l| l.starts_with('A') && l.ends_with("]A]B]")).unwrap();
    let with = |new: &str| status(&good.replace(&format!("\n{line}\n"), &format!("\n{new}\n")));
    assert_eq!(with(line), Some(0));
    for vars in ["]B]A]", "]A]", "]A]B]C]", "]A]C]"] {
        assert_eq!(with(&line.replace("]A]B]", vars)), Some(1), "{vars}");
    }
    let (_, rest) = line.split_once(' ').unwrap();
    assert_eq!(with(&format!("A0 {rest}")), Some(1));
}

#[test]
#[cfg(unix)]
fn an_argument_that_is_no_text_is_an_error() {
    use std::os::unix::ffi::OsStrExt;
    let name = std::ffi::OsStr::from_bytes(b"\xff.50");
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_holtrace-opt")).arg(name).output().unwrap();
    stops(&o, 2, "is not in UTF-8");
}

/// `validate` replays one trace and prints what it proves.
#[test]
#[cfg(feature = "verify")]
fn validate_checks_one_trace() {
    let dir = Dir::new("one-trace");
    let a = dir.write("a.50", &(small("A") + "e0 3 1\nU4\n/1 B\nX4\n"));
    let shows = |args: &[&str]| {
        let o = run(&[&["validate"], args].concat());
        assert!(o.status.success(), "{}", text(&o));
        String::from_utf8(o.stdout).unwrap()
    };
    let all = shows(&[&a]);
    assert!(all.contains("\n  A: |- ") && all.contains("\n  B: ") && all.contains("Axioms:\n  |- "), "{all}");
    assert!(all.ends_with("\nvalid: 2 theorems, 3 inferences, 1 axiom, 0 definitions, 0 types\n"), "{all}");
    let one = shows(&[&a, "B"]);
    assert!(!one.contains("  A: ") && one.contains("\n  B: ") && one.contains("valid: 1 theorem,"), "{one}");
    assert_eq!(shows(&[&a, "--quiet"]), "");

    let compact = dir.path("a.5c");
    let o = run(&["compact", &dir.write("one.50", &small("A")), "-o", &compact]);
    assert!(o.status.success(), "{}", text(&o));
    assert!(shows(&[&compact]).contains("\n  A: |- "));
    assert_eq!(run(&["compare", &compact, &compact]).status.code(), Some(0));

    let wrong = dir.write("wrong.50", &(start("v") + "R0\nP0 0\n/1 A\n"));
    stops(&run(&["validate", &wrong]), 1, "wrong.50: not valid: line ");
    stops(&run(&["validate", &a, "C"]), 2, "the trace has no theorem named C");
    stops(&run(&["validate", &a, &wrong]), 2, "use `compare`");
    stops(&run(&["validate", &dir.path("none")]), 2, "none: ");
    stops(&run(&["validate", &dir.write("text", "hello\n")]), 2, "not a HOLTrace 1 file");
    stops(&run(&["validate", &dir.write("no-names", &(start("v") + "R0\n"))]), 2, "no theorem has a name");
    stops(&run(&["validate", &dir.write("no-names.5c", "HOLTrace-c 10000\nb0 bool\nd0 p\n=r%0\n")]), 2, "no theorem has a name");
}

/// The report distinguishes a constant from a variable with the same name, and
/// a strange name from the text around it.
#[test]
#[cfg(feature = "verify")]
fn the_report_is_not_ambiguous() {
    let dir = Dir::new("ambiguous");
    // defines the constant p by (\p. p) = (\p. p), and proves (\p. p) = (\p. p)
    // where p in the body is the constant
    let trace = "HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\nb2 0 1 fun\nc2 =\nd0 p\ne1 0 1\nb2 1 0 fun\nb2 1 3 fun\nc4 =\n\
        f1 1 1\ne3 3 4\ne0 5 4\ne0 2 6\nC7 p\nc0 p\nf1 1 8\nR9\n/1 a: |- b\n";
    let o = run(&["validate", &dir.write("p.50", trace)]);
    let shown = String::from_utf8(o.stdout).unwrap();
    assert!(shown.contains("\n  p = ((\\p:bool. p) = (\\p:bool. p))\n"), "{shown}");
    assert!(shown.contains("\n  \"a: |- b\": |- (\\p:bool. (const p)) = (\\p:bool. (const p))\n"), "{shown}");
}

/// `compact` says so when it cannot use its shorter form.
#[test]
#[cfg(feature = "verify")]
fn compact_reports_a_fallback() {
    let dir = Dir::new("fallback");
    // u: a hypothesis with a bound variable, (\p. p) = (\p. p)
    let trace = "HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\nd0 p\nf1 0 0\nb2 1 0 fun\nb2 1 2 fun\nc3 =\ne2 2 1\ne0 3 1\nU4\n/0 A\n";
    let out = dir.path("a.5c");
    let o = run(&["compact", &dir.write("a.50", trace), "-o", &out]);
    let said = text(&o);
    assert!(o.status.success() && said.contains("hypothesis with bound variables"), "{said}");
    assert!(said.contains("warning: ") && said.contains("has every step written out"), "{said}");
    let o = run(&["compact", &dir.write("b.50", &small("A")), "-o", &out]);
    assert!(o.status.success() && !text(&o).contains("warning"), "{}", text(&o));
}

#[test]
fn every_command_has_its_help() {
    let help = |args: &[&str]| {
        let o = run(args);
        assert!(o.status.success(), "{}", text(&o));
        String::from_utf8(o.stdout).unwrap()
    };
    for c in ["prune", "validate", "compare", "merge", "split", "compact", "expand"] {
        let own = help(&[c, "--help"]);
        assert!(own.starts_with(&format!("holtrace-opt {c} ")), "{own}");
        assert_eq!(own.contains("--read-weight"), c == "split");
        assert_eq!(own.contains("--preset NAME"), c == "split");
        assert!(help(&["--help"]).contains(own.lines().next().unwrap()));
    }
    assert!(help(&["-h"]).contains("--stats FILE"));
}

#[test]
fn a_log_has_one_line_for_each_pass() {
    let dir = Dir::new("log");
    let a = dir.write("a.50", &small("A"));
    let o = run(&[&a, "-o", &dir.path("b.50"), "--passes", "share,tidy"]);
    let log = text(&o);
    let first: Vec<_> = log.lines().map(|l| l.split(' ').next().unwrap()).collect();
    assert_eq!(first, ["read", "share", "tidy", "written"], "{log}");
    assert!(log.lines().all(|l| l.contains(" inferences ")), "{log}");
}

#[test]
fn stats_writes_a_report() {
    let dir = Dir::new("stats");
    // v = v from two equations
    let a = dir.write("a.50", &(start("v") + "R0\nV0 0\n/1 A\n"));
    let (b, report) = (dir.path("b.50"), dir.path("report.json"));
    let o = run(&[&a, "-o", &b, "--passes", "tidy", "--stats", &report]);
    assert!(o.status.success(), "{}", text(&o));
    let report = std::fs::read_to_string(&report).unwrap();
    let sizes = "\"walk\": 0, \"compared\": 0, \"replay_seconds\": 0.000}";
    for part in ["\"input\": {\"inferences\": 2,", "\"output\": {\"inferences\": 1,", sizes, "\"pass\": \"tidy\"", "\"memory_mb\": "] {
        assert!(report.contains(part), "{part}: {report}");
    }
}

#[test]
#[cfg(feature = "verify")]
fn verify_runs_the_second_kernel() {
    let dir = Dir::new("verify");
    // The last line applies v to v. Nothing needs it, so only `compare`
    // looks at it.
    let (a, b) = (dir.write("a.50", &(small("A") + "E0 0\n")), dir.path("b.50"));
    stops(&run(&[&a, "-o", &b, "--verify"]), 2, "input: line 12 is refused");
    assert!(!std::path::Path::new(&b).exists());
    assert!(run(&[&a, "-o", &b]).status.success());
    let good = dir.write("good.50", &small("A"));
    let o = run(&[&good, "-o", &b, "--verify"]);
    assert!(o.status.success() && text(&o).contains("verified"), "{}", text(&o));
}

#[test]
fn a_reader_of_a_list_can_stop_early() {
    let mut p = std::process::Command::new(env!("CARGO_BIN_EXE_holtrace-opt"));
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let o = p.arg("--list-passes").stdout(writer).stderr(std::process::Stdio::piped()).spawn().unwrap().wait_with_output().unwrap();
    assert!(o.status.success() && o.stderr.is_empty(), "{:?} {}", o.status, text(&o));
}
