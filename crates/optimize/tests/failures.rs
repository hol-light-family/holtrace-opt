//! What the program does when something is wrong with its input, its options
//! or the machine: it says so, and writes nothing.

mod common;

use common::{run, start, stops, text, Dir};
use std::process::Output;

/// Does it say why it fails, and leave no file `output` or part of one?
fn refused(dir: &Dir, o: &Output, reason: &str, output: &str) {
    assert!(o.status.code() == Some(2) && text(o).contains(reason), "{:?} {}", o.status, text(o));
    let files = std::fs::read_dir(&dir.0).unwrap().map(|f| f.unwrap().file_name().into_string().unwrap());
    assert_eq!(files.filter(|f| f.starts_with(output)).collect::<Vec<_>>(), [""; 0]);
}

/// v = v, as the theorem A
fn small() -> String {
    start("v") + "R0\n/0 A\n"
}

/// Linux gives no thread a stack that is larger than memory and swap.
#[test]
#[cfg(target_os = "linux")]
fn little_memory_is_enough_to_start() {
    let dir = Dir::new("stack");
    let (a, b) = (dir.write("a.50", &small()), dir.path("b.50"));
    let limited = |kb: u32| {
        let command = format!("ulimit -v {kb}; exec \"$0\" \"$@\"");
        let tool = env!("CARGO_BIN_EXE_holtrace-opt");
        std::process::Command::new("sh").args(["-c", &command, tool, "prune", &a, "-o", &b]).output().unwrap()
    };
    let o = limited(6 << 20);
    assert!(o.status.success(), "{}", text(&o));
    let o = limited(200 << 10);
    assert!(o.status.code() == Some(2) && text(&o).contains("cannot start a thread"), "{}", text(&o));
}

/// Theorem selection needs a name. Lossless conversion can preserve
/// a proof with no named theorem.
#[test]
fn commands_distinguish_unnamed_traces() {
    let dir = Dir::new("no-names");
    let (a, b) = (dir.write("a.50", &(start("v") + "R0\n")), dir.write("b.50", &small()));
    let out = dir.path("out");
    for args in [&["prune", &a][..], &["prune", &a, "--no-check"], &["prune", &a, "A"], &[&a], &["merge", &b, &a]] {
        refused(&dir, &run(&[args, &["-o", &out]].concat()), "no theorem has a name", "out");
    }
    let o = run(&["split", &b, &a, "-o", &dir.path("parts")]);
    assert!(!o.status.success() && text(&o).contains("no theorem has a name"), "{}", text(&o));
    let short = dir.path("a.5c");
    let converted = run(&["compact", &a, "-o", &short]);
    if cfg!(feature = "verify") {
        assert!(converted.status.success(), "{}", text(&converted));
        assert!(run(&["expand", &short, "-o", &out]).status.success());
        stops(&run(&["validate", &short]), 2, "no theorem has a name");
    } else {
        assert!(!converted.status.success() && text(&converted).contains("no theorem has a name"));
    }
}

/// Mistakes that would otherwise cost a run of hours, or have a message that
/// does not help.
#[test]
fn mistakes_in_a_command_are_noticed_at_once() {
    let dir = Dir::new("mistakes");
    let (a, out) = (dir.write("a.50", &small()), dir.path("out"));
    let zip = dir.path("a.gz");
    std::fs::write(&zip, b"\x1f\x8b\x08\0\n").unwrap();
    let no_dir = dir.path("missing/stats.json");
    for (args, reason) in [
        (&["prnue", "-o", &out][..], "no command or file prnue"),
        (&[&zip, "-o", &out], "compressed; unpack it first"),
        (&["prune", &zip, "-o", &out], "compressed; unpack it first"),
        (&["prune", &a, &zip, "-o", &out], "theorems, not files"),
        (&[&a, "-o", &out, "--stats", &no_dir], "missing"),
        (&[&a, "-o", &out, "--stats", &dir.path("s"), "--passes", "prune"], "only prunes"),
        (&[&a, "-o", ""], "no name for a file"),
        (&["prune", &a, "-o", "/dev/null"], "no regular file"),
        (&[&a, "-o", &out, "--threads", "1000000"], "--threads"),
    ] {
        refused(&dir, &run(args), reason, "out");
    }
    let blank = dir.write("a b.50", &small());
    let o = run(&["split", &a, &blank, "-o", &dir.path("parts")]);
    assert!(!o.status.success() && text(&o).contains("a blank or a colon"), "{}", text(&o));
}

/// If no pass finds anything better, the output is the pruned input. It must
/// not name a lemma that was not asked for.
#[test]
fn an_output_without_gain_has_only_the_names_asked_for() {
    let dir = Dir::new("no-gain");
    // |- v = v for 50 variables and then 40 times for a new copy of an
    // earlier one: such a line makes the file shorter than what `write` writes
    let mut t = String::from("HOLTrace 1 noclaims\nb0 bool\nd! x\nR!\n/!LEMMA\n");
    (0..50).for_each(|i| t += &format!("d! x{i}\nR!\nZ!@\n"));
    t += "d! x35\n";
    (0..40).for_each(|_| t += "R!\nZ!@\n");
    t += "/!B\n";
    let (a, b) = (dir.write("a.50", &t), dir.path("b.50"));
    let config = dir.write("none.toml", "relay = false\nsteps = [\"tidy\"]\ndisable = [\"tidy\"]\n");
    let o = run(&[&a, "-o", &b, "B", "--config", &config]);
    assert!(o.status.success(), "{}", text(&o));
    let pruned = dir.path("pruned");
    assert!(run(&["prune", &a, "-o", &pruned, "B"]).status.success());
    let [written, pruned] = [b, pruned].map(|f| std::fs::read_to_string(f).unwrap());
    assert!(pruned.contains("/!LEMMA\n"));
    assert_eq!(written, pruned.replace("/!LEMMA\n", ""));
}

/// A claim can list the hypotheses in any order. The output has the order of
/// HOL Light, also if no pass finds a shorter proof.
#[test]
fn claims_get_the_order_of_hol_light() {
    let dir = Dir::new("order");
    // v |- v and w |- w give v, w |- v = w
    let t = "HOLTrace 1 noclaims\nb0bool\nd0 v\nd0 w\nU0\nU1\nZ0 1\n/2 A\n";
    let (a, right, out) = (dir.write("a.50", t), dir.path("right"), dir.path("out"));
    assert!(run(&["prune", &a, "-o", &right, "--claims"]).status.success());
    let right = std::fs::read_to_string(&right).unwrap();
    assert!(right.contains("\nt%$!\n"));
    let other = dir.write("b.50", &right.replace("\nt%$!\n", "\nt$%!\n"));
    for options in [&[][..], &["--no-check"], &["--passes", "share"]] {
        let o = run(&[&[&other, "-o", &out], options].concat());
        assert!(o.status.success(), "{}", text(&o));
        assert_eq!(std::fs::read_to_string(&out).unwrap(), right);
    }
}

/// |- v = v, as the theorem `name`, with the help of the axiom
/// (\v. v) = (\v. v).
fn with_axiom(name: &str) -> String {
    start("v") + &format!("e0 3 1\nX4\nR0\nZ0 1\nP2 0\n/3 {name}\n")
}

/// Two inputs prove the same, and only one of them needs an axiom for it.
#[test]
fn a_merge_can_do_without_an_axiom() {
    let dir = Dir::new("fewer-axioms");
    let (a, b, c) = (dir.write("a.50", &with_axiom("A")), dir.write("b.50", &small().replace("/0 A", "/0 B")), dir.path("c.50"));
    for inputs in [[&a, &b], [&b, &a]] {
        let o = run(&["merge", inputs[0], inputs[1], "-o", &c]);
        assert!(o.status.success(), "{}", text(&o));
        let o = run(&["compare", &a, &c, "A"]);
        assert!(o.status.success(), "{}", text(&o));
    }
}

/// `compare` compares all axioms, but an input does not have those of the
/// others.
#[test]
fn a_merge_of_inputs_with_different_axioms_can_be_verified() {
    let dir = Dir::new("other-axioms");
    let (a, b, c) = (dir.write("a.50", &with_axiom("A")), dir.write("b.50", &(start("v") + "R1\n/0 B\n")), dir.path("c.50"));
    let o = run(&["merge", &a, &b, "-o", &c, "--verify"]);
    assert!(o.status.success(), "{}", text(&o));
    let mut files: Vec<_> = std::fs::read_dir(&dir.0).unwrap().map(|f| f.unwrap().file_name()).collect();
    files.sort();
    assert_eq!(files, ["a.50", "b.50", "c.50"]);
}

#[test]
#[cfg(feature = "verify")]
fn compact_and_expand_do_not_ignore_what_they_are_told() {
    let dir = Dir::new("options");
    let (a, short, out) = (dir.write("a.50", &with_axiom("A")), dir.path("a.5c"), dir.path("out"));
    let o = run(&["compact", &a, "-o", &short, "--verify"]);
    assert!(o.status.success(), "{}", text(&o));
    // The last line applies v to v. Selecting A drops it before replay.
    let wrong = dir.write("wrong.50", &(small() + "E0 0\n"));
    assert!(!run(&["compact", &wrong, "-o", &out]).status.success());
    assert!(run(&["compact", &wrong, "A", "-o", &short]).status.success());
    refused(&dir, &run(&["compact", &wrong, "A", "-o", &out, "--verify"]), "is refused", "out");
    refused(&dir, &run(&["expand", &short, "-o", &out, "--verify"]), "--verify is no option of expand", "out");
    refused(&dir, &run(&["expand", &short, "-o", &out, "NO_SUCH_THEOREM"]), "NO_SUCH_THEOREM", "out");
}

/// The last line of a HOLTrace-c file is a name. A part of it is a name, too.
#[test]
fn a_file_without_its_last_bytes_is_refused() {
    let dir = Dir::new("cut-off");
    let (a, short, out) = (dir.write("a.50", &small().replace("/0 A", "/0 THEOREM")), dir.path("a.5c"), dir.path("out"));
    assert!(run(&["compact", &a, "-o", &short]).status.success());
    let file = std::fs::read(&short).unwrap();
    assert!(file.ends_with(b"THEOREM\n"));
    for n in 1..5 {
        std::fs::write(&short, &file[..file.len() - n]).unwrap();
        refused(&dir, &run(&["expand", &short, "-o", &out]), "does not end with a newline", "out");
    }
}

/// A name stands for one theorem, as for other checkers.
#[test]
fn two_theorems_with_one_name_are_refused() {
    let dir = Dir::new("same-name");
    let t = start("v") + "R0\nR1\n/0 A\n/1 A\n/1 B\n";
    let (a, out) = (dir.write("a.50", &t), dir.path("out"));
    for args in [&["prune", &a][..], &["prune", &a, "--no-check"], &[&a], &[&a, "A"], &["compact", &a], &["merge", &a]] {
        refused(&dir, &run(&[args, &["-o", &out]].concat()), "two theorems A", "out");
    }
    // B is the second theorem A, and does not need the first
    for args in [&["prune", &a][..], &[&a]] {
        let o = run(&[args, &["-o", &out, "B"]].concat());
        assert!(o.status.success(), "{}", text(&o));
    }
}

#[test]
fn an_output_that_cannot_be_written_is_noticed_before_the_work() {
    let dir = Dir::new("bad-output");
    let (a, file) = (dir.write("a.50", &small()), dir.write("file", ""));
    for command in [&[&a[..]][..], &["prune", &a], &["merge", &a], &["compact", &a], &["split", &a]] {
        for (output, reason) in [(dir.path("none/out"), "none/out"), (dir.path(""), "is a directory"), (format!("{file}/out"), "file/out")]
        {
            if command[0] == "split" && !output.starts_with(&file) {
                continue; // it makes the directory
            }
            let o = run(&[command, &["-o", &output]].concat());
            let text = text(&o);
            assert!(o.status.code() == Some(2) && text.contains(reason), "{command:?} {output}: {text}");
            // a line for each input and pass comes before
            assert!(!text.contains("inferences"), "{command:?} {output}: {text}");
        }
    }
    assert_eq!(std::fs::read_dir(&dir.0).unwrap().count(), 2);
}

#[test]
fn limits_that_are_no_time_are_refused() {
    let dir = Dir::new("seconds");
    let (a, out) = (dir.write("a.50", &small()), dir.path("out"));
    for v in ["1e300", "nan", "inf", "-1", "x"] {
        refused(&dir, &run(&[&a, "-o", &out, "--seconds", v]), "bad value for --seconds", "out");
    }
    for v in ["1e300", "nan", "-1"] {
        let config = dir.write("config.toml", &format!("seconds = {v}\nsteps = []\n"));
        refused(&dir, &run(&[&a, "-o", &out, "--config", &config]), "bad value for \"seconds\"", "out");
    }
    for v in ["0", "1e9"] {
        let o = run(&[&a, "-o", &out, "--seconds", v]);
        assert!(o.status.success(), "{}", text(&o));
    }
}

/// Otherwise the report would replace the finished trace.
#[test]
fn a_report_does_not_replace_the_trace() {
    let dir = Dir::new("stats");
    let (a, out) = (dir.write("a.50", &small()), dir.path("out"));
    for file in [&a, &out, &dir.path("./out")] {
        refused(&dir, &run(&[&a, "-o", &out, "--stats", file]), "would replace the input or the output", "out");
    }
    assert_eq!(std::fs::read_to_string(&a).unwrap(), small());
    let o = run(&[&a, "-o", &out, "--stats", &dir.path("stats")]);
    assert!(o.status.success(), "{}", text(&o));
}

/// No file could ask for this theorem, and a cut-off HOLTrace-c file looks the
/// same.
#[test]
fn an_empty_name_is_refused() {
    let dir = Dir::new("empty-name");
    let (a, out) = (dir.write("a.50", &(start("v") + "R0\n/0\n")), dir.path("out"));
    for args in [&["prune", &a][..], &["prune", &a, "--no-check"], &[&a], &["compact", &a], &["merge", &a]] {
        refused(&dir, &run(&[args, &["-o", &out]].concat()), "the name of a theorem is empty", "out");
    }
}

/// The checks of the input do not depend on the form of the trace.
#[test]
fn traces_with_claims_are_checked_as_well() {
    let dir = Dir::new("with-claims");
    let (a, claims, out) = (dir.write("a.50", &small()), dir.path("claims"), dir.path("out"));
    assert!(run(&["prune", &a, "-o", &claims, "--claims"]).status.success());
    let good = std::fs::read_to_string(&claims).unwrap();
    assert!(good.starts_with("HOLTrace 1\n") && good.ends_with("/!A\n"));
    for (bad, reason) in [
        (good[..good.len() - 1].to_owned(), "does not end with a newline"),
        (good.replace("/!A\n", ""), "no theorem has a name"),
        (good.clone() + "/!A\n", "two theorems A"),
        (good.clone() + "/!\n", "the name of a theorem is empty"),
    ] {
        let bad = dir.write("bad.50", &bad);
        for args in [&["prune", &bad][..], &["prune", &bad, "--no-check"], &[&bad], &["compact", &bad], &["merge", &bad]] {
            for form in [&[][..], &["--claims"], &["--no-claims"]] {
                if cfg!(feature = "verify") && args[0] == "compact" && reason == "no theorem has a name" {
                    continue; // A lossless compact file may also have no named theorem.
                }
                if args[0] != "compact" || form.is_empty() {
                    refused(&dir, &run(&[args, form, &["-o", &out]].concat()), reason, "out");
                }
            }
        }
    }
}
