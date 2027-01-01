//! What `merge`, `split` and `prune` promise, tested from outside: each input
//! of a merge is proved by the output, and nothing is dropped silently.

mod common;

use common::{run, start, stops, text, Dir};
use std::process::Output;

/// (\v. v) = (\v. v) |- (\v. v) = (\v. v), as the theorem `name`
fn assumed(v: &str, name: &str) -> String {
    start(v) + &format!("e0 3 1\nU4\n/0 {name}\n")
}

/// c = (\x. x) for each c, in this order
fn defined(names: [&str; 2]) -> String {
    let mut s = start("x");
    for (i, c) in names.iter().enumerate() {
        let v = 4 + 3 * i;
        s += &format!("d1 {c}\ne2 2 {v}\ne0 {} 1\nC{} {c}\n/{i} {}\n", v + 1, v + 2, c.to_uppercase());
    }
    s
}

/// Merges two traces that are right by themselves.
fn merge(dir: &Dir, a: &str, b: &str) -> ([String; 3], Output) {
    let [a, b, c] = [dir.write("a.50", a), dir.write("b.50", b), dir.path("c.50")];
    for f in [&a, &b] {
        let o = run(&["compare", f, f]);
        assert!(o.status.success(), "the input is right: {}", text(&o));
    }
    let merged = run(&["merge", &a, &b, "-o", &c]);
    ([a, b, c], merged)
}

#[test]
fn compact_keeps_unused_declarations_unless_the_input_is_pruned() {
    let dir = Dir::new("compact-declarations");
    let input = dir.write("in.50", &(defined(["a", "b"]).replace("/0 A\n", "") + "X0\n"));
    let pruned = dir.path("pruned.50");
    let encoded = dir.path("out.5c");
    let expanded = dir.path("out.50");
    let check = |args: &[&str]| {
        let output = run(args);
        assert!(output.status.success(), "{}", text(&output));
    };
    check(&["prune", &input, "-o", &pruned]);
    for (source, axioms, definitions) in [(&input, 1, 2), (&pruned, 0, 1)] {
        check(&["compact", source, "-o", &encoded, "--verify"]);
        check(&["expand", &encoded, "-o", &expanded]);
        let output = std::fs::read_to_string(&expanded).unwrap();
        assert_eq!(output.lines().filter(|l| l.starts_with('X')).count(), axioms);
        assert_eq!(output.lines().filter(|l| l.starts_with('C')).count(), definitions);
        assert_eq!(output.lines().filter(|l| l.starts_with('/')).count(), 1);
        assert!(output.lines().any(|l| l.starts_with('/') && l.ends_with('B')));
    }
}

#[test]
fn a_merge_proves_the_theorems_of_both_inputs() {
    let dir = Dir::new("both");
    let ([a, b, c], merged) = merge(&dir, &defined(["a", "b"]), &defined(["a", "c"]));
    assert!(merged.status.success(), "{}", text(&merged));
    for (f, names) in [(&a, ["A", "B"]), (&b, ["A", "C"])] {
        // as a proof, the output has a definition more than each input
        let part = dir.path("part.50");
        assert!(run(&["prune", &c, "-o", &part, names[0], names[1]]).status.success());
        let o = run(&["compare", f, &part, names[0], names[1]]);
        assert!(o.status.success(), "{}", text(&o));
    }
}

#[cfg(feature = "verify")]
#[test]
fn shortening_checks_bound_names_in_a_named_hypothesis() {
    let dir = Dir::new("shorten-bound");
    let input = dir.write("in.50", &assumed("x", "A"));
    let output = dir.path("out.50");
    let shortened = run(&[&input, "-o", &output, "--claims"]);
    assert!(shortened.status.success(), "{}", text(&shortened));
    assert!(text(&shortened).lines().any(|line| line == "verified"));
    let compared = run(&["compare", &input, &output]);
    assert!(compared.status.success(), "{}", text(&compared));
}

#[cfg(feature = "verify")]
#[test]
fn shortening_accepts_a_respelled_bound_hypothesis() {
    let dir = Dir::new("respelled-hypothesis");
    // n2 and n11 assume the same proposition with different bound names.
    let input = dir.write(
        "in.50",
        r#"HOLTrace 1 noclaims
aA
aB
b0bool
b2##fun
d!v48
b2#$fun
b2!#fun
b2@!fun
c!=
d#f
e@@!
e%!@
U!
/!n0
Z!!
/!n1
b2$$fun
d%v52
f!!!
b2!^fun
b2@!fun
c!=
e@!@
e*!#
U!
/!n2
Z##
/!n3
b2&*fun
b2*!fun
b2!)fun
b2@!fun
c!=
c#=
e@@!
e2!@
U!
/!n10
f&0 0
e^*!
e2!@
U!
/!n11
Z#@
/!n12
"#,
    );
    let output = dir.path("out.50");
    let shortened = run(&[&input, "-o", &output, "--passes", "trivial"]);
    assert!(shortened.status.success(), "{}", text(&shortened));
    assert!(text(&shortened).lines().any(|line| line == "verified"));
    let exact = run(&["compare", &input, &output]);
    stops(&exact, 1, "the output says something else");
    let alpha = run(&["compare", "--alpha", &input, &output]);
    assert!(alpha.status.success(), "{}", text(&alpha));
}

/// Names of bound variables in hypotheses would be lost.
#[test]
fn a_merge_refuses_hypotheses_with_bound_variables() {
    let dir = Dir::new("bound");
    let (_, merged) = merge(&dir, &assumed("x", "A"), &assumed("y", "B"));
    stops(&merged, 2, "A has a hypothesis with bound variables; this is not supported");
}

#[test]
fn a_merge_refuses_other_orders_of_definitions() {
    let dir = Dir::new("order");
    let (_, merged) = merge(&dir, &defined(["a", "b"]), &defined(["b", "a"]));
    stops(&merged, 2, "they have the same definitions in different orders");
}

/// parts.mk separates names by blanks.
#[test]
fn a_split_refuses_a_base_with_a_blank_in_its_name() {
    let dir = Dir::new("blank");
    let (a, base) = (dir.write("a.50", &defined(["a", "b"])), dir.write("my base.50", &defined(["a", "c"])));
    let o = run(&["split", &a, "--base", &base, "-o", &dir.path("out")]);
    stops(&o, 2, "a name with a blank does not fit into parts.mk");
}

/// The files of a proof in an output directory of `split`.
fn parts_of(dir: &Dir, output: &str, name: &str) -> Vec<String> {
    let list = std::fs::read_to_string(dir.0.join(output).join("parts.mk")).unwrap();
    let line = list.lines().find_map(|l| l.strip_prefix(&format!("{name}.50: "))).unwrap();
    line.split(' ').map(String::from).collect()
}

/// Splits, and checks that the files of each input, one after the other, are
/// a trace that proves it. Returns the names of the shared files.
fn split_keeps(dir: &Dir, inputs: &[(&str, &str)], options: &[&str]) -> Vec<String> {
    let files: Vec<String> = inputs.iter().map(|(name, text)| dir.write(&format!("{name}.50"), text)).collect();
    let mut args = vec!["split"];
    args.extend(files.iter().map(String::as_str));
    let out = dir.path("parts");
    args.extend(["-o", &out, "--verify"]);
    args.extend(options);
    let o = run(&args);
    assert!(o.status.success(), "{}", text(&o));
    let read = |name: &str| std::fs::read_to_string(dir.0.join("parts").join(name)).unwrap();
    let mut shared = vec![];
    for ((name, _), f) in inputs.iter().zip(&files) {
        let mut parts = parts_of(dir, "parts", name);
        let all = dir.write("all.50", &parts.iter().map(|x| read(x)).collect::<String>());
        let o = run(&["compare", f, &all]);
        assert!(o.status.success(), "{name}: {}", text(&o));
        assert_eq!(parts.pop().unwrap(), format!("{name}.delta"));
        shared.extend(parts);
    }
    shared.sort();
    shared.dedup();
    shared
}

#[test]
fn the_files_of_a_split_prove_each_input() {
    let (a, b, c) = (defined(["a", "b"]), defined(["b", "a"]), defined(["c", "a"]));
    for (k, options) in [&["--no-families"][..], &[], &["--read-weight", "0.2"], &["--passes", "share"]].iter().enumerate() {
        split_keeps(&Dir::new(&format!("split{k}")), &[("x", &a), ("y", &a), ("z", &b)], options);
        split_keeps(&Dir::new(&format!("other{k}")), &[("x", &a), ("y", &c)], options);
    }
    // two pairs of proofs with only types and terms in common
    let d = defined(["c", "d"]);
    let pairs = [("p", &a), ("q", &a), ("r", &d), ("s", &d)].map(|(n, t)| (n, t.as_str()));
    let shared = split_keeps(&Dir::new("families"), &pairs, &[]);
    assert_eq!(shared, ["base.50", "family-1.50", "family-2.50"]);
    assert_eq!(split_keeps(&Dir::new("one-base"), &pairs, &["--no-families"]), ["base.50"]);
}

#[test]
fn a_base_serves_further_proofs() {
    let dir = Dir::new("further");
    let (a, b) = (dir.write("a.50", &defined(["a", "b"])), dir.write("b.50", &defined(["b", "a"])));
    let (c, first) = (dir.write("c.50", &defined(["a", "b"])), dir.path("first"));
    let o = run(&["split", &a, &c, "-o", &first, "--no-families"]);
    assert!(o.status.success(), "{}", text(&o));
    let (base, second) = (dir.path("first/base.50"), dir.path("second"));
    let o = run(&["split", "--base", &base, &a, "-o", &second, "--verify"]);
    assert!(o.status.success(), "{}", text(&o));
    // names, but no inference
    let delta = std::fs::read_to_string(dir.path("second/a.delta")).unwrap();
    assert!(delta.lines().all(|l| l.starts_with('/')), "{delta}");
    let real = std::fs::canonicalize(&base).unwrap().to_string_lossy().into_owned();
    assert_eq!(parts_of(&dir, "second", "a"), [&real, "a.delta"]);
    // the other one has its definitions in another order
    let o = run(&["split", "--base", &base, &b, "-o", &dir.path("third")]);
    assert!(!o.status.success() && text(&o).contains("before it"), "{}", text(&o));
    // that is all right if nobody looks at the order
    let e = dir.write("e.50", &defined(["d", "a"]));
    let o = run(&["split", "--base", &base, &e, "-o", &dir.path("third"), "--any-order"]);
    assert!(o.status.success(), "{}", text(&o));
    // several files can be the base, but a name stands for one theorem
    let (ab, d) = (dir.path("second/a.delta"), dir.write("d.50", &defined(["c", "d"])));
    let further = |input: &str| run(&["split", "--base", &base, "--base", &ab, input, "-o", &dir.path("fourth"), "--verify"]);
    let o = further(&d);
    assert!(o.status.success(), "{}", text(&o));
    // a new delta in the directory of the base
    let o = run(&["split", "--base", &base, &d, "-o", &first]);
    assert!(o.status.success(), "{}", text(&o));
    assert_eq!(["a", "c", "d"].map(|x| parts_of(&dir, "first", x)), ["a", "c", "d"].map(|x| ["base.50".into(), format!("{x}.delta")]));
    let o = further(&c);
    assert!(!o.status.success() && text(&o).contains("the base has a theorem"), "{}", text(&o));
}

#[test]
fn a_base_that_no_file_can_continue_is_refused() {
    let dir = Dir::new("no-base");
    let input = dir.write("b.50", &defined(["c", "d"]));
    // bool, x = x as the theorem A, and x |- x, which has no number
    let unstated = "HOLTrace 1\nb0bool\nd!x\nb2!!fun\nb2@!fun\nc!=\ne@!@\ne#!#\nR$\nt!\n/!A\nU$\n";
    let without_end = defined(["a", "b"]);
    for (name, base, reason) in [("unstated", unstated, "does not state all"), ("end", without_end.trim_end(), "does not end")] {
        let base = dir.write(&format!("{name}.50"), base);
        let o = run(&["split", "--base", &base, &input, "-o", &dir.path(name)]);
        assert!(!o.status.success() && text(&o).contains(reason), "{name}: {}", text(&o));
        assert!(!dir.0.join(name).join("b.delta").exists());
    }
}

/// Each run adds a line to the same `parts.mk`.
#[test]
fn proofs_can_be_added_at_the_same_time() {
    let dir = Dir::new("same-time");
    let (base, out) = (dir.write("base.50", &start("x")), dir.path("parts"));
    let names: Vec<String> = (0..24).map(|k| format!("p{k}")).collect();
    std::thread::scope(|s| {
        for n in &names {
            let input = dir.write(&format!("{n}.50"), &defined([n, "other"]));
            let (base, out) = (&base, &out);
            s.spawn(move || {
                let o = run(&["split", "--base", base, &input, "-o", out, "--verify"]);
                assert!(o.status.success(), "{}", text(&o));
            });
        }
    });
    for n in &names {
        assert_eq!(parts_of(&dir, "parts", n)[1..], [format!("{n}.delta")]);
    }
    let left: Vec<_> =
        std::fs::read_dir(&out).unwrap().map(|f| f.unwrap().file_name().into_string().unwrap()).filter(|f| f.contains(".part")).collect();
    assert!(left.is_empty(), "{left:?}");
}

#[test]
fn a_delta_does_not_replace_a_file_in_use() {
    let dir = Dir::new("in-use");
    std::fs::create_dir_all(dir.0.join("other")).unwrap();
    let base = dir.write("base.50", &start("x"));
    let (a, b) = (dir.write("a.50", &defined(["a", "b"])), dir.write("b.50", &defined(["c", "d"])));
    // another proof with the name of the first one
    let other = dir.write("other/a.50", &defined(["c", "d"]));
    let (out, delta) = (dir.path("D"), dir.path("D/a.delta"));
    let split = |input: &str, more: &[&str]| run(&[&["split", input, "-o", &out, "--verify", "--base", &base], more].concat());
    let files = || ["a.delta", "parts.mk"].map(|f| std::fs::read(dir.0.join("D").join(f)).unwrap());
    let refused = |o: Output, old: &[Vec<u8>; 2], reason: &str| {
        assert!(!o.status.success() && text(&o).contains(reason), "{}", text(&o));
        assert_eq!(&files(), old);
        // no temporary files either
        assert!(std::fs::read_dir(&out).unwrap().all(|f| !f.unwrap().file_name().to_string_lossy().contains(".part")));
    };
    let o = split(&a, &[]);
    assert!(o.status.success(), "{}", text(&o));
    let old = files();
    refused(split(&other, &["--base", &delta]), &old, "--base");
    refused(split(&other, &["--base", &dir.path("other/../D/a.delta")]), &old, "--base");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&delta, dir.0.join("link.50")).unwrap();
        refused(split(&other, &["--base", &dir.path("link.50")]), &old, "--base");
    }
    // a proof can replace its own delta
    let o = split(&other, &[]);
    assert!(o.status.success(), "{}", text(&o));
    assert_ne!(files(), old);
    let o = split(&a, &[]);
    assert!(o.status.success(), "{}", text(&o));
    assert_eq!(files(), old);
    // but not if another proof continues it
    let o = split(&b, &["--base", &delta]);
    assert!(o.status.success(), "{}", text(&o));
    let old = files();
    refused(split(&other, &[]), &old, "b.50 needs it");
}

#[test]
fn a_split_does_not_replace_its_inputs_or_the_base_of_others() {
    let dir = Dir::new("overwrite");
    let (first, second) = (defined(["a", "b"]), defined(["c", "d"]));
    let b = dir.write("b.50", &second);
    // the output has files with these names, too
    for name in ["base.50", "family-1.50", "a.delta"] {
        let input = dir.write(name, &first);
        let o = run(&["split", &input, &b, "-o", &dir.path("")]);
        assert!(!o.status.success() && text(&o).contains("it is an input"), "{name}: {}", text(&o));
        assert_eq!(std::fs::read_to_string(&input).unwrap(), first);
        std::fs::remove_file(input).unwrap();
    }
    let (a, c) = (dir.write("a.50", &first), dir.write("c.50", &second));
    let out = dir.path("parts");
    let split = |inputs: &[&str]| run(&[&["split", "-o", &out], inputs].concat());
    let files = || ["base.50", "a.delta", "b.delta", "parts.mk"].map(|f| std::fs::read(dir.0.join("parts").join(f)).unwrap());
    assert!(split(&[&a, &b]).status.success());
    let old = files();
    let o = split(&[&b, &c]);
    assert!(!o.status.success() && text(&o).contains("a.50 needs it"), "{}", text(&o));
    assert_eq!(files(), old);
    assert!(!dir.0.join("parts/c.delta").exists());
    // the same again, and with a further proof
    assert!(split(&[&a, &b]).status.success());
    assert_eq!(files(), old);
    let o = split(&[&a, &b, &c]);
    assert!(o.status.success(), "{}", text(&o));
}

#[test]
fn a_merge_fails_rather_than_leave_an_input_out() {
    // the same name for two conclusions
    let dir = Dir::new("left-out");
    let (a, b) = (dir.write("a.50", &assumed("x", "A")), dir.write("b.50", &assumed("y", "A")));
    let o = run(&["merge", &a, &b, "-o", &dir.path("c.50")]);
    assert!(!o.status.success(), "an input is missing and the exit code is 0:\n{}", text(&o));
    assert!(!std::path::Path::new(&dir.path("c.50")).exists());
}

#[test]
fn two_theorems_with_one_name_are_not_dropped_silently() {
    // |- v = v for two terms, both called A
    let dir = Dir::new("twice");
    let t = start("x") + "R1\nR0\n/0 A\n/1 A\n";
    let (a, c) = (dir.write("a.50", &t), dir.path("c.50"));
    let o = run(&["merge", &a, "-o", &c]);
    assert!(!o.status.success(), "one of the two theorems A is gone, without a message:\n{}", text(&o));
}

#[test]
fn prune_refuses_unknown_names() {
    let dir = Dir::new("unknown");
    let (a, c) = (dir.write("a.50", &assumed("x", "A")), dir.path("c.50"));
    let o = run(&["prune", &a, "-o", &c, "NO_SUCH_THEOREM"]);
    let written = std::fs::read_to_string(&c).unwrap_or_default();
    assert!(!o.status.success(), "exit code 0 and an empty trace: {written:?}");
}

#[test]
fn prune_runs_what_it_writes() {
    let dir = Dir::new("wrong");
    // MK_COMB of v = v and v = v, but v is no function
    let t = start("x") + "R0\nR0\nE0 1\n/2 A\nR1\n/3 B\n";
    let (a, c) = (dir.write("a.50", &t), dir.path("c.50"));
    let o = run(&["prune", &a, "-o", &c]);
    assert!(!o.status.success() && text(&o).contains("no proof"), "{}", text(&o));
    assert!(!std::path::Path::new(&c).exists());
    // the other theorem is right
    let o = run(&["prune", &a, "-o", &c, "B"]);
    assert!(o.status.success(), "{}", text(&o));
    let o = run(&["prune", &a, "-o", &c, "--no-check"]);
    assert!(o.status.success(), "{}", text(&o));
}

#[test]
fn every_command_writes_claims() {
    let dir = Dir::new("claims");
    let (a, b) = (dir.write("a.50", &defined(["a", "b"])), dir.write("b.50", &defined(["c", "d"])));
    let first = |file: &str| std::fs::read_to_string(dir.path(file)).unwrap().lines().next().unwrap().to_owned();
    let (with, without) = ("HOLTrace 1", "HOLTrace 1 noclaims");
    let ok = |args: &[&str]| {
        let o = run(args);
        assert!(o.status.success(), "{args:?}: {}", text(&o));
    };
    for command in [&["prune"][..], &[], &["merge"]] {
        let run = |input: &str, output: &str, more: &[&str]| ok(&[command, &[input, "-o", &dir.path(output), "--verify"], more].concat());
        // by default as in the input, or as wanted
        run(&a, "plain.50", &[]);
        assert_eq!(first("plain.50"), without);
        run(&a, "claims.50", &["--claims"]);
        assert_eq!(first("claims.50"), with);
        run(&dir.path("claims.50"), "same.50", &[]);
        assert_eq!(first("same.50"), with);
        run(&dir.path("claims.50"), "again.50", &["--no-claims"]);
        assert_eq!(first("again.50"), without);
    }
    ok(&["compact", &a, "-o", &dir.path("a.5c")]);
    ok(&["expand", &dir.path("a.5c"), "-o", &dir.path("expanded.50")]);
    assert_eq!(first("expanded.50"), with);
    // deltas are like their base
    ok(&["split", &a, &b, "-o", &dir.path("S"), "--claims", "--verify"]);
    assert_eq!(first("S/base.50"), with);
    let c = dir.write("c.50", &defined(["a", "c"]));
    let (parts, base) = (dir.path("S"), dir.path("S/base.50"));
    let further = ["split", &c, "-o", &parts, "--base", &base, "--verify"];
    ok(&further);
    assert!(std::fs::read_to_string(dir.path("S/c.delta")).unwrap().contains("\nt"));
    let o = run(&[&further[..], &["--no-claims"]].concat());
    assert!(!o.status.success() && text(&o).contains("a delta must be the same"), "{}", text(&o));
}
