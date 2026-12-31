//! Tests of the common parts on random proofs: format, pruning, comparison,
//! merging and the pipeline.

use crate::config::Config;
use crate::outline::{restate, Outline};
use crate::pipeline::{memory_mb, peak_memory_mb, Event, Pipeline, State};
use crate::testing::{logic::random_deduction, random_proof};
use crate::theory::theory;
use crate::trace::claims::Claims;
use crate::trace::read::{read, read_back};
use crate::trace::{layout, prune::prune, write::write};
use inspect::Proof;
use std::io::Cursor;
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

fn bytes(p: &Proof, o: &Outline) -> Vec<u8> {
    let mut b = vec![];
    write(p, o, None, &mut b).unwrap();
    b
}

#[test]
fn written_traces_read_back() {
    for seed in 0..60 {
        let (p, o) = random_proof(seed, 300);
        let b = bytes(&p, &o);
        let (q, r) = read(&b).unwrap();
        let (x, y) = (State::new(&p, &o).unwrap(), State::new(&q, &r).unwrap());
        assert_eq!(theory(&x.proof, &x.outline.named).difference(&theory(&y.proof, &y.outline.named)), None);
        assert_eq!(bytes(&q, &r), b, "seed {seed}: writing is stable");
    }
}

#[test]
fn the_other_layout_says_the_same_and_is_not_longer() {
    for seed in 0..30 {
        let (p, o) = random_proof(seed, 400);
        let mut b = vec![];
        layout::write(&p, &o, None, 2, &mut b).unwrap();
        assert!(b.len() <= bytes(&p, &o).len());
        let (q, r) = read(&b).unwrap();
        let s = State::new(&p, &o).unwrap();
        assert_eq!(theory(&q, &r.named), theory(&s.proof, &s.outline.named));
    }
}

/// `HOLTRACE_TEST_FILES` names a directory to keep the files, for HOLTrace's
/// own `holtrace-verify`.
#[test]
fn claims_are_those_of_hol_light() {
    let keep = std::env::var_os("HOLTRACE_TEST_FILES").map(std::path::PathBuf::from);
    for seed in 0..200 {
        for (kind, (p, o)) in [random_proof(seed, 300), random_deduction(seed, 60)].into_iter().enumerate() {
            let mut s = State::new(&p, &o).unwrap();
            let claims = Claims::new(&mut s.proof);
            for (k, relay) in [false, true].into_iter().enumerate() {
                let mut b = vec![];
                match relay {
                    false => write(&s.proof, &s.outline, Some(&claims), &mut b).unwrap(),
                    true => layout::write(&s.proof, &s.outline, Some(&claims), 2, &mut b).unwrap(),
                };
                let (q, r) = read_back(&b, true).unwrap();
                assert_eq!(theory(&q, &r.named), theory(&s.proof, &s.outline.named));
                assert!(read_back(&b, false).is_err());
                if let Some(d) = &keep {
                    std::fs::write(d.join(format!("{seed}-{kind}-{k}.50")), &b).unwrap();
                }
            }
        }
    }
}

#[test]
fn claims_must_be_exact_in_the_output() {
    // EQ_MP (q = p |- q = p) (q |- q); a variable comes before an equation
    let before = "HOLTrace 1\nb0bool\nd0q\nd0p\nb2!!fun\nb2@!fun\nc!=\ne1 2 0\ne0 3 1\nU0\nt0 0\nU1\nt1 1\nU4\nt4 4\nP2 0\n";
    for (claim, right) in [("t0 4 1", true), ("t4 0 1", false), ("t0 0 4 1", false)] {
        let t = format!("{before}{claim}\n/!T\n");
        read(t.as_bytes()).unwrap();
        assert_eq!(read_back(t.as_bytes(), true).is_ok(), right, "{claim}");
    }
}

#[test]
fn an_inference_can_have_several_claims() {
    // both numbers stand for p |- p
    let t = "HOLTrace 1\nb0bool\nd0p\nU0\nt0 0\n/0 A\nt0 0\n/1 B\nZ0 1\n";
    let (p, o) = read(t.as_bytes()).unwrap();
    assert_eq!(p.len(), 2);
    assert_eq!(o.named, [(0, "A".into()), (0, "B".into())]);
    assert!(read(b"HOLTrace 1\nb0bool\nd0p\nt0 0\n").is_err());
}

#[test]
fn pruning_keeps_what_one_theorem_needs() {
    for seed in 0..60 {
        let (p, o) = random_proof(seed, 300);
        let b = bytes(&p, &o);
        let mut all = vec![];
        prune(&mut Cursor::new(&b), &[], 2, &mut all).unwrap();
        let mut again = vec![];
        prune(&mut Cursor::new(&all), &[], 2, &mut again).unwrap();
        assert_eq!(all, again, "seed {seed}: nothing left to prune");
        read(&all).unwrap();
        let mut one = vec![];
        prune(&mut Cursor::new(&b), &["last".into()], 2, &mut one).unwrap();
        let (q, r) = read(&one).unwrap();
        assert!(q.len() <= p.len());
        let last = r.named.iter().find(|n| n.1 == "last").unwrap().0;
        let statement = |p, i| crate::theory::statement(p, i);
        assert_eq!(statement(&q, last), statement(&p, o.named[0].0));
    }
}

#[test]
fn claims_are_checked_and_pruned() {
    // p |- p, |- p = p with claims; the REFL is not needed
    let start = "HOLTrace 1\nb0bool\nd0 p\nd0 q\nU0\nt0 0\nR1\nb2!!fun\nb2@!fun\nc2=\ne1 2 1\ne0 3 1\nt4\n/0 A\n";
    let (p, o) = read(start.as_bytes()).unwrap();
    assert_eq!((p.len(), o.named.len()), (2, 1));
    let wrong = start.replace("t0 0\n", "t1 0\n");
    assert!(read(wrong.as_bytes()).is_err_and(|e| e.to_string().contains("hypotheses")));
    let wrong = start.replace("t0 0\n", "t0 1\n");
    assert!(read(wrong.as_bytes()).is_err_and(|e| e.to_string().contains("conclusion")));
    let mut b = vec![];
    prune(&mut Cursor::new(start), &[], 2, &mut b).unwrap();
    assert_eq!(String::from_utf8(b).unwrap(), "HOLTrace 1\nb0bool\nd!p\nU!\nt!!\n/!A\n");
}

#[test]
fn broken_traces_do_no_harm() {
    let (p, o) = random_proof(1, 200);
    let mut b = vec![];
    prune(&mut Cursor::new(bytes(&p, &o)), &[], 2, &mut b).unwrap();
    let text = String::from_utf8(b).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    // it may still be a proof, even of the same theorems, but must not make the
    // reader or the pruner panic
    let test = |l: &[&str]| {
        let t = l.join("\n") + "\n";
        let _ = read(t.as_bytes());
        let _ = prune(&mut Cursor::new(t.as_bytes()), &[], 2, &mut vec![]);
    };
    for i in 1..lines.len() {
        // without line i, everything after it means something else
        let mut l = lines.clone();
        l.remove(i);
        test(&l);
        for k in (1..lines.len()).step_by(7) {
            let mut l = lines.clone();
            l.swap(i, k);
            test(&l);
        }
    }
}

#[test]
fn a_constant_is_not_used_before_its_definition() {
    // c = (\x. x), used above and below its definition
    let start = "HOLTrace 1 noclaims\nb0 bool\nb2 0 0 fun\nb2 1 0 fun\nb2 1 2 fun\nd0 x\nf1 0 0\nc3 =\nd1 c\ne2 2 3\ne2 4 1\n";
    let (define, constant, rest) = ("C5 c\n", "c1 c\nR6\n", "/! A\n");
    let prune = |t: String| prune(&mut Cursor::new(t.as_bytes()), &[], 2, &mut vec![]);
    assert!(prune([start, define, constant, rest].concat()).is_ok());
    let e = prune([start, constant, rest, define].concat()).unwrap_err().to_string();
    assert!(e.contains("c is used before its definition"), "{e}");
}

/// Checkers find the type of the witness and the type variables themselves. But
/// a trace that says something else about them is wrong.
#[test]
fn type_definitions_say_what_they_define() {
    // the type t of all terms y with (\x:A. x) = y
    let v1 = "HOLTrace 1 noclaims\nb0 bool\naA\nb2 1 1 fun\nb2 2 0 fun\nb2 2 3 fun\nd1 x\nf2 0 0\nc4 =\ne3 2 1\nR1\n";
    let v2 = "HOLTrace-c 8\nb0 bool\naA\nb2 1 1 fun\nb2 2 0 fun\nb2 2 3 fun\nd1 x\n:\\%0%0\nc4 =\n:@%2%1\n=r%1\n";
    let errors = |definition: &str| {
        let [v1, v2] = [v1, v2].map(|start| format!("{start}A{definition}\n/1 T\n"));
        [read(v1.as_bytes()).err(), compact::replay::replay(v2.as_bytes()).err()].map(|e| e.map_or("".into(), |e| e.to_string()))
    };
    assert_eq!(errors("2 3 0]t]mk]dest]A]"), ["", ""]);
    for (definition, error) in [
        ("0 3 0]t]mk]dest]A]", "not the type of the witness"),
        ("2 3 0]t]mk]dest]", "other type variables"),
        ("2 3 0]t]mk]dest]B]", "other type variables"),
        ("2 3 0]t]mk]dest]A]B]", "other type variables"),
        ("2 3 0]t]mk]dest]A]]", "other type variables"),
    ] {
        assert!(errors(definition).iter().all(|e| e.contains(error)), "{definition}: {:?}", errors(definition));
    }
}

#[test]
fn theories_differ_if_a_statement_does() {
    let (p, o) = random_proof(3, 200);
    let t = theory(&p, &o.named);
    let mut renamed = o.clone();
    renamed.named[0].1 = "other".into();
    assert_ne!(theory(&p, &renamed.named), t);
    let mut fewer = o.clone();
    fewer.named.pop();
    assert!(theory(&p, &fewer.named).difference(&t).is_some());
}

#[test]
fn theories_differ_if_a_hypothesis_does() {
    let mut p = Proof::new();
    let [x, y] = ["x", "y"].map(|s| {
        let n = p.name(s);
        p.var(n, p.bool_ty)
    });
    let same = p.refl(x).unwrap();
    // x |- x = x and y |- x = x
    let [with_x, with_y] = [x, y].map(|h| {
        let h = p.assume(h).unwrap();
        let e = p.deduct(h, same).unwrap();
        p.eq_mp(e, h).unwrap()
    });
    assert_eq!(p.concl(with_x), p.concl(same));
    let [a, b, c] = [same, with_x, with_y].map(|th| theory(&p, &[(th, "A".into())]));
    assert!(a != b && b != c && a != c);
    assert!(b.difference(&a).is_some() && a.difference(&b).is_some() && c.difference(&b).is_some());
}

#[test]
fn restating_adds_hypotheses_and_bound_names() {
    let mut p = Proof::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|s| {
        let n = p.name(s);
        p.var(n, p.bool_ty)
    });
    let (f, g) = (p.abs(x, x), p.abs(y, y));
    let (new, old) = (p.refl(f).unwrap(), p.refl(g).unwrap());
    // a, b |- (\y. y) = (\y. y)
    let old = [a, b].into_iter().fold(old, |old, h| {
        let h = p.assume(h).unwrap();
        let e = p.deduct(h, old).unwrap();
        p.eq_mp(e, h).unwrap()
    });
    let th = restate(&mut p, new, old).unwrap();
    assert_eq!((p.concl(th), p.hyps_id(th)), (p.concl(old), p.hyps_id(old)));
    assert!(restate(&mut p, old, new).is_err(), "hypotheses cannot vanish");
}

#[test]
fn threads_make_no_difference() {
    let text = "steps = [{ best_of = [[\"sink\"], [\"tidy\"], [\"tidy\", \"sink\"]] }, { steps = [\"tidy\"], until = \"fixpoint\" }]";
    let mut config = Config::parse(text).unwrap();
    for seed in 0..10 {
        let (p, o) = random_proof(seed, 500);
        let results = [1, 3].map(|threads| {
            config.threads = threads;
            let s = State::new(&p, &o).unwrap();
            let (s, reports) = Pipeline::new(&config, Instant::now(), &|_| ()).run(s);
            (bytes(&s.proof, &s.outline), reports.len())
        });
        assert_eq!(results[0], results[1]);
        assert!(read(&results[0].0).unwrap().0.len() <= p.len());
    }
}

/// The most passes that run at the same time in three branches.
fn passes_at_once(threads: usize, memory_mb: u64) -> usize {
    let mut config = Config::parse("steps = [{ best_of = [[\"sink\"], [\"tidy\"], [\"tidy\", \"sink\"]] }]").unwrap();
    (config.threads, config.memory_mb) = (threads, memory_mb);
    let (p, o) = random_proof(1, 200);
    let begin = Instant::now();
    // passes that run, and the most so far
    let (state, change) = (Mutex::new((0, 0)), Condvar::new());
    let progress = |e: Event| {
        let mut s = state.lock().unwrap();
        match e {
            Event::Start(_) => {
                *s = (s.0 + 1, s.1.max(s.0 + 1));
                change.notify_all();
                // gives the others time to start, two seconds in all
                let left = Duration::from_secs(2).saturating_sub(begin.elapsed());
                drop(change.wait_timeout_while(s, left, |s| s.1 < threads));
            }
            Event::Done(_) => s.0 -= 1,
            Event::Slice(..) => {}
        }
    };
    Pipeline::new(&config, begin, &progress).run(State::new(&p, &o).unwrap());
    let most = state.lock().unwrap().1;
    most
}

#[test]
fn branches_share_the_threads() {
    assert_eq!([1, 2, 3].map(|n| passes_at_once(n, 0)), [1, 2, 3]);
    // too little memory for two branches, but enough for one
    if let Some(m) = memory_mb() {
        assert!(passes_at_once(2, 5 * m) <= 1);
    }
}

#[test]
fn a_step_waits_for_a_useful_one() {
    let (p, o) = random_proof(5, 200);
    let passes = |text: &str| {
        let config = Config::parse(text).unwrap();
        let (_, reports) = Pipeline::new(&config, Instant::now(), &|_| ()).run(State::new(&p, &o).unwrap());
        reports.iter().map(|r| r.pass).collect::<Vec<_>>()
    };
    // the second `tidy` saves nothing
    let next = "{ pass = \"sink\", if_saved = 0.01 }, { pass = \"share\", if_saved = 0.01 }, \"tidy\"";
    assert_eq!(passes(&format!("steps = [\"tidy\", \"tidy\", {next}]")), ["tidy"; 3]);
    // a pass that makes the proof longer does not stop a step without the key
    assert_eq!(passes("steps = [{ together = [\"cut\", \"cut\", \"tidy\"] }]"), ["cut", "cut", "tidy"]);
}

#[test]
fn limits_stop_the_pipeline() {
    let mut config = Config::parse("steps = [\"tidy\", { best_of = [[\"tidy\"]] }]").unwrap();
    config.seconds = 1e-9;
    let (p, o) = random_proof(5, 200);
    let s = State::new(&p, &o).unwrap();
    let size = s.size;
    let (s, reports) = Pipeline::new(&config, Instant::now(), &|_| ()).run(s);
    assert_eq!((s.size, reports.len()), (size, 0));
}

#[test]
fn memory_in_use_is_measured_in_mb() {
    if memory_mb().is_some() {
        let v = std::hint::black_box(vec![1u8; 128 << 20]);
        assert!(memory_mb().is_some_and(|m| m >= 128));
        drop(v);
        assert!(peak_memory_mb().is_some_and(|m| m >= 128));
    }
}

/// The verified kernel accepts what the ordinary one accepts, and sees the
/// difference between two traces.
#[cfg(feature = "verify")]
#[test]
fn verified_kernel_agrees() {
    let bytes = |seed| {
        let (p, o) = random_proof(seed, 150);
        let s = State::new(&p, &o).unwrap();
        let mut out = vec![];
        crate::trace::write::write(&s.proof, &s.outline, None, &mut out).unwrap();
        out
    };
    let mut different = 0;
    for seed in 0..200 {
        let (a, b) = (bytes(seed), bytes(seed + 1));
        inspect::util::with_big_stack(|| {
            assert_eq!(verify::compare(&a[..], &a[..], &[]), Ok(()), "seed {seed}");
            different += verify::compare(&a[..], &b[..], &[]).is_err() as u32;
        });
    }
    assert!(different > 150, "{different}");
}

/// The reader of the verified checker shares no code with `trace::read`. Both
/// must accept the same files, also after small damages.
#[cfg(feature = "verify")]
#[test]
fn both_readers_accept_the_same_files() {
    let accepts = |text: &[u8]| {
        let here = crate::trace::read::read(text).err().map(|e| e.0.into_owned());
        let there = verify::validate(text, &[]).err();
        let unnamed = matches!(&there, Some(verify::Refusal::Unclear(e)) if e == "no theorem has a name");
        assert!(unnamed || here.is_none() == there.is_none(), "{here:?}, {there:?}:\n{}", String::from_utf8_lossy(text));
        here.is_none()
    };
    let characters = b"019AV !@(-]btCR/\x7f\xc3";
    let (mut good, mut bad) = (0, 0);
    inspect::util::with_big_stack(|| {
        for seed in 0..12 {
            let (p, o) = random_proof(seed, 60);
            let mut s = State::new(&p, &o).unwrap();
            let claims = (seed % 2 == 1).then(|| crate::trace::claims::Claims::new(&mut s.proof));
            let mut text = vec![];
            crate::trace::write::write(&s.proof, &s.outline, claims.as_ref(), &mut text).unwrap();
            assert!(accepts(&text));
            let mut random = crate::random::Random::new(seed);
            let mut count = |ok: bool| if ok { good += 1 } else { bad += 1 };
            count(accepts(&text[..text.len() - 1]));
            let lines: Vec<&[u8]> = text.split_inclusive(|&c| c == b'\n').collect();
            for (i, line) in lines.iter().enumerate().skip(1) {
                let with = |new: &[u8]| [&lines[..i].concat(), new, &lines[i + 1..].concat()].concat();
                count(accepts(&with(b"")));
                count(accepts(&with(&[*line, *line].concat())));
                for at in 0..line.len() - 1 {
                    let c = characters[random.below(characters.len() as u32) as usize];
                    // cut, drop, insert, replace
                    count(accepts(&with(&[&line[..at], b"\n"].concat())));
                    count(accepts(&with(&[&line[..at], &line[at + 1..]].concat())));
                    count(accepts(&with(&[&line[..at], &[c], &line[at..]].concat())));
                    count(accepts(&with(&[&line[..at], &[c], &line[at + 1..]].concat())));
                }
            }
        }
    });
    assert!(good > 500 && bad > 5000, "{good} {bad}");
}
