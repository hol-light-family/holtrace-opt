//! Tests of `merge` and `split`: whatever the inputs have in common and
//! wherever they differ, each of them can be read back.

use crate::merge::{Merged, Merger};
use crate::outline::Outline;
use crate::pipeline::State;
use crate::random::Random;
use crate::rebuild::Rebuild;
use crate::split::{write_delta_for, Split};
use crate::testing::random_proof;
use crate::theory::{difference_for, further_axiom, meaning, meaning_in_any_order, theory};
use crate::trace::prune::prune;
use crate::trace::read::{read, Reader};
use crate::trace::write::{write, Numbers};
use inspect::{Proof, Result, Rule, Term, Thm, Tm};
use std::collections::BTreeSet;
use std::io::Cursor;

type Input = (Proof, Outline);

fn merged(inputs: &[Input]) -> Merged {
    let mut m = Merger::default();
    inputs.iter().for_each(|(p, o)| m.add(p, o).unwrap());
    m.finish().unwrap()
}

/// Writes all theorems into one trace, and checks it if that works.
fn one_file(inputs: &[Input]) -> Result<Proof> {
    let mut bytes = vec![];
    merged(inputs).write(&mut bytes)?;
    let (p, o) = read(&bytes).unwrap();
    for (q, r) in inputs {
        let named: Vec<_> = o.named.iter().filter(|n| r.named.iter().any(|m| m.1 == n.1)).cloned().collect();
        assert_eq!(difference_for(&p, &named, &meaning(q, &r.named)), None);
        // also for a reader that only knows how to prune
        let names: Vec<String> = r.named.iter().map(|n| n.1.clone()).collect();
        let mut part = vec![];
        prune(&mut Cursor::new(&bytes), &names, 2, &mut part).unwrap();
        let (p, mut o) = read(&part).unwrap();
        // a theorem of both inputs has the names of both
        o.named.retain(|n| names.contains(&n.1));
        assert_eq!(meaning(&p, &o.named), meaning(q, &r.named));
    }
    Ok(p)
}

/// Splits, and checks that the pieces of each input say what it says.
/// Returns the inferences of the shared pieces and of the deltas.
fn split(m: &Merged, inputs: &[Input], weight: f64, families: bool) -> (u64, Vec<u64>) {
    let s = Split::new(m, weight, families).unwrap();
    let mut done: Vec<(Reader, Numbers, Vec<u8>)> = vec![];
    let (mut shared, mut deltas) = (0, vec![0; inputs.len()]);
    for (k, x) in s.pieces.iter().enumerate() {
        let (mut r, at, mut all) = match x.after {
            None => (Reader::new(Proof::new()), None, vec![]),
            Some(j) => (done[j].0.clone(), Some(&done[j].1), done[j].2.clone()),
        };
        let mut bytes = vec![];
        let (size, numbers) = s.write(k, at, &mut bytes).unwrap();
        if at.is_none() { r.read(&bytes) } else { r.read_part(&bytes) }.unwrap();
        // the files one after the other are a trace
        all.extend(bytes);
        assert_eq!(read(&all).unwrap().0.len(), r.p.len());
        if x.last {
            let (p, o) = &inputs[x.inputs[0]];
            assert_eq!(meaning(&r.p, &r.named), meaning(p, &o.named), "input {} with weight {weight}", x.inputs[0]);
            deltas[x.inputs[0]] += size.inferences;
        } else {
            shared += size.inferences;
        }
        done.push((r, numbers, all));
    }
    // each input has one delta
    assert_eq!(s.pieces.iter().filter(|x| x.last).map(|x| x.inputs[0]).collect::<BTreeSet<_>>().len(), inputs.len());
    (shared, deltas)
}

/// Adds `input` to a file with the others, if they fit into one, and checks
/// the result. Returns the inferences of its delta.
fn add_to_base(others: &[Input], (p, o): &Input) -> Result<u64> {
    // it may be one of the others, but a name stands for one theorem
    let named = o.named.iter().map(|(i, name)| (*i, format!("{name} again"))).collect();
    let o = &Outline { named, ..o.clone() };
    let mut base = vec![];
    merged(others).write(&mut base)?;
    let mut r = Reader::new(Proof::new());
    r.read(&base).unwrap();
    let old = r.named.len();
    let mut delta = vec![];
    let done = write_delta_for(&r, p, o, false, &mut delta);
    let mut again = r.clone();
    if done.is_ok() {
        r.read_part(&delta).unwrap();
        assert_eq!(meaning(&r.p, &r.named[old..]), meaning(p, &o.named));
    }
    // more proofs fit if the order of the definitions may change
    delta.clear();
    match write_delta_for(&again, p, o, true, &mut delta) {
        Ok(_) => {
            again.read_part(&delta).unwrap();
            assert_eq!(meaning_in_any_order(&again.p, &again.named[old..]), meaning_in_any_order(p, &o.named));
        }
        Err(e) => assert!(done.is_err() && !e.to_string().contains("before it"), "{e}"),
    }
    Ok(done?.inferences)
}

/// What a reader of the pruned trace gets.
fn pruned(p: &Proof, o: &Outline) -> Input {
    let (mut all, mut part) = (vec![], vec![]);
    write(p, o, None, &mut all).unwrap();
    prune(&mut Cursor::new(&all), &[], 2, &mut part).unwrap();
    read(&part).unwrap()
}

#[test]
fn a_proof_and_its_copy_need_no_more_than_one() {
    for seed in 0..20 {
        let (p, o) = random_proof(seed, 300);
        let input = pruned(&p, &o);
        let inputs = [input.clone(), input.clone()];
        let p = one_file(&inputs).unwrap();
        // two lines may restore the bound names of a theorem
        let most = input.0.len() + 2 * input.1.named.len() as u32;
        assert!(p.len() <= most);
        for families in [false, true] {
            let (shared, deltas) = split(&merged(&inputs), &inputs, 0.1, families);
            assert_eq!(deltas, [0, 0]);
            assert!(shared <= most as u64);
        }
        assert_eq!(add_to_base(&inputs[..1], &input).unwrap(), 0);
    }
}

#[test]
fn random_proofs_share_what_they_can() {
    for seed in 0..15 {
        let inputs: Vec<Input> = (0..4)
            .map(|k| {
                let (p, o) = random_proof(4 * seed + k, 200);
                pruned(&p, &o)
            })
            .collect();
        let m = merged(&inputs);
        let (shared, deltas) = split(&m, &inputs, 0.0, false);
        // each line is written once, but for the names of a theorem
        assert!(shared > 0 && shared + deltas.iter().sum::<u64>() <= m.proof.len() as u64);
        for weight in [0.03, 0.3, 3.0] {
            split(&m, &inputs, weight, false);
            split(&m, &inputs, weight, true);
        }
    }
}

/// Defines some constants and types, each in one of a few ways, in a random
/// order. Some theorems mention them, and others only use them.
fn random_library(seed: u64) -> Input {
    let mut p = Proof::new();
    let mut random = Random::new(seed);
    let x = p.name("x");
    let x = p.var(x, p.bool_ty);
    let same = p.eq(x, x);
    let bodies = [p.abs(x, x), p.abs(x, same)];
    // no other theorem proves what the type definitions need, perhaps with
    // a definition that comes later in another input
    let odd = [p.eq(same, x), p.eq(x, same)].map(|t| p.abs(x, t));
    // \u y. u and \u y. y for all types
    let alpha = p.name("A");
    let alpha = p.type_var(alpha);
    let [u, y] = ["u", "y"].map(|s| {
        let n = p.name(s);
        p.var(n, alpha)
    });
    let general = [u, y].map(|t| {
        let t = p.abs(y, t);
        p.abs(u, t)
    });
    let mut names = vec!["a", "b", "c", "d", "e", "f", "g", "h", "t"];
    let mut constants: Vec<Tm> = vec![];
    let mut theorems: Vec<Thm> = vec![];
    while !names.is_empty() {
        let name = names.remove(random.below(names.len() as u32) as usize);
        if random.below(4) == 0 {
            continue;
        }
        let version = random.below(3) as usize % 2;
        // l = r, or l = r = l, in which r is a helper
        let use_it = |p: &mut Proof, i: Thm, says: bool| match says {
            true => i,
            false => {
                let back = Rebuild::new(p).sym(i).unwrap();
                p.trans(i, back).unwrap()
            }
        };
        if name == "t" {
            // a type for the functions that are equal to this one
            let th = p.refl(odd[version]).unwrap();
            let Term::App { fun: pred, .. } = p.term(p.concl(th)) else { unreachable!() };
            let i = p.type_def(p.type_of(odd[version]), pred, th, "]t]mk_t]dest_t]").unwrap();
            let i = p.type_def_rep(i).unwrap();
            theorems.push(use_it(&mut p, i, random.coin()));
            continue;
        }
        if name > "f" {
            let c = p.name(name);
            let c = p.var(c, p.type_of(general[0]));
            let eq = p.eq(c, general[version]);
            let i = p.define(eq).unwrap();
            let i = Rebuild::new(&mut p).sym(i).unwrap();
            theorems.push(use_it(&mut p, i, random.coin()));
            // also for another type
            let i = p.inst_type(i, &[(alpha, p.bool_ty)]).unwrap();
            theorems.push(use_it(&mut p, i, random.coin()));
            continue;
        }
        let body = match random.below(6) {
            0 if !constants.is_empty() => constants[random.below(constants.len() as u32) as usize],
            1 => bodies[1],
            _ => bodies[0],
        };
        let c = p.name(name);
        let c = p.var(c, p.type_of(body));
        let eq = p.eq(c, body);
        let definition = p.define(eq).unwrap();
        constants.push(p.dest_eq(p.concl(definition)).unwrap().0);
        match random.below(12) {
            // an axiom about the constant
            0 => {
                let c = p.app(constants[constants.len() - 1], x);
                let c = p.eq(c, c);
                theorems.push(p.axiom(c).unwrap());
            }
            1..=6 => theorems.push(definition),
            // body = c = body, in which c is a helper
            _ => {
                let back = Rebuild::new(&mut p).sym(definition).unwrap();
                theorems.push(p.infer(Rule::Trans, &[back, definition]).unwrap());
            }
        }
    }
    let t = p.refl(bodies[0]).unwrap();
    theorems.push(t);
    let named = (0..1 + random.below(5)).map(|k| (theorems[random.below(theorems.len() as u32) as usize], format!("{seed}.{k}"))).collect();
    pruned(&p, &Outline { named, ..Outline::default() })
}

#[test]
fn libraries_that_differ_can_be_split() {
    let (mut fit, mut do_not, mut added, mut not_added) = (0, 0, 0, 0);
    for seed in 0..400 {
        let inputs: Vec<Input> = (0..4).map(|k| random_library(4 * seed + k)).collect();
        let m = merged(&inputs);
        for (weight, families) in [(0.0, false), (0.1, false), (0.1, true), (0.5, true)] {
            split(&m, &inputs, weight, families);
        }
        match one_file(&inputs[..2]) {
            Ok(_) => fit += 1,
            Err(_) => do_not += 1,
        }
        match add_to_base(&inputs[..3], &inputs[3]) {
            Ok(_) => added += 1,
            Err(_) => not_added += 1,
        }
    }
    assert!(fit > 100 && do_not > 20, "{fit} pairs fit into one file, {do_not} do not");
    assert!(added > 50 && not_added > 20, "{added} proofs fit to the base of others, {not_added} do not");
}

/// `c = body`, and with `helper` a theorem that uses it and does not say so.
fn defined(swap: bool, helper: bool, name: &str) -> Input {
    let mut p = Proof::new();
    let [c, x, y] = ["c", "x", "y"].map(|s| {
        let n = p.name(s);
        p.var(n, p.bool_ty)
    });
    let f = p.abs(x, x);
    let g = p.eq(x, y);
    let g = p.abs(y, g);
    let g = p.abs(x, g);
    let body = if swap { p.eq(g, g) } else { p.eq(f, f) };
    let eq = p.eq(c, body);
    let mut i = p.define(eq).unwrap();
    if helper {
        let back = Rebuild::new(&mut p).sym(i).unwrap();
        i = p.infer(Rule::Trans, &[back, i]).unwrap();
    }
    pruned(&p, &Outline { named: vec![(i, name.into())], ..Default::default() })
}

#[test]
fn a_name_can_stand_for_one_thing_in_a_file() {
    // both theorems mention c: no single file, but two deltas
    let inputs = [defined(false, false, "A"), defined(true, false, "B")];
    let e = one_file(&inputs).err().unwrap();
    assert!(e.to_string().contains("mention c, which is defined in different ways"), "{e}");
    split(&merged(&inputs), &inputs, 0.0, false);
    let e = add_to_base(&inputs[..1], &inputs[1]).err().unwrap();
    assert!(e.to_string().contains("mention c, which the base defines in another way"), "{e}");
    // one of them only uses its c, which gets another name
    let inputs = [defined(false, true, "A"), defined(true, false, "B")];
    one_file(&inputs).unwrap();
    split(&merged(&inputs), &inputs, 0.0, false);
    // in the file of a family it can have the old name
    let all = [(false, "A"), (false, "B"), (true, "C"), (true, "D")].map(|(swap, name)| defined(swap, false, name));
    let (_, deltas) = split(&merged(&all), &all, 0.1, true);
    assert_eq!(deltas, [0; 4]);
    // the base has what no input says, too
    let all = [(false, true, "A"), (false, true, "B"), (true, false, "C")].map(|(swap, helper, name)| defined(swap, helper, name));
    let (_, deltas) = split(&merged(&all), &all, 0.0, false);
    assert!(deltas[..2] == [0, 0] && deltas[2] > 0, "{deltas:?}");
}

/// Pruning leaves each trace a part of its library, so two traces often have
/// definitions between those of the other one.
#[test]
fn the_order_of_definitions_stays() {
    let make = |names: &[&str], theorem: &str| {
        let mut p = Proof::new();
        let x = p.name("x");
        let x = p.var(x, p.bool_ty);
        let f = p.abs(x, x);
        let define = |p: &mut Proof, name: &&str| {
            let (c, ty) = (p.name(name), p.type_of(f));
            let c = p.var(c, ty);
            let eq = p.eq(c, f);
            p.define(eq).unwrap()
        };
        let definitions: Vec<_> = names.iter().map(|n| define(&mut p, n)).collect();
        // one theorem that mentions all of them
        let th = definitions.into_iter().reduce(|a, b| p.deduct(a, b).unwrap()).unwrap();
        let o = Outline { named: vec![(th, theorem.into())], ..Default::default() };
        let s = State::new(&p, &o).unwrap();
        (s.proof, s.outline)
    };
    let inputs = [make(&["a", "d"], "A"), make(&["b", "d"], "B"), make(&["a", "c", "d"], "C")];
    one_file(&inputs).unwrap();
    for (weight, families) in [(0.0, false), (0.3, false), (0.1, true)] {
        split(&merged(&inputs), &inputs, weight, families);
    }
    let inputs = [make(&["a", "d"], "A"), make(&["d", "a"], "D")];
    // the definitions themselves as theorems, by the names of the constants
    let named = inputs.each_ref().map(|(p, _)| {
        let definitions = (0..p.len()).filter(|&i| p.rule(i) == Rule::Define);
        definitions.map(|i| (i, p.name_str(p.arg(i, 1)).to_owned())).collect::<Vec<_>>()
    });
    assert_ne!(meaning(&inputs[0].0, &named[0]), meaning(&inputs[1].0, &named[1]));
    assert_eq!(meaning_in_any_order(&inputs[0].0, &named[0]), meaning_in_any_order(&inputs[1].0, &named[1]));
    let e = one_file(&inputs).err().unwrap();
    assert!(e.to_string().contains("different orders"), "{e}");
}

#[test]
fn helpers_do_not_change_the_meaning() {
    let (a, b) = (defined(false, true, "A"), defined(false, false, "A"));
    assert_ne!(theory(&a.0, &[]), theory(&Proof::new(), &[]));
    assert_eq!(meaning(&a.0, &[]), meaning(&Proof::new(), &[]));
    assert_ne!(meaning(&b.0, &b.1.named), meaning(&Proof::new(), &[]));
}

/// An output with an axiom that an input lacks is noticed, whether a proof
/// needs the axiom or not.
#[test]
fn axioms_of_an_output_are_compared() {
    let trace = |lines: &str| read(format!("HOLTrace 1 noclaims\nb0 bool\nd0 p\nd0 q\n{lines}").as_bytes()).unwrap();
    // |- p from the axiom p, and from the axioms p and q
    let (with, more) = ("X0\n/0 T\n", "X0\nX1\nZ1 0\nP2 1\n/3 T\n");
    let (one, idle) = (trace(with), trace("X0\nX1\n/0 T\n"));
    let what = meaning(&one.0, &one.1.named);
    assert_eq!(difference_for(&one.0, &one.1.named, &what), None);
    assert_eq!(further_axiom(&one.0, std::slice::from_ref(&what)), None);
    let both = trace(more);
    assert!(difference_for(&both.0, &both.1.named, &what).unwrap().contains("needs the axiom q"));
    // no theorem needs q
    assert_eq!(difference_for(&idle.0, &idle.1.named, &what), None);
    assert_eq!(further_axiom(&idle.0, &[what]), Some("q".into()));
    // the other way round, the input may have an axiom that it does not need
    let what = meaning(&idle.0, &idle.1.named);
    assert_eq!(difference_for(&both.0, &both.1.named, &what), None);
}
