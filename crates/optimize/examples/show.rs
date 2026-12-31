//! Prints a short trace so that people can read it, one line for each inference:
//!
//! ```text
//! cargo run --release --example show FILE.50
//! ```
//!
//! Numbers are those of earlier lines. An axiom or a definition has its
//! statement only.

use inspect::{Proof, Rule, Term, Thm, Tm};
use std::io::Write;

fn main() {
    let fail = |why: String| {
        eprintln!("{why}");
        std::process::exit(2)
    };
    let Some(file) = std::env::args().nth(1) else { return fail("usage: show FILE.50".into()) };
    match std::fs::read(&file).map_err(|e| e.to_string()).and_then(|text| show(&text)) {
        // an error only means that nobody reads on, as after `| head`
        Ok(lines) => drop(std::io::stdout().write_all(lines.as_bytes())),
        Err(e) => fail(format!("{file}: {e}")),
    }
}

/// One line for each inference of a trace.
pub fn show(trace: &[u8]) -> Result<String, String> {
    let (p, o) = optimize::trace::read::read(trace).map_err(|e| e.to_string())?;
    let mut lines = String::new();
    for i in 0..p.len() {
        let names = o.named.iter().filter(|x| x.0 == i).map(|x| format!("   {}", x.1)).collect::<String>();
        lines += &format!("{:>4}  {:<28} {}{names}\n", i, step(&p, i), theorem(&p, i));
    }
    Ok(lines)
}

/// The rule with its arguments, except for those that the theorem shows.
fn step(p: &Proof, i: Thm) -> String {
    let name = match p.rule(i) {
        Rule::Refl => "REFL",
        Rule::Trans => "TRANS",
        Rule::Comb => "MK_COMB",
        Rule::Abs => "ABS",
        Rule::Beta => "BETA",
        Rule::Assume => "ASSUME",
        Rule::EqMp => "EQ_MP",
        Rule::Deduct => "DEDUCT_ANTISYM_RULE",
        Rule::Inst => "INST",
        Rule::InstType => "INST_TYPE",
        Rule::Axiom => "axiom",
        Rule::Define => "definition",
        _ => "type definition",
    };
    let mut s = name.to_string();
    if !p.rule(i).is_definition() {
        p.premises(i).iter().for_each(|j| s += &format!(" {j}"));
    }
    if p.rule(i) == Rule::Inst {
        let pairs = p.term_args(i).chunks_exact(2).map(|x| format!("{} := {}", term(p, x[0], 0), term(p, x[1], 0)));
        s += &format!(" [{}]", pairs.collect::<Vec<_>>().join(", "));
    }
    if p.rule(i) == Rule::InstType {
        let pairs = p.type_args(i).chunks_exact(2).map(|x| format!("{} := {}", p.show_type(x[0]), p.show_type(x[1])));
        s += &format!(" [{}]", pairs.collect::<Vec<_>>().join(", "));
    }
    s
}

fn theorem(p: &Proof, i: Thm) -> String {
    let hyps: Vec<_> = p.hyps(p.hyps_id(i)).iter().map(|&t| term(p, p.known_named(t).unwrap_or(t), 0)).collect();
    let space = if hyps.is_empty() { "" } else { " " };
    format!("{}{space}|- {}", hyps.join(", "), term(p, p.concl(i), 0))
}

/// The precedence of infix operators in HOL Light, and that of an application.
const INFIX: [(&str, u8); 11] =
    [("==>", 4), ("\\/", 6), ("/\\", 8), ("=", 12), ("<=", 12), ("<", 12), (",", 14), ("+", 16), ("-", 18), ("*", 20), ("EXP", 24)];
const APPLY: u8 = 30;

/// A term as HOL Light writes it, in parentheses if it binds weaker than
/// `outer`.
fn term(p: &Proof, t: Tm, outer: u8) -> String {
    let name = |t| match p.term(t) {
        Term::Const { name, .. } => p.name_str(name),
        _ => "",
    };
    let (s, binds) = match p.term(t) {
        Term::Var { name, .. } => (p.name_str(name).to_string(), APPLY + 1),
        Term::Const { .. } if name(t) == "_0" => ("0".into(), APPLY + 1),
        Term::Const { .. } => {
            let s = name(t);
            let symbol = INFIX.iter().any(|x| x.0 == s) || matches!(s, "!" | "?" | "~");
            (if symbol { format!("({s})") } else { s.into() }, APPLY + 1)
        }
        Term::Abs { var, body } => (format!("\\{}. {}", term(p, var, APPLY + 1), term(p, body, 0)), 0),
        Term::App { fun, arg } => match (p.term(fun), p.term(arg)) {
            (_, Term::Abs { var, body }) if matches!(name(fun), "!" | "?") => {
                (format!("{}{}. {}", name(fun), term(p, var, APPLY + 1), term(p, body, 0)), 0)
            }
            (Term::App { fun: op, arg: l }, _) if INFIX.iter().any(|x| x.0 == name(op)) => {
                let binds = INFIX.iter().find(|x| x.0 == name(op)).map_or(0, |x| x.1);
                // equations between propositions are easier to read in parentheses
                let right = if name(op) == "=" { binds + 1 } else { binds };
                (format!("{} {} {}", term(p, l, binds + 1), name(op), term(p, arg, right)), binds)
            }
            _ if name(fun) == "NUMERAL" => {
                (numeral(p, arg).map_or_else(|| format!("NUMERAL {}", term(p, arg, APPLY + 1)), |n| n.to_string()), APPLY)
            }
            _ if name(fun) == "~" => (format!("~{}", term(p, arg, APPLY + 1)), APPLY),
            _ => (format!("{} {}", term(p, fun, APPLY), term(p, arg, APPLY + 1)), APPLY),
        },
        _ => ("_".into(), APPLY + 1),
    };
    if binds < outer {
        format!("({s})")
    } else {
        s
    }
}

/// The value of a term made of BIT0, BIT1 and _0.
fn numeral(p: &Proof, t: Tm) -> Option<u64> {
    match p.term(t) {
        Term::Const { name, .. } if p.name_str(name) == "_0" => Some(0),
        Term::App { fun, arg } => {
            let Term::Const { name, .. } = p.term(fun) else { return None };
            let bit = match p.name_str(name) {
                "BIT0" => 0,
                "BIT1" => 1,
                _ => return None,
            };
            numeral(p, arg)?.checked_mul(2)?.checked_add(bit)
        }
        _ => None,
    }
}
