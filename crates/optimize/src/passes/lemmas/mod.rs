//! Finds lemmas: a proof repeats the same derivations with other terms, and
//! each needs to be done only once, in general form.
//!
//! The steps, one module each:
//! 1. [`classes`]: sort all theorems by the shape of their derivation, and
//!    compute the most general theorem of each shape ([`rules`], [`unify`]).
//! 2. [`cover`]: find shapes whose theorem follows from that of another shape
//!    ([`index`]); [`once`] does this also for derivations that occur once.
//! 3. [`extract`]: decide by a cost estimate ([`cost`], [`prices`]) which general
//!    theorems become lemmas and at which generality ([`generalise`]), and
//!    how their instances are made ([`tree`]).
//! 4. [`plan`]: run the inferences.
//!
//! Why it is sound: every step is an inference of the kernel. If the analysis
//! were wrong, a rule would fail and the pass would give up.

pub mod classes;
pub mod cost;
pub mod cover;
pub mod extract;
pub mod generalise;
pub mod index;
pub mod occurrences;
pub mod once;
pub mod plan;
pub mod prices;
pub mod rules;
pub mod tools;
pub mod tree;
pub mod unify;

use crate::outline::Outline;
use crate::pass::{Context, OptionSpec, Pass, Value};
use classes::{use_counts, Classes, Limits, Select};
use cost::Weights;
use cover::{CoverOptions, Covers};
use extract::Extraction;
use inspect::{Proof, Result, Thm};
use rules::Rules;

pub struct Lemmas;

const OPTIONS: &[OptionSpec] = &[
    OptionSpec { name: "rounds", default: Value::Int(3), about: "plans to make; the cheapest is carried out" },
    OptionSpec {
        name: "once",
        default: Value::Int(3),
        about: "derivations that occur once also become lemmas, or use one, if they have at least this many lines (0: no); doubles the time",
    },
    OptionSpec {
        name: "worth",
        default: Value::Float(200.0),
        about: "with `once`: a derivation that occurs once becomes a lemma if that saves this many times its lines, or a tenth of this and over 1000 lines; lower values give fewer inferences and more bytes",
    },
    OptionSpec {
        name: "tree",
        default: Value::Float(0.001),
        about: "price in bytes of each tree node that INST visits; higher values give a faster replay and longer proofs",
    },
];

impl Pass for Lemmas {
    fn name(&self) -> &'static str {
        "lemmas"
    }
    fn about(&self) -> &'static str {
        "proves derivations that repeat with other terms once, as a lemma, and instantiates it; helps every proof, most of all unrolled loops and case distinctions"
    }
    fn options(&self) -> &'static [OptionSpec] {
        OPTIONS
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let limits = Limits::default();
        let weights = Weights { inference: cx.inference_weight, tree: cx.float("tree"), ..Weights::default() };
        let mut r = Rules::new(p);
        let uses = use_counts(p, o);
        let cover_options = CoverOptions { threads: cx.threads, ..CoverOptions::default() };
        let links = match cx.int("once") {
            n if n > 0 => Some(once::find_links(p, &mut r, &uses, n as u32, cx.float("worth"), &limits, &cover_options)),
            _ => None,
        };
        let mut classes =
            Classes::build(p, &mut r, &uses, Select::Repeated(links.as_ref().map(|l| &l.general)), Limits { patterns: true, ..limits });
        let mut covers = Covers::find(p, &mut r, &mut classes, &cover_options);
        if let Some(l) = links {
            let n = l.add_to(p, &mut r, &classes, &mut covers);
            cx.counts.add_many("theorems proved once that another one covers", n as u64);
        }
        let named: Vec<Thm> = o.named.iter().map(|x| x.0).collect();
        let mut x = Extraction::new(p, &mut r, &mut classes, &covers, &uses, weights);
        // the estimate leaves out BETA and INST_TYPE
        let walk_limit = 0.8 * cx.walk_limit as f64;
        let plan = x.best_plan(&named, cx.int("rounds").max(1) as usize, walk_limit, || cx.late());
        let new = x.carry_out_plan(plan, &named)?;
        let named = new.named.into_iter().zip(&o.named).map(|(i, (_, name))| (i, name.clone())).collect();
        Ok(Outline { named, typedef_premises: new.typedef_premises, order: Some(new.order), loose: o.loose })
    }
}

#[cfg(test)]
mod tests;
