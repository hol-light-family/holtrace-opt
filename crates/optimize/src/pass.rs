//! What a pass is, and the list of all passes.

use crate::outline::Outline;
use inspect::{Proof, Result};
use std::collections::BTreeMap;

/// A way to shorten proofs.
///
/// Contract:
/// - `p` is compact: every inference is needed, premises have smaller
///   numbers, and `o` names the theorems to keep.
/// - The pass appends inferences to `p` and returns an outline with the
///   same names in the same order. A named theorem may come out with other
///   bound names or fewer hypotheses; the caller repairs that.
/// - `Err` means "leave the proof as it was", and so does a panic. A pass
///   for which a proof has nothing to offer returns a copy of `o`.
/// - The result depends on the arguments only, not on `cx.threads`.
/// - Recursion over terms and proofs is fine: the stack is large.
pub trait Pass: Sync {
    /// Name in configuration files.
    fn name(&self) -> &'static str;
    /// What it does and what kind of proof it helps, in one or two lines.
    fn about(&self) -> &'static str;
    fn options(&self) -> &'static [OptionSpec] {
        &[]
    }
    /// The memory that the program needs at most while the pass runs, if what
    /// it has in use before counts 1. If there is less, the pipeline leaves
    /// out the pass. `reprove` took 2.8 for a proof of 31 million inferences,
    /// `cut` 2.7, and most others about 2.
    fn memory(&self) -> f64 {
        3.0
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline>;
}

/// The value of an option.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Float(f64),
}

/// An option of a pass with its default, which also fixes its type.
pub struct OptionSpec {
    pub name: &'static str,
    pub default: Value,
    pub about: &'static str,
}

/// What a pass gets to know besides the proof.
pub struct Context {
    /// threads that the pass may use
    pub threads: usize,
    /// stop early with what is done so far after this time
    pub deadline: Option<std::time::Instant>,
    /// price of an inference in bytes, for passes that weigh both
    pub inference_weight: f64,
    /// A result is refused if its substitutions walk more nodes of terms as
    /// trees, see `Size::walk`.
    pub walk_limit: u64,
    /// other versions of the proof, `from = ".."` in the configuration;
    /// they have their own numbers for terms and theorems
    pub sources: Vec<std::sync::Arc<crate::pipeline::State>>,
    /// how often each rewrite applied; shown in the report
    pub counts: Counts,
    values: BTreeMap<&'static str, Value>,
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Value::Bool(b) => write!(f, "{b}"),
            Value::Int(i) => write!(f, "{i}"),
            Value::Float(x) => write!(f, "{x:?}"),
        }
    }
}

impl Context {
    /// The defaults of the pass; options are changed with [`set`](Self::set).
    pub fn new(pass: &dyn Pass) -> Self {
        let values = pass.options().iter().map(|s| (s.name, s.default.clone())).collect();
        Context {
            threads: 1,
            deadline: None,
            inference_weight: 40.0,
            walk_limit: u64::MAX,
            counts: Counts::default(),
            sources: vec![],
            values,
        }
    }
    /// False if the pass has no such option or the type is wrong.
    pub fn set(&mut self, name: &str, value: Value) -> bool {
        match self.values.iter_mut().find(|v| *v.0 == name) {
            Some((_, v)) => {
                let value = match (&*v, value) {
                    (Value::Float(_), Value::Int(i)) => Value::Float(i as f64),
                    (_, x) => x,
                };
                let same = std::mem::discriminant(v) == std::mem::discriminant(&value);
                if same {
                    *v = value;
                }
                same
            }
            None => false,
        }
    }
    fn value(&self, name: &str) -> &Value {
        self.values.get(name).unwrap_or_else(|| panic!("the pass does not declare the option {name}"))
    }
    pub fn int(&self, name: &str) -> i64 {
        match self.value(name) {
            Value::Int(i) => *i,
            v => panic!("option {name} is {v:?}, not an integer"),
        }
    }
    pub fn float(&self, name: &str) -> f64 {
        match self.value(name) {
            Value::Float(x) => *x,
            v => panic!("option {name} is {v:?}, not a number"),
        }
    }
    pub fn late(&self) -> bool {
        self.deadline.is_some_and(|d| std::time::Instant::now() > d)
    }
}

/// Named counters.
#[derive(Default, Clone, Debug)]
pub struct Counts(pub BTreeMap<&'static str, u64>);

impl Counts {
    pub fn add(&mut self, what: &'static str) {
        *self.0.entry(what).or_default() += 1;
    }
    pub fn add_many(&mut self, what: &'static str, n: u64) {
        *self.0.entry(what).or_default() += n;
    }
    pub fn merge(&mut self, other: &Counts) {
        for (&k, &n) in &other.0 {
            self.add_many(k, n);
        }
    }
}

/// All passes, in the order in which the presets use them. Add yours here.
pub const PASSES: &[&dyn Pass] = &[
    &crate::passes::tidy::Tidy,
    &crate::passes::trivial::Trivial,
    &crate::passes::reprove::REPROVE,
    &crate::passes::reprove::SUMS,
    &crate::passes::reprove::CONGRUENCE,
    &crate::passes::reprove::TRANSFORMS,
    &crate::passes::reprove::LINEAR,
    &crate::passes::reprove::BITS,
    &crate::passes::reprove::BARE_NUMERALS,
    &crate::passes::detours::Detours,
    &crate::passes::sink::Sink,
    &crate::passes::orient::Orient,
    &crate::passes::share::Share,
    &crate::passes::cut::Cut,
    &crate::passes::lemmas::Lemmas,
    &crate::passes::beta::Beta,
    &crate::passes::truth::Truth,
    &crate::passes::lift::Lift,
    &crate::passes::rename::Rename,
    &crate::passes::pick::Pick,
    &crate::passes::binders::Binders,
    &crate::passes::group::Group,
    &crate::passes::patterns::Patterns,
];

#[cfg(not(test))]
const FAKES: &[&dyn Pass] = &[];
#[cfg(test)]
use crate::pipeline_tests::FAKES;

pub fn find(name: &str) -> Option<&'static dyn Pass> {
    PASSES.iter().chain(FAKES).copied().find(|p| p.name() == name)
}
