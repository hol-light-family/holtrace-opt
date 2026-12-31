//! Derivation classes and their most general theorems.
//!
//! Two theorems are in one class if their derivations have the same rules in
//! the same places, where INST is skipped and terms are ignored, and if the
//! facts of [`Rules::distinguish`] agree. Example: `x + 0 = x` instantiated
//! twice and rewritten inside `f _` gives `f (a + 0) = f a` and
//! `f (b * c + 0) = f (b * c)`; both are in the class with the general
//! theorem `?0 (?1 + 0) = ?0 ?1`.
//!
//! Every class has ONE most general theorem, found by unification of the
//! premises ([`Rules`]), and every member is an instance of it. The values
//! of the metavariables are stored for every theorem.
//!
//! Not every derivation is worth this. A derivation that occurs once is a
//! *concrete* class of its own, with exactly its theorem. Definitions, axioms
//! and statements that are too large are concrete too.
//!
//! Cost: linear in the proof, plus the sizes of the general statements.
//! Those are limited to a small size, except that a budget proportional to
//! the length of the proof is spent on larger ones.
//!
//! Classes are found by a 64-bit hash of their key. A collision (chance
//! below 1 in 10^4 for 10^7 classes) gives a wrong instance somewhere, which
//! the kernel then refuses; the pass fails and the proof stays as it is.

use super::cost::SlotSet;
use super::rules::*;
use super::tools::*;
use super::unify::*;
use inspect::util::{chain, Bits, FastMap, NONE};
use inspect::{Proof, Rule, Thm, Tm};

pub type ClassId = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    /// has a most general theorem over metavariables
    Schematic,
    /// one theorem; its free variables can be used as metavariables
    Concrete,
    /// one theorem, too large to instantiate
    Opaque,
}

#[derive(Clone, Copy, Debug)]
pub struct Class {
    pub rule: Rule,
    pub state: State,
    /// the first theorem of the class
    pub example: Thm,
    /// conclusion of the most general theorem; NONE: not computed
    pub general: Tm,
    /// The rest of the most general theorem, a place in `Classes::generals`.
    /// Most classes have none, and there can be one for each theorem.
    rest: u32,
}

/// What only classes with a general theorem have.
#[derive(Clone, Copy, Default)]
struct General {
    /// classes of the premises, for schematic classes
    premises: [ClassId; 2],
    hyps: Slice,
    vars: Slice,
    /// where the metavariables come from, see [`Classes::origins`]
    origins: u32,
    /// see [`Classes::patterns`]
    patterns: [Slice; 2],
    /// at least the number of different subterms with variables in the
    /// general theorem
    size: u32,
}

/// Limits of the analysis. They bound its cost, not its correctness.
#[derive(Clone, Debug)]
pub struct Limits {
    /// metavariables of a general theorem, at most [`SlotSet::MAX`]
    pub vars: usize,
    /// size of the surroundings of a bound variable in ABS and BETA
    pub shape: u32,
    /// distinct subterms of a general statement
    pub statement: u64,
    /// the same, while the budget for large statements lasts
    pub large_statement: u64,
    /// compute the patterns of rules with two premises?
    pub patterns: bool,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { vars: 60, shape: 400, statement: 4000, large_statement: 64000, patterns: false }
    }
}

pub struct Classes {
    list: Vec<Class>,
    /// the first one is empty
    generals: Vec<General>,
    of: Vec<ClassId>,
    values_of: Vec<Slice>,
    values: Arena,
    hyps: Arena,
    vars: Arena,
    origins: Vec<Origin>,
    patterns: Arena,
    /// nameless conclusions of all theorems
    concls: Vec<Tm>,
    pub limits: Limits,
    walk: Walk,
}

/// Which derivations get a most general theorem.
pub enum Select<'a> {
    /// all of them
    All,
    /// those that occur at least twice, and the given ones
    Repeated(Option<&'a Bits>),
}

impl Classes {
    // ---- reading ----

    /// The number of class ids; id 0 is not used.
    pub fn count(&self) -> u32 {
        self.list.len() as u32
    }
    #[inline]
    pub fn class(&self, c: ClassId) -> &Class {
        &self.list[c as usize]
    }
    /// The number of theorems that were classified.
    pub fn theorems(&self) -> Thm {
        self.of.len() as Thm
    }
    #[inline]
    fn rest(&self, c: ClassId) -> &General {
        &self.generals[self.class(c).rest as usize]
    }
    /// The classes of the premises, for schematic classes; else 0.
    pub fn premises(&self, c: ClassId) -> [ClassId; 2] {
        self.rest(c).premises
    }
    /// The class of a theorem.
    #[inline]
    pub fn of(&self, i: Thm) -> ClassId {
        self.of[i as usize]
    }
    #[inline]
    pub fn is_schematic(&self, c: ClassId) -> bool {
        self.class(c).state == State::Schematic
    }
    #[inline]
    pub fn has_general(&self, c: ClassId) -> bool {
        self.class(c).general != NONE
    }
    /// The metavariables of the general theorem.
    #[inline]
    pub fn vars(&self, c: ClassId) -> &[Tm] {
        self.vars.get(self.rest(c).vars)
    }
    /// The hypotheses of the general theorem.
    #[inline]
    pub fn hyps(&self, c: ClassId) -> &[Tm] {
        self.hyps.get(self.rest(c).hyps)
    }
    /// For schematic classes: the values of the first or second premise's
    /// metavariables, as terms over the metavariables of the class. For ABS
    /// `#0` is the bound variable in them.
    pub fn patterns(&self, c: ClassId, premise: usize) -> &[Tm] {
        self.patterns.get(self.rest(c).patterns[premise])
    }
    /// For classes of rules with two premises.
    pub fn origins(&self, c: ClassId) -> &[Origin] {
        let k = self.rest(c);
        &self.origins[k.origins as usize..][..k.vars.len()]
    }
    /// The values of its class's metavariables that give theorem `i`.
    /// Only if the class has a general theorem.
    #[inline]
    pub fn values(&self, i: Thm) -> &[Tm] {
        self.values.get(self.values_of[i as usize])
    }
    /// The nameless conclusion of a theorem of the proof.
    #[inline]
    pub fn concl(&self, i: Thm) -> Tm {
        self.concls[i as usize]
    }
    /// The general theorem of a schematic class, the theorem itself for
    /// another: conclusion and hypotheses.
    pub fn statement<'a>(&'a self, p: &'a Proof, c: ClassId) -> (Tm, &'a [Tm]) {
        let k = self.class(c);
        match k.state {
            State::Schematic => (k.general, self.hyps(c)),
            _ => (self.concl(k.example), p.hyps(p.hyps_id(k.example))),
        }
    }
    pub fn premise(&self, i: Thm) -> Premise<'_> {
        let c = self.of(i);
        Premise { general: self.class(c).general, hyps: self.hyps(c), vars: self.vars(c), values: self.values(i), concl: self.concl(i) }
    }

    /// The number of theorems in each class, and which metavariables do not
    /// have the same value in all of them.
    pub fn variation(&self) -> (Vec<u32>, Vec<SlotSet>) {
        let n = self.count() as usize;
        let (mut members, mut varying, mut first) = (vec![0u32; n], vec![SlotSet::default(); n], vec![NONE; n]);
        for i in 0..self.theorems() {
            let c = self.of(i) as usize;
            members[c] += 1;
            if first[c] == NONE {
                first[c] = i;
            }
            let (a, b) = (self.values(first[c]), self.values(i));
            for (j, _) in a.iter().zip(b).enumerate().filter(|(_, (x, y))| x != y) {
                varying[c].add(j);
            }
        }
        (members, varying)
    }

    // ---- building ----

    /// Classifies all theorems of `p`. `uses[i]` counts how often theorem i
    /// is used, named theorems at least twice.
    pub fn build(p: &mut Proof, rules: &mut Rules, uses: &[u32], select: Select, limits: Limits) -> Classes {
        let n = p.len() as usize;
        let nothing = Class { rule: Rule::Refl, state: State::Opaque, example: 0, general: NONE, rest: 0 };
        let concls = (0..n as Thm).map(|i| p.sequent(i).1).collect();
        let c = Classes {
            list: vec![nothing],
            generals: vec![General::default()],
            of: Vec::with_capacity(n),
            values_of: Vec::with_capacity(n),
            values: Arena::default(),
            hyps: Arena::default(),
            vars: Arena::default(),
            origins: vec![],
            patterns: Arena::default(),
            concls,
            limits,
            walk: Walk::default(),
        };
        let general = match select {
            Select::All => None,
            Select::Repeated(more) => Some(repeated(p, rules, more)),
        };
        let mut b = Builder {
            p,
            r: rules,
            c,
            uses,
            general,
            keys: FastMap::default(),
            lonely: Bits::new(n),
            large_budget: 100_000_000 + 64 * n as u64,
        };
        for i in 0..n as Thm {
            b.theorem(i);
        }
        b.c
    }

    /// Makes sure that the class has a general theorem; for a concrete one
    /// that is its theorem with free variables as metavariables. False if
    /// it is too large for that.
    pub fn ensure_general(&mut self, p: &mut Proof, r: &mut Rules, c: ClassId) -> bool {
        let k = self.list[c as usize];
        if k.general != NONE || k.state == State::Opaque {
            return k.general != NONE;
        }
        let i = k.example;
        let (concl, hyps) = (self.concl(i), p.hyps(p.hyps_id(i)).to_vec());
        let mut free = vec![];
        let mut budget = 10 * self.limits.statement as usize;
        self.walk.start();
        let small = std::iter::once(&concl)
            .chain(&hyps)
            .all(|&x| free.len() <= self.limits.vars && self.walk.free_vars_within(p, x, &mut free, &mut budget));
        if !small || free.len() > self.limits.vars {
            self.list[c as usize].state = State::Opaque;
            return false;
        }
        let vars: Vec<Tm> = free
            .iter()
            .enumerate()
            .map(|(j, &v)| {
                let ty = p.type_of(v);
                r.metas.var(p, j as u32, ty)
            })
            .collect();
        r.subst.start_with(p, &free, &vars);
        let general = r.subst.apply(p, concl);
        let hyps = r.subst.apply_set(p, &hyps);
        self.values_of[i as usize] = self.values.add(&free);
        let size = (10 * self.limits.statement as usize - budget) as u32;
        let rest = General { hyps: self.hyps.add(&hyps), vars: self.vars.add(&vars), size, ..General::default() };
        let k = &mut self.list[c as usize];
        (k.general, k.rest) = (general, self.generals.len() as u32);
        self.generals.push(rest);
        true
    }
}

/// How often each theorem is used. Named theorems count as used twice more,
/// because their statements have to stay.
pub fn use_counts(p: &Proof, o: &crate::outline::Outline) -> Vec<u32> {
    let mut uses = vec![0; p.len() as usize];
    for i in 0..p.len() {
        for &j in o.premises(p, i) {
            uses[j as usize] += 1;
        }
    }
    for (i, _) in &o.named {
        uses[*i as usize] += 2;
    }
    uses
}

/// The theorems whose derivation occurs at least twice when INST is skipped
/// and terms are erased, and those in `more`.
fn repeated(p: &mut Proof, r: &mut Rules, more: Option<&Bits>) -> Bits {
    let hashes = skeletons(p, r);
    let mut count: FastMap<u64, u32> = FastMap::default();
    for i in 0..p.len() {
        if p.rule(i) != Rule::Inst {
            *count.entry(hashes[i as usize]).or_default() += 1;
        }
    }
    let mut b = Bits::new(p.len() as usize);
    for i in 0..p.len() {
        if count.get(&hashes[i as usize]).is_some_and(|&n| n >= 2) || more.is_some_and(|m| m.get(i)) {
            b.set(i);
        }
    }
    b
}

/// A hash of each derivation with INST skipped and terms erased.
pub fn skeletons(p: &mut Proof, r: &mut Rules) -> Vec<u64> {
    let mut hashes: Vec<u64> = Vec::with_capacity(p.len() as usize);
    for i in 0..p.len() {
        let rule = p.rule(i);
        let start = 1000 + rule as u64;
        let h = |j: usize| hashes[p.premises(i)[j] as usize];
        let v = match rule {
            Rule::Inst => h(0),
            Rule::Refl => chain(start, p.type_of(p.arg(i, 0)) as u64),
            Rule::Assume => start,
            Rule::Beta => {
                let t = p.arg(i, 0);
                let t = p.alpha(t);
                let (ty, body, _) = dest_redex(p, t);
                r.beta_key(p, ty, body, u32::MAX).unwrap_or(start)
            }
            Rule::InstType => p.type_args(i).iter().fold(chain(start, h(0)), |v, &y| chain(v, y as u64)),
            Rule::Abs => chain(chain(start, p.type_of(p.arg(i, 0)) as u64), h(0)),
            Rule::Comb | Rule::EqMp | Rule::Trans | Rule::Deduct => chain(chain(start, h(0)), h(1)),
            Rule::Axiom | Rule::Define | Rule::TypeDef | Rule::TypeDefRep | Rule::Given => chain(start, i as u64),
        };
        hashes.push(v);
    }
    hashes
}

struct Builder<'a> {
    p: &'a mut Proof,
    r: &'a mut Rules,
    c: Classes,
    uses: &'a [u32],
    /// theorems that get a schematic class; None: all
    general: Option<Bits>,
    keys: FastMap<u64, ClassId>,
    /// theorems that stand for a concrete one that is used only here. A step
    /// on them cannot repeat, so it is concrete as well.
    lonely: Bits,
    /// steps left for general statements above the normal size
    large_budget: u64,
}

/// Why a theorem gets a concrete class.
enum NoClass {
    Concrete,
    Opaque,
}

impl Builder<'_> {
    fn theorem(&mut self, i: Thm) {
        self.c.values_of.push(Slice::default());
        if self.p.rule(i) == Rule::Inst {
            return self.inst(i);
        }
        match self.classify(i) {
            Ok(c) => self.c.of.push(c),
            Err(why) => {
                self.concrete(i, matches!(why, NoClass::Opaque));
            }
        }
    }

    fn concrete(&mut self, i: Thm, opaque: bool) {
        let state = if opaque { State::Opaque } else { State::Concrete };
        self.c.of.push(self.c.count());
        self.c.list.push(Class { rule: self.p.rule(i), state, example: i, ..self.c.list[0] });
        if self.uses[i as usize] == 1 {
            self.lonely.set(i);
        }
    }

    /// INST stays in the class of its premise, with other values.
    fn inst(&mut self, i: Thm) {
        let a = self.p.premises(i)[0];
        let c = self.c.of(a);
        if !self.c.ensure_general(self.p, self.r, c) {
            return self.concrete(i, true);
        }
        self.c.of.push(c);
        if self.lonely.get(a) && self.uses[i as usize] == 1 {
            self.lonely.set(i);
        }
        self.r.subst.start();
        for (v, x) in self.p.pairs(i) {
            let x = self.p.alpha(x);
            self.r.subst.add(self.p, v, x);
        }
        let old = self.c.values_of[a as usize];
        let new: Vec<Tm> = self.c.values.get(old).iter().map(|&x| self.r.subst.apply(self.p, x)).collect();
        self.c.values_of[i as usize] = if self.c.values.get(old) == new { old } else { self.c.values.add(&new) };
    }

    /// The schematic class of a theorem, a new one if needed.
    fn classify(&mut self, i: Thm) -> Result<ClassId, NoClass> {
        let rule = self.p.rule(i);
        if rule.is_fixed() || self.general.as_ref().is_some_and(|g| !g.get(i)) {
            return Err(NoClass::Concrete);
        }
        let (n, prem) = premises(self.p, i);
        if prem[..n].iter().any(|&j| self.lonely.get(j)) {
            return Err(NoClass::Concrete);
        }
        for &j in &prem[..n] {
            let c = self.c.of(j);
            if !self.c.ensure_general(self.p, self.r, c) {
                return Err(NoClass::Concrete);
            }
        }
        let key = self.key(i, rule, prem).ok_or(NoClass::Concrete)?;
        let c = match self.keys.get(&key) {
            Some(&c) => c,
            None => {
                let c = self.new_class(i, rule, prem)?;
                self.keys.insert(key, c);
                c
            }
        };
        self.values(i, c, rule, prem);
        Ok(c)
    }

    fn key(&mut self, i: Thm, rule: Rule, prem: [Thm; 2]) -> Option<u64> {
        let start = rule as u64;
        let class = |j: usize| self.c.of(prem[j]) as u64;
        Some(match rule {
            Rule::Assume => start,
            Rule::Refl => chain(start, self.p.type_of(self.p.arg(i, 0)) as u64),
            Rule::Beta => {
                let (ty, body, _) = self.redex(i);
                self.r.beta_key(self.p, ty, body, self.c.limits.shape)?
            }
            Rule::InstType => self.p.type_args(i).iter().fold(chain(start, class(0)), |h, &y| chain(h, y as u64)),
            Rule::Abs => {
                let v = self.p.arg(i, 0);
                let h = chain(chain(start, class(0)), self.p.type_of(v) as u64);
                self.r.abs_key(self.p, v, &self.c.premise(prem[0]), self.c.limits.shape, h)?
            }
            _ => {
                let h = chain(chain(start, class(0)), class(1));
                self.r.distinguish(self.p, rule, &self.c.premise(prem[0]), &self.c.premise(prem[1]), h)
            }
        })
    }

    fn redex(&mut self, i: Thm) -> (inspect::Ty, Tm, Tm) {
        let t = self.p.arg(i, 0);
        let t = self.p.alpha(t);
        dest_redex(self.p, t)
    }

    fn new_class(&mut self, i: Thm, rule: Rule, prem: [Thm; 2]) -> Result<ClassId, NoClass> {
        let m = self.r.metas;
        let mut patterns = [Slice::default(); 2];
        let mut size = None;
        let c = match rule {
            Rule::Assume => {
                let ty = self.p.bool_ty;
                let v = m.var(self.p, 0, ty);
                Conclusion { general: v, hyps: vec![v], vars: vec![v], origins: vec![] }
            }
            Rule::Refl => {
                let ty = self.p.type_of(self.p.arg(i, 0));
                let v = m.var(self.p, 0, ty);
                Conclusion { general: self.p.eq(v, v), hyps: vec![], vars: vec![v], origins: vec![] }
            }
            Rule::Beta => {
                let t = self.p.arg(i, 0);
                let t = self.p.alpha(t);
                self.r.beta(self.p, t)
            }
            Rule::InstType => {
                let a = self.c.premise(prem[0]);
                let th = self.p.pairs(i);
                let mut on_types = |x: &Tm| self.p.subst_types_nameless(&th, *x);
                let mut hyps: Vec<Tm> = a.hyps.iter().map(&mut on_types).collect();
                sort_set(&mut hyps);
                Conclusion { general: on_types(&a.general), hyps, vars: a.vars.iter().map(on_types).collect(), origins: vec![] }
            }
            Rule::Abs => {
                let v = self.p.arg(i, 0);
                let (c, terms) = self.r.abs(self.p, v, &self.c.premise(prem[0])).ok_or(NoClass::Concrete)?;
                if c.vars.len() <= self.c.limits.vars {
                    patterns[0] = self.c.patterns.add(&terms);
                }
                c
            }
            _ => {
                let (a, b) = (self.c.premise(prem[0]), self.c.premise(prem[1]));
                let sides = self.r.unify(self.p, rule, &a, &b).map_err(|_| NoClass::Concrete)?;
                let normal = self.c.limits.statement;
                let budget = if self.large_budget > 0 { normal.max(self.c.limits.large_statement) } else { normal };
                let c = self.r.conclude(self.p, rule, sides, &a, &b, budget).map_err(|_| NoClass::Opaque)?;
                // the exact size is needed only if it could be too large
                let mut at_most = prem.iter().map(|&j| self.c.rest(self.c.of(j)).size as u64).sum::<u64>() + 4;
                if at_most > normal {
                    at_most = self.size(&c, budget);
                    if at_most > normal {
                        self.large_budget = self.large_budget.saturating_sub(at_most);
                    }
                    if at_most > budget {
                        return Err(NoClass::Opaque);
                    }
                }
                size = Some(at_most);
                if self.c.limits.patterns && c.vars.len() <= self.c.limits.vars {
                    let (a, b) = (self.c.premise(prem[0]), self.c.premise(prem[1]));
                    patterns = self.r.patterns(self.p, &a, &b).map(|x| self.c.patterns.add(&x));
                }
                c
            }
        };
        if c.vars.len() > self.c.limits.vars {
            return Err(NoClass::Concrete);
        }
        let size = size.unwrap_or_else(|| self.size(&c, u32::MAX as u64 - 1));
        let premises = prem.map(|j| if j == NONE { 0 } else { self.c.of(j) });
        self.c.list.push(Class { rule, state: State::Schematic, example: i, general: c.general, rest: self.c.generals.len() as u32 });
        self.c.generals.push(General {
            premises,
            hyps: self.c.hyps.add(&c.hyps),
            vars: self.c.vars.add(&c.vars),
            origins: self.c.origins.len() as u32,
            patterns,
            size: size as u32,
        });
        self.c.origins.extend_from_slice(&c.origins);
        Ok(self.c.count() - 1)
    }

    /// Counts the subterms with variables up to `limit`.
    fn size(&mut self, c: &Conclusion, limit: u64) -> u64 {
        self.c.walk.count_open(self.p, std::iter::once(c.general).chain(c.hyps.iter().copied()), limit)
    }

    /// Stores the values of the metavariables of class `c` for theorem `i`.
    fn values(&mut self, i: Thm, c: ClassId, rule: Rule, prem: [Thm; 2]) {
        let mut out = vec![];
        match rule {
            Rule::Assume | Rule::Refl => {
                let t = self.p.arg(i, 0);
                out.push(self.p.alpha(t));
            }
            Rule::Beta => {
                let t = self.p.arg(i, 0);
                let t = self.p.alpha(t);
                self.r.beta_values(self.p, t, &mut out);
            }
            Rule::InstType => {
                let th = self.p.pairs(i);
                out.extend(self.c.values(prem[0]).iter().map(|&x| self.p.subst_types_nameless(&th, x)));
            }
            Rule::Abs => {
                let v = self.p.arg(i, 0);
                self.r.abs_values(self.p, v, self.c.values(prem[0]), &mut out);
            }
            _ => {
                let (a, b) = (self.c.premise(prem[0]), self.c.premise(prem[1]));
                out.extend(self.c.origins(c).iter().map(|&o| value_of(self.p, o, &a, &b)));
            }
        }
        debug_assert_eq!(out.len(), self.c.vars(c).len());
        // a step often leaves the metavariables of a premise as they are
        let same = |j: &Thm| *j != NONE && self.c.values(*j).starts_with(&out);
        self.c.values_of[i as usize] = match prem.iter().find(|j| same(j)) {
            Some(&j) => self.c.values_of[j as usize].first(out.len()),
            None => self.c.values.add(&out),
        };
    }
}

/// The premises of an inference, without the premise of a type definition.
pub fn premises(p: &Proof, i: Thm) -> (usize, [Thm; 2]) {
    match *p.premises(i) {
        [a] => (1, [a, NONE]),
        [a, b] => (2, [a, b]),
        _ => (0, [NONE; 2]),
    }
}
