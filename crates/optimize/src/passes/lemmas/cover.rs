//! Sharing by statement: classes whose theorem an earlier class gives.
//!
//! Two different derivations can prove the same schema. Class c is *covered*
//! by the earlier class r if the general theorem of c is an instance of that
//! of r, with exactly the same hypotheses. Then c need not be derived: one
//! INST of r gives it. If both are instances of each other (equal up to the
//! names of metavariables), c is a *variant* of r and is simply replaced.
//!
//! r is always earlier than c in the proof, so no circle can arise.
//!
//! Variants are found by a hash of the statement in which metavariables are
//! numbered by first occurrence, instances with the discrimination tree of
//! [`super::index`]. Every hit is checked by computing the instance.
//!
//! In proofs about programs very many classes have the same conclusion and
//! differ in their hypotheses only. The index therefore keeps statements with
//! different numbers of hypotheses apart, and each entry has a Bloom filter of
//! what its hypotheses need.
//!
//! A concrete class is indexed with its own theorem, whose free variables
//! count as metavariables. Its general theorem is made only when it covers
//! something, which is rare.
//!
//! The classes are taken in batches. All of a batch look for a cover among
//! the classes before the batch, on several threads; then, one by one, among
//! those of the batch. The size of the batches is fixed, so the number of
//! threads does not change the result.
//!
//! Cost: linear for variants. To find an instance, a class may take `budget`
//! steps in the index and as many again to compare the hypotheses, and all
//! classes together `average` for each.

use super::classes::*;
use super::index::{Index, Query};
use super::rules::Rules;
use super::tools::*;
use inspect::util::{chain, in_batches, FastMap, NONE};
use inspect::{Proof, Term, Terms, Tm};

#[derive(Clone, Copy, Debug)]
pub struct Cover {
    pub by: ClassId,
    /// Values of the metavariables of `by`: terms over the metavariables of
    /// this class if it is schematic, else subterms of its theorem.
    values: Slice,
    pub variant: bool,
}

#[derive(Default)]
pub struct Covers {
    list: Vec<Option<Cover>>,
    values: Arena,
}

#[derive(Clone, Debug)]
pub struct CoverOptions {
    /// also look for instances, not only for variants
    pub instances: bool,
    /// tree size up to which a conclusion is indexed
    pub indexed: u32,
    /// steps for one query
    pub budget: u64,
    /// steps for each class, on average. In large proofs from mathematical
    /// libraries very many statements match.
    pub average: u64,
    pub threads: usize,
}

impl Default for CoverOptions {
    fn default() -> Self {
        CoverOptions { instances: true, indexed: 160, budget: 20000, average: 400, threads: 1 }
    }
}

const MAX_HYPS: usize = 40;
/// statements with a larger tree are not compared
const MAX_COMPARED: u32 = 100_000;
/// candidates looked at in one query
const MAX_CANDIDATES: usize = 400;
/// Steps that all queries have in addition to their average. They take about
/// two minutes. A proof can need thousands of steps for each class, because
/// very many statements match. If the search ends early there, `lemmas`
/// leaves a much longer proof.
const FREE: u64 = 10_000_000_000;
/// classes that are looked up at the same time
const BATCH: usize = 4096;

impl Covers {
    pub fn none(classes: &Classes) -> Covers {
        Covers { list: vec![None; classes.count() as usize], values: Arena::default() }
    }
    #[inline]
    pub fn get(&self, c: ClassId) -> Option<Cover> {
        self.list[c as usize]
    }
    /// The cover of `c` unless it is a variant.
    #[inline]
    pub fn instance(&self, c: ClassId) -> Option<Cover> {
        self.get(c).filter(|k| !k.variant)
    }
    pub fn values(&self, k: Cover) -> &[Tm] {
        self.values.get(k.values)
    }
    /// The class that stands for `c`: `c` or the one it is a variant of.
    #[inline]
    pub fn representative(&self, c: ClassId) -> ClassId {
        match self.get(c) {
            Some(Cover { by, variant: true, .. }) => by,
            _ => c,
        }
    }
    pub fn set(&mut self, c: ClassId, by: ClassId, values: &[Tm], variant: bool) {
        self.list[c as usize] = Some(Cover { by, values: self.values.add(values), variant });
    }

    pub fn find(p: &mut Proof, r: &mut Rules, classes: &mut Classes, o: &CoverOptions) -> Covers {
        let covers = Covers::none(classes);
        let all: Vec<ClassId> = (1..classes.count()).filter(|&c| takes_part(p, classes, c)).collect();
        let s = Search {
            p,
            r,
            classes,
            o,
            covers,
            by_hash: FastMap::default(),
            before: Shelf::default(),
            batch: Shelf::default(),
            reader: Reader::default(),
            saved: FREE,
            budget: 0,
        };
        let next = |s: &mut Search, last: &[ClassId], found: Vec<Found>, next: &[ClassId]| {
            s.finish(last, found);
            s.prepare(next);
        };
        in_batches(o.threads, BATCH, &all, s, Reader::default, Search::look, next).covers
    }
}

fn takes_part(p: &Proof, classes: &Classes, c: ClassId) -> bool {
    let k = classes.class(c);
    if k.state == State::Opaque || k.rule.is_fixed() {
        return false;
    }
    let (concl, hyps) = classes.statement(p, c);
    hyps.len() <= MAX_HYPS && p.tree_size(concl) <= MAX_COMPARED
}

struct Search<'a> {
    p: &'a mut Proof,
    r: &'a mut Rules,
    classes: &'a mut Classes,
    o: &'a CoverOptions,
    covers: Covers,
    /// first class for each canonical hash
    by_hash: FastMap<u64, ClassId>,
    /// the classes before the batch, and those of the batch so far
    before: Shelf,
    batch: Shelf,
    reader: Reader,
    /// steps that the queries so far have not used
    saved: u64,
    /// steps for one query of the batch
    budget: u64,
}

/// What a class finds without looking at the others of its batch.
struct Found {
    /// canonical hash of the statement
    hash: u64,
    hit: Option<Hit>,
    /// steps of the query
    used: u64,
}

/// A class that covers, and the values of the variables in its statement.
struct Hit {
    by: ClassId,
    values: Vec<(Tm, Tm)>,
}

impl Search<'_> {
    fn prepare(&mut self, batch: &[ClassId]) {
        for &c in batch {
            // the threads only read this table
            let (concl, hyps) = self.classes.statement(self.p, c);
            self.r.loose.depth(self.p, concl);
            for &h in hyps {
                self.r.loose.depth(self.p, h);
            }
        }
        self.saved += self.o.average * batch.len() as u64;
        self.budget = self.o.budget.min(self.saved / batch.len().max(1) as u64);
    }

    /// What a class finds among those before the batch.
    fn look(&self, reader: &mut Reader, &c: &ClassId) -> Found {
        let (concl, hyps) = self.classes.statement(self.p, c);
        let hash = reader.canon.statement(self.p, concl, hyps);
        let (mut hit, mut used) = (None, 0);
        if self.o.instances && !self.by_hash.contains_key(&hash) {
            hit = reader.instance(self.p, &self.r.loose, &self.before, concl, hyps, self.budget, &mut used);
        }
        Found { hash, hit, used }
    }

    fn finish(&mut self, batch: &[ClassId], found: Vec<Found>) {
        let mut used = 0;
        for (&c, f) in batch.iter().zip(found) {
            used += f.used;
            self.class(c, f, &mut used);
        }
        self.before.append(self.p, &mut self.batch);
        self.saved = self.saved.saturating_sub(used);
    }

    fn class(&mut self, c: ClassId, found: Found, used: &mut u64) {
        let Search { p, r, classes, o, reader, budget, .. } = self;
        let (concl, hyps) = classes.statement(p, c);
        let hyps = hyps.to_vec();
        let mut hit = found.hit;
        match self.by_hash.get(&found.hash) {
            Some(&by) => {
                if let Some(v) = reader.variant(p, r, classes, by, concl, &hyps) {
                    return self.covers.set(c, by, &v, true);
                }
                if o.instances {
                    hit = reader.instance(p, &r.loose, &self.before, concl, &hyps, *budget, used);
                }
            }
            None => {
                self.by_hash.insert(found.hash, c);
            }
        }
        if !o.instances {
            return;
        }
        let hit = hit.or_else(|| reader.instance(p, &r.loose, &self.batch, concl, &hyps, *budget, used));
        if let Some((by, values)) = hit.and_then(|h| h.check(p, r, classes, concl, &hyps)) {
            return self.covers.set(c, by, &values, false);
        }
        let schematic = classes.is_schematic(c);
        // a bare variable under many hypotheses matches everything
        let vague = p.is_var(concl) && hyps.len() > 3;
        if (schematic || p.has_vars(concl)) && p.tree_size(concl) <= o.indexed && !vague {
            self.batch.add(p, c, concl, &hyps);
        }
    }
}

impl Hit {
    /// Makes the general theorem of the class if there is none yet, and
    /// computes the instance.
    fn check(self, p: &mut Proof, r: &mut Rules, classes: &mut Classes, concl: Tm, hyps: &[Tm]) -> Option<(ClassId, Vec<Tm>)> {
        let by = self.by;
        if !classes.ensure_general(p, r, by) {
            return None;
        }
        let vars = if classes.is_schematic(by) { classes.vars(by) } else { classes.values(classes.class(by).example) };
        let value = |v: &Tm| self.values.iter().find(|x| x.0 == *v).map(|x| x.1);
        let values: Vec<Tm> = vars.iter().map(value).collect::<Option<_>>()?;
        gives(p, r, classes, by, &values, concl, hyps).then_some((by, values))
    }
}

/// Indexed statements with their hypotheses.
#[derive(Default)]
struct Shelf {
    index: Index,
    entries: Vec<Entry>,
    hyps: Arena,
    /// for each hypothesis in `hyps` the features it needs
    needs: Vec<u64>,
}

#[derive(Clone, Copy)]
struct Entry {
    class: ClassId,
    concl: Tm,
    hyps: Slice,
}

impl Shelf {
    fn add(&mut self, t: &Terms, class: ClassId, concl: Tm, hyps: &[Tm]) {
        let needs: Vec<u64> = hyps.iter().map(|&h| features(t, h, true)).collect();
        self.add_entry(t, class, concl, hyps, &needs);
    }

    fn add_entry(&mut self, t: &Terms, class: ClassId, concl: Tm, hyps: &[Tm], needs: &[u64]) {
        let mask = needs.iter().fold(0, |m, n| m | n);
        self.index.insert(t, hyps.len(), concl, mask);
        self.entries.push(Entry { class, concl, hyps: self.hyps.add(hyps) });
        self.needs.extend(needs);
    }

    /// Moves everything from `other` to here.
    fn append(&mut self, t: &Terms, other: &mut Shelf) {
        for e in &other.entries {
            self.add_entry(t, e.class, e.concl, other.hyps.get(e.hyps), &other.needs[e.hyps.range()]);
        }
        *other = Shelf::default();
    }
}

/// The working memory of a thread.
#[derive(Default)]
struct Reader {
    canon: Canon,
    matching: Matching,
    query: Query,
    offered: FastMap<Tm, u64>,
}

/// features that a thread remembers
const MAX_REMEMBERED: usize = 1 << 20;

impl Reader {
    /// The values that turn the theorem of `by` into the given one, if the
    /// two are equal up to the names of variables.
    fn variant(&mut self, p: &mut Proof, r: &mut Rules, classes: &mut Classes, by: ClassId, concl: Tm, hyps: &[Tm]) -> Option<Vec<Tm>> {
        if !classes.ensure_general(p, r, by) {
            return None;
        }
        self.canon.statement(p, concl, hyps);
        let ours = std::mem::take(&mut self.canon.order);
        self.canon.statement(p, classes.class(by).general, classes.hyps(by));
        let theirs = &self.canon.order;
        if theirs.len() != ours.len() || theirs.len() != classes.vars(by).len() {
            return None;
        }
        let mut values = vec![0; ours.len()];
        for (&v, &x) in theirs.iter().zip(&ours) {
            values[r.metas.index(p, v)?] = x;
        }
        gives(p, r, classes, by, &values, concl, hyps).then_some(values)
    }

    /// The first statement on the shelf that has the given one as instance.
    /// Adds the steps of the query to `used`.
    #[allow(clippy::too_many_arguments)]
    fn instance(&mut self, t: &Terms, loose: &Loose, shelf: &Shelf, concl: Tm, hyps: &[Tm], budget: u64, used: &mut u64) -> Option<Hit> {
        if self.offered.len() > MAX_REMEMBERED {
            self.offered.clear();
        }
        let offered: Vec<u64> = hyps.iter().map(|&h| *self.offered.entry(h).or_insert_with(|| features(t, h, false))).collect();
        let mask = offered.iter().fold(0, |m, f| m | f);
        let mut tried = 0;
        let mut effort = budget;
        let mut hit = None;
        let matching = &mut self.matching;
        self.query.start(concl, mask, budget);
        shelf.index.search(t, loose, hyps.len(), &mut self.query, &mut |at, bindings| {
            let e = &shelf.entries[at as usize];
            effort = effort.saturating_sub(1 + hyps.len() as u64);
            if effort == 0 {
                return true;
            }
            let needs = &shelf.needs[e.hyps.range()];
            if !needs.iter().all(|n| offered.iter().any(|f| n & !f == 0)) {
                return false;
            }
            tried += 1;
            if tried > MAX_CANDIDATES {
                return true;
            }
            matching.start(shelf.index.vars(at), bindings);
            if matching.hyps(t, loose, (shelf.hyps.get(e.hyps), needs), (hyps, &offered), &mut effort) {
                hit = Some(Hit { by: e.class, values: matching.values(t) });
            }
            hit.is_some()
        });
        *used += self.query.steps + (budget - effort);
        hit
    }
}

/// Does the general theorem of `by` with these values say exactly this?
pub fn gives(p: &mut Proof, r: &mut Rules, classes: &Classes, by: ClassId, values: &[Tm], concl: Tm, hyps: &[Tm]) -> bool {
    let vars = classes.vars(by);
    if vars.len() != values.len() || vars.iter().zip(values).any(|(&v, &x)| p.type_of(v) != p.type_of(x)) {
        return false;
    }
    r.subst.start_with(p, vars, values);
    let general = classes.class(by).general;
    r.subst.apply(p, general) == concl && r.subst.apply_set(p, classes.hyps(by)) == *hyps
}

/// Hashes statements up to the names of their free variables.
#[derive(Default)]
struct Canon {
    numbers: StampMap,
    memo: StampMap,
    hashes: Vec<u64>,
    /// the variables in order of first occurrence
    order: Vec<Tm>,
}

impl Canon {
    fn statement(&mut self, t: &Terms, concl: Tm, hyps: &[Tm]) -> u64 {
        self.numbers.reset();
        self.memo.reset();
        self.hashes.clear();
        self.order.clear();
        let mut h = self.term(t, concl);
        // Hypotheses are a set. Take next the one that looks smallest under
        // the numbering so far; a wrong choice between two that look equal
        // only means that a variant is missed.
        let mut rest: Vec<(u64, Tm)> = hyps.iter().map(|&x| (0, x)).collect();
        let mut numbered = NONE as usize;
        while !rest.is_empty() {
            if self.order.len() != numbered {
                numbered = self.order.len();
                for x in &mut rest {
                    x.0 = self.outline(t, x.1, 8);
                }
            }
            let at = (0..rest.len()).min_by_key(|&i| rest[i].0).unwrap_or(0);
            let (_, x) = rest.remove(at);
            h = chain(chain(h, 77), self.term(t, x));
        }
        h
    }

    fn term(&mut self, t: &Terms, x: Tm) -> u64 {
        if !t.has_vars(x) {
            return chain(5, x as u64);
        }
        if let Some(i) = self.memo.get(x) {
            return self.hashes[i as usize];
        }
        let h = match t.term(x) {
            Term::Var { ty, .. } => {
                let n = self.order.len() as u32;
                self.numbers.set(x, n);
                self.order.push(x);
                chain(chain(6, n as u64), ty as u64)
            }
            Term::App { fun, arg } => {
                let f = self.term(t, fun);
                chain(chain(7, f), self.term(t, arg))
            }
            Term::Lam { ty, body } => chain(chain(8, ty as u64), self.term(t, body)),
            _ => unreachable!("has variables"),
        };
        self.memo.set(x, self.hashes.len() as u32);
        self.hashes.push(h);
        h
    }

    /// Hash of the top `depth` levels; new variables all look the same.
    fn outline(&self, t: &Terms, x: Tm, depth: u32) -> u64 {
        if !t.has_vars(x) {
            return chain(5, x as u64);
        }
        if depth == 0 {
            return 17;
        }
        match t.term(x) {
            Term::Var { ty, .. } => chain(self.numbers.get(x).map_or(21, |n| 100 + n as u64), ty as u64),
            Term::App { fun, arg } => chain(chain(7, self.outline(t, fun, depth - 1)), self.outline(t, arg, depth - 1)),
            Term::Lam { ty, body } => chain(chain(8, ty as u64), self.outline(t, body, depth - 1)),
            _ => 9,
        }
    }
}

const FEATURE_DEPTH: u32 = 5;

/// A quick test that a pattern does not match a term: the constants near the
/// root, each with its place, as a Bloom filter. If a term is an instance of
/// a pattern, it has all bits of the pattern.
///
/// A pattern stops at a subterm without variables. A term goes on, because a
/// pattern may have a variable further down.
fn features(t: &Terms, x: Tm, pattern: bool) -> u64 {
    fn walk(t: &Terms, x: Tm, path: u64, depth: u32, pattern: bool) -> u64 {
        let here = 1 << (chain(path, x as u64) >> 58);
        match t.term(x) {
            Term::Var { .. } if pattern => 0,
            _ if pattern && !t.has_vars(x) => here,
            Term::App { fun, arg } => {
                let mut below = 0;
                if depth > 0 {
                    below = walk(t, fun, chain(path, 1), depth - 1, pattern) | walk(t, arg, chain(path, 2), depth - 1, pattern);
                }
                if pattern {
                    below
                } else {
                    below | here
                }
            }
            Term::Lam { .. } if pattern => 0,
            _ => here,
        }
    }
    walk(t, x, 1, FEATURE_DEPTH, pattern)
}

/// Matching of hypotheses against hypotheses. All variables of a pattern can
/// be instantiated.
#[derive(Default)]
struct Matching {
    /// the instance of each variable, and of subterms that were compared;
    /// NONE: taken back
    known: StampMap,
    /// keys of `known` in the order in which they were set
    trail: Vec<Tm>,
}

/// steps for one pair of hypotheses
const MATCH_STEPS: u64 = 3000;

impl Matching {
    fn start(&mut self, vars: &[Tm], values: &[Tm]) {
        self.known.reset();
        self.trail.clear();
        for (&v, &x) in vars.iter().zip(values) {
            self.set(v, x);
        }
    }

    fn set(&mut self, p: Tm, x: Tm) {
        self.known.set(p, x);
        self.trail.push(p);
    }

    /// The variables that have a value, with this value.
    fn values(&self, t: &Terms) -> Vec<(Tm, Tm)> {
        self.trail.iter().filter(|&&v| t.is_var(v)).filter_map(|&v| Some((v, self.known.get(v)?))).collect()
    }

    /// Matches each pattern with the first unused hypothesis that fits.
    /// Terms come with their features. Gives up after `effort` steps.
    fn hyps(&mut self, t: &Terms, loose: &Loose, patterns: (&[Tm], &[u64]), hyps: (&[Tm], &[u64]), effort: &mut u64) -> bool {
        debug_assert!(hyps.0.len() <= 64);
        let mut used = 0u64;
        patterns.0.iter().zip(patterns.1).all(|(&p, needs)| {
            hyps.0.iter().zip(hyps.1).enumerate().any(|(j, (&h, offers))| {
                if used >> j & 1 == 1 || needs & !offers != 0 {
                    return false;
                }
                let mark = self.trail.len();
                let fuel = MATCH_STEPS.min(*effort);
                let mut left = fuel;
                let fits = self.term(t, loose, p, h, &mut left);
                *effort -= fuel - left;
                if fits {
                    used |= 1 << j;
                } else {
                    self.trail.drain(mark..).for_each(|p| self.known.set(p, NONE));
                }
                fits
            })
        })
    }

    fn term(&mut self, t: &Terms, loose: &Loose, p: Tm, x: Tm, fuel: &mut u64) -> bool {
        if !t.has_vars(p) {
            return p == x;
        }
        if let Some(known) = self.known.get(p).filter(|&k| k != NONE) {
            return known == x;
        }
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let fits = match (t.term(p), t.term(x)) {
            (Term::Var { ty, .. }, _) => t.type_of(x) == ty && loose.is_closed(t, x),
            (Term::App { fun: f, arg: a }, Term::App { fun: g, arg: b }) => {
                self.term(t, loose, f, g, fuel) && self.term(t, loose, a, b, fuel)
            }
            (Term::Lam { ty: y, body: a }, Term::Lam { ty: z, body: b }) => y == z && self.term(t, loose, a, b, fuel),
            _ => false,
        };
        if fits {
            self.set(p, x);
        }
        fits
    }
}
