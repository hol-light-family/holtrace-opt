//! Sizes of instances, and how often variables occur in them, as trees.
//!
//! Neither needs the instance itself. If a metavariable occurs n times in
//! the general statement, its value v adds n * (size of v - 1) to the size
//! of the statement, and every variable in v occurs n times as often as in v
//! alone. Example: the instance `?0 := y + y` of `?0 = ?0 * ?1` has 4 more
//! tree nodes for each of the two `?0`, and `y` occurs 4 times in it.
//!
//! The counts of a general statement are made once, linear in its size as a
//! graph. After that an instance costs only a walk of its values. Hypotheses
//! that become equal in the instance are counted twice.

use super::classes::{ClassId, Classes};
use super::tools::StampMap;
use inspect::util::FastMap;
use inspect::{Proof, Term, Terms, Tm};

#[derive(Default)]
pub struct Occurrences {
    tally: Tally,
    /// for each class: tree size of the general statement, and where the
    /// counts of its metavariables start in `counts`
    known: FastMap<ClassId, (f64, usize)>,
    counts: Vec<f64>,
}

impl Occurrences {
    /// The tree size of the general statement of `c`, and how often each of
    /// its metavariables occurs.
    pub fn general(&mut self, p: &Proof, classes: &Classes, c: ClassId) -> (f64, &[f64]) {
        let vars = classes.vars(c);
        let (size, at) = match self.known.get(&c) {
            Some(&k) => k,
            None => {
                self.tally.start();
                let mut size = 0.0;
                for &x in std::iter::once(&classes.class(c).general).chain(classes.hyps(c)) {
                    size += p.tree_size(x) as f64;
                    self.tally.add(p, x, 1.0);
                }
                self.tally.spread(p);
                let k = (size, self.counts.len());
                self.counts.extend(vars.iter().map(|&v| self.tally.times(v)));
                self.known.insert(c, k);
                k
            }
        };
        (size, &self.counts[at..][..vars.len()])
    }

    /// The tree size of the general statement of `c` at `values`.
    pub fn size(&mut self, p: &Proof, classes: &Classes, c: ClassId, values: &[Tm]) -> f64 {
        let (size, counts) = self.general(p, classes, c);
        size + counts.iter().zip(values).map(|(n, &x)| n * (p.tree_size(x) as f64 - 1.0)).sum::<f64>()
    }

    /// The same size, and how often each of `names` occurs in the statement.
    pub fn count(&mut self, p: &Proof, classes: &Classes, c: ClassId, values: &[Tm], names: &[Tm]) -> (f64, Vec<f64>) {
        let size = self.size(p, classes, c, values);
        let at = self.known[&c].1;
        self.tally.start();
        for (j, &x) in values.iter().enumerate() {
            self.tally.add(p, x, self.counts[at + j]);
        }
        self.tally.spread(p);
        (size, names.iter().map(|&v| self.tally.times(v)).collect())
    }
}

/// Counts how often each subterm with variables occurs in some terms.
#[derive(Default)]
pub struct Tally {
    place: StampMap,
    /// the subterms, parts before the terms they are in
    order: Vec<Tm>,
    times: Vec<f64>,
}

impl Tally {
    pub fn start(&mut self) {
        self.place.reset();
        self.order.clear();
        self.times.clear();
    }

    /// `x` occurs `times` more.
    pub fn add(&mut self, t: &Terms, x: Tm, times: f64) {
        self.visit(t, x);
        self.more(x, times);
    }

    /// Takes the counts from the terms added to their subterms.
    pub fn spread(&mut self, t: &Terms) {
        for i in (0..self.order.len()).rev() {
            let times = self.times[i];
            match t.term(self.order[i]) {
                Term::App { fun, arg } => {
                    self.more(fun, times);
                    self.more(arg, times);
                }
                Term::Lam { body, .. } => self.more(body, times),
                _ => {}
            }
        }
    }

    pub fn times(&self, x: Tm) -> f64 {
        self.place.get(x).map_or(0.0, |i| self.times[i as usize])
    }

    fn visit(&mut self, t: &Terms, x: Tm) {
        if !t.has_vars(x) || self.place.get(x).is_some() {
            return;
        }
        match t.term(x) {
            Term::App { fun, arg } => {
                self.visit(t, fun);
                self.visit(t, arg);
            }
            Term::Lam { body, .. } => self.visit(t, body),
            _ => {}
        }
        self.place.set(x, self.order.len() as u32);
        self.order.push(x);
        self.times.push(0.0);
    }

    fn more(&mut self, x: Tm, times: f64) {
        if let Some(i) = self.place.get(x) {
            self.times[i as usize] += times;
        }
    }
}
