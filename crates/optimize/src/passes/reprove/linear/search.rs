//! Looks for a contradiction between formulas about numbers.
//!
//! A formula is split into its parts. Relations between numbers go to the
//! simplex method, one after the other, so that a contradiction uses the first
//! ones that suffice. If there is a solution that violates `A \/ B`, one
//! of the two is refuted on its own, and the other one becomes a fact. So a
//! disjunction that does not matter costs nothing.

use super::forms::{Form, Forms};
use super::language::{Atom, Language, Law, Relation, Signed, View};
use super::rational::Q;
use super::simplex::{Answer, Conflict, Inequality, Simplex};
use crate::passes::reprove::numerals::Digits;
use crate::passes::reprove::steps::Steps;
use crate::passes::reprove::sums::Ring;
use inspect::util::{FastMap, FastSet};
use inspect::Tm;
use std::cmp::Reverse;
use std::rc::Rc;

/// Attempts with more solutions than this are given up.
const MAX_SOLUTIONS: u32 = 300;

/// The number of a fact.
pub type Id = u32;

/// A formula that holds, and its proof.
#[derive(Clone, Debug)]
pub struct Fact {
    pub formula: Signed,
    pub source: Source,
}

#[derive(Clone, Debug)]
pub enum Source {
    /// a hypothesis of the theorem, or an assumption
    Assumed,
    /// The law gives it from another fact.
    From(Law, Id),
    /// The law gives it from a choice between two formulas. The other one,
    /// which was assumed for the purpose, is refuted.
    Rest(Law, Id, Id, Rc<Refutation>),
    /// `&0 <= &n` for this n
    NotNegative(Tm),
}

/// A proof that facts contradict each other.
#[derive(Clone, Debug)]
pub enum Refutation {
    /// The fact says something false.
    False(Id),
    /// a formula and its negation
    Clash(Id, Id),
    /// Relations with positive factors, which add up to something false. An
    /// equation can also count from right to left.
    Sum(Vec<Summand>),
}

#[derive(Clone, Copy, Debug)]
pub struct Summand {
    pub fact: Id,
    pub factor: i128,
    pub reversed: bool,
}

/// What the numbers of the simplex method stand for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reason {
    Fact(Id, bool),
    /// natural numbers are not negative
    Natural,
}

/// The means to read formulas.
pub struct Reader<'r, 'a> {
    pub s: &'r mut Steps<'a>,
    pub digits: Digits,
    pub language: &'r Language,
    pub rings: &'r [Ring],
    pub forms: &'r mut Forms,
}

impl Reader<'_, '_> {
    pub fn form(&mut self, ring: usize, t: Tm) -> Option<Rc<Form>> {
        self.forms.form(self.s, &self.digits, self.rings, ring, t)
    }

    /// Is this the type of the natural numbers?
    pub fn is_natural(&self, ring: usize) -> bool {
        self.rings[ring].of_num.is_none()
    }

    /// `left - right <= 0`, with 1 added for `<` between integers.
    fn inequality(&mut self, a: &Atom, reversed: bool) -> Option<Inequality> {
        let (l, r) = if reversed { (a.right, a.left) } else { (a.left, a.right) };
        let (l, r) = (self.form(a.ring, l)?, self.form(a.ring, r)?);
        let d = l.plus(-Q::ONE, &r);
        let less = a.relation == Relation::Less;
        let whole = self.language.relations(a.ring).whole;
        let constant = if less && whole { d.constant + Q::ONE } else { d.constant };
        (!constant.is_lost() && d.row.iter().all(|x| !x.1.is_lost())).then_some(Inequality { row: d.row, constant, strict: less && !whole })
    }
}

/// A choice between two formulas.
#[derive(Clone, Copy)]
struct Choice {
    fact: Id,
    parts: [(Law, Signed); 2],
}

pub struct Search<'q, 'r, 'a> {
    r: &'q mut Reader<'r, 'a>,
    pub facts: Vec<Fact>,
    /// for each fact, something like the number of steps to prove it
    costs: Vec<u32>,
    /// the formulas that hold at the moment, nameless
    known: FastMap<Signed, Id>,
    choices: Vec<Choice>,
    simplex: Simplex,
    reasons: Vec<Reason>,
    inequalities: Vec<Inequality>,
    /// variables of the simplex method by variable of the forms
    variables: FastMap<u32, u32>,
    solutions: u32,
    work: u64,
}

/// A state to which the search can return.
struct Mark {
    choices: usize,
    simplex: usize,
    known: Vec<Signed>,
}

impl<'q, 'r, 'a> Search<'q, 'r, 'a> {
    pub fn new(r: &'q mut Reader<'r, 'a>) -> Self {
        Search {
            r,
            facts: vec![],
            costs: vec![],
            known: FastMap::default(),
            choices: vec![],
            simplex: Simplex::default(),
            reasons: vec![],
            inequalities: vec![],
            variables: FastMap::default(),
            solutions: 0,
            work: 0,
        }
    }

    /// Refutes the assumptions, the most important ones first.
    pub fn refute(&mut self, assumptions: &[Signed]) -> Option<Refutation> {
        let mut added = vec![];
        for &formula in assumptions {
            if let Some(r) = self.add(formula, Source::Assumed, &mut added) {
                return Some(r);
            }
        }
        self.close(&mut added)
    }

    /// The number of operations with fractions so far, roughly.
    pub fn work(&self) -> u64 {
        self.work + self.simplex.work
    }

    fn give_up(&self) -> bool {
        self.solutions > MAX_SOLUTIONS
    }

    fn new_fact(&mut self, formula: Signed, source: Source) -> Id {
        let cost = |i: Id| self.costs[i as usize];
        let cost = match &source {
            Source::Assumed | Source::NotNegative(_) => 1,
            Source::From(_, of) => cost(*of).saturating_add(1),
            Source::Rest(_, of, _, refutation) => {
                uses(refutation).into_iter().fold(cost(*of).saturating_add(10), |sum, i| sum.saturating_add(cost(i)))
            }
        };
        self.costs.push(cost);
        self.facts.push(Fact { formula, source });
        self.facts.len() as Id - 1
    }

    /// Adds a fact and its parts. `added` collects the formulas for `undo`.
    fn add(&mut self, formula: Signed, source: Source, added: &mut Vec<Signed>) -> Option<Refutation> {
        let key = Signed { t: self.r.s.alpha(formula.t), ..formula };
        if self.known.contains_key(&key) {
            return None;
        }
        let id = self.new_fact(formula, source);
        if let Some(&other) = self.known.get(&self.r.language.opposite(self.r.s, key)) {
            return Some(if formula.positive { Refutation::Clash(id, other) } else { Refutation::Clash(other, id) });
        }
        self.known.insert(key, id);
        added.push(key);
        match self.r.language.view(self.r.s, formula) {
            View::True | View::Other => None,
            View::False => Some(Refutation::False(id)),
            View::Same(law, f) => self.add(f, Source::From(law, id), added),
            View::Both(parts) => parts.into_iter().find_map(|(law, f)| self.add(f, Source::From(law, id), added)),
            View::Either(pairs) => {
                self.choices.extend(pairs.into_iter().map(|parts| Choice { fact: id, parts }));
                None
            }
            View::Atom(_, a) if a.relation == Relation::Different => {
                let parts = self.r.language.sides(self.r.s, a);
                self.choices.push(Choice { fact: id, parts });
                None
            }
            View::Atom(_, a) => self.add_atom(id, &a),
        }
    }

    fn add_atom(&mut self, id: Id, a: &Atom) -> Option<Refutation> {
        let directions: &[bool] = if a.relation == Relation::Equal { &[false, true] } else { &[false] };
        for &reversed in directions {
            let i = self.r.inequality(a, reversed)?;
            if let Some(c) = self.add_inequality(i, Reason::Fact(id, reversed)) {
                return self.sum(c);
            }
        }
        None
    }

    /// The simplex method after another inequality.
    fn add_inequality(&mut self, i: Inequality, reason: Reason) -> Option<Conflict> {
        let mut row = vec![];
        for &(v, c) in &i.row {
            row.push((self.variable(v), c));
        }
        row.sort_unstable_by_key(|x| x.0);
        self.assert(Inequality { row, ..i }, reason)
    }

    fn assert(&mut self, i: Inequality, reason: Reason) -> Option<Conflict> {
        let number = self.reasons.len() as u32;
        self.reasons.push(reason);
        let conflict = self.simplex.add(&i, number);
        self.inequalities.push(i);
        self.solutions += 1;
        if conflict.is_some() {
            return conflict;
        }
        match self.simplex.solve() {
            Answer::Impossible(c) => Some(c),
            Answer::Possible => None,
            Answer::Unknown => {
                self.solutions = MAX_SOLUTIONS + 1;
                None
            }
        }
    }

    /// The simplex variable for a variable of a form. The first time it gets
    /// its lower bound, if it is a natural number.
    fn variable(&mut self, v: u32) -> u32 {
        if let Some(&x) = self.variables.get(&v) {
            return x;
        }
        let x = self.simplex.variable();
        self.variables.insert(v, x);
        let known = self.r.forms.variables[v as usize];
        let reason = if self.r.is_natural(known.ring) {
            Some(Reason::Natural)
        } else {
            let g = &self.r.rings[known.ring];
            let n = g.embedded(self.r.s, known.term);
            n.map(|n| {
                let at_most = self.r.language.relations(known.ring).at_most;
                let t = self.r.s.app(at_most, g.zero);
                let formula = Signed::yes(self.r.s.app(t, known.term));
                Reason::Fact(self.new_fact(formula, Source::NotNegative(n)), false)
            })
        };
        if let Some(reason) = reason {
            self.assert(Inequality { row: vec![(x, -Q::ONE)], constant: Q::ZERO, strict: false }, reason);
        }
        x
    }

    /// The conflict with as few relations as possible, and whole factors.
    fn sum(&mut self, conflict: Conflict) -> Option<Refutation> {
        let mut conflict = conflict;
        let natural = |s: &Self, c: &(u32, Q)| s.reasons[c.0 as usize] == Reason::Natural;
        let mut order: Vec<u32> = conflict.iter().filter(|c| !natural(self, c)).map(|c| c.0).collect();
        // the facts that cost most first
        order.sort_by_key(|&i| match self.reasons[i as usize] {
            Reason::Fact(fact, _) => Reverse(self.costs[fact as usize]),
            Reason::Natural => Reverse(0),
        });
        for out in order {
            if !conflict.iter().any(|c| c.0 == out) {
                continue;
            }
            let mut small = Simplex::with_variables(self.simplex.count());
            // natural numbers stay positive, whatever the conflict used
            let keep = |i: &u32| *i != out && (conflict.iter().any(|c| c.0 == *i) || self.reasons[*i as usize] == Reason::Natural);
            let rest: Vec<u32> = (0..self.reasons.len() as u32).filter(keep).collect();
            self.work += rest.len() as u64;
            let direct = rest.iter().find_map(|&i| small.add(&self.inequalities[i as usize], i));
            if let Answer::Impossible(c) = direct.map_or_else(|| small.solve(), Answer::Impossible) {
                conflict = c;
            }
        }
        let scale = conflict.iter().try_fold(1i128, |s, c| s.checked_mul(c.1.denominator() / gcd(s, c.1.denominator())))?;
        let mut sum = vec![];
        for (i, q) in conflict {
            if let Reason::Fact(fact, reversed) = self.reasons[i as usize] {
                sum.push(Summand { fact, factor: (q * Q::integer(scale)).as_integer()?, reversed });
            }
        }
        let common = sum.iter().fold(0, |g, s| gcd(s.factor, g));
        sum.iter_mut().for_each(|s| s.factor /= common.max(1));
        Some(Refutation::Sum(sum))
    }

    // ---- choices ----

    /// Refutes what holds now, using the choices.
    fn close(&mut self, added: &mut Vec<Signed>) -> Option<Refutation> {
        'next: loop {
            if self.give_up() {
                return None;
            }
            let mut open = self.choices.clone();
            open.retain(|c| !c.parts.iter().any(|p| self.may_hold(p.1)));
            // a choice with a part that is impossible right away
            for c in &open {
                for out in [0, 1] {
                    if let Some(result) = self.try_part(c, out, false) {
                        match self.take(c, out, result, added) {
                            Some(r) => return Some(r),
                            None => continue 'next,
                        }
                    }
                }
            }
            let c = *open.first()?;
            let result = self.try_part(&c, 0, true)?;
            if let Some(r) = self.take(&c, 0, result, added) {
                return Some(r);
            }
        }
    }

    /// Refutes one part of a choice, in depth or only directly.
    fn try_part(&mut self, c: &Choice, out: usize, deep: bool) -> Option<(Id, Refutation)> {
        let mark = Mark { choices: self.choices.len(), simplex: self.simplex.mark(), known: vec![] };
        let mut added = mark.known;
        let id = self.facts.len() as Id;
        let mut result = self.add(c.parts[out].1, Source::Assumed, &mut added);
        if result.is_none() && deep {
            result = self.close(&mut added);
        }
        for f in added {
            self.known.remove(&f);
        }
        self.choices.truncate(mark.choices);
        self.simplex.undo(mark.simplex);
        result.map(|r| (id, r))
    }

    /// Goes on after part `out` of the choice has been refuted.
    fn take(&mut self, c: &Choice, out: usize, (id, r): (Id, Refutation), added: &mut Vec<Signed>) -> Option<Refutation> {
        if !self.depends(&r, id) {
            // the part was not needed: this refutes the rest
            return Some(r);
        }
        let (law, f) = c.parts[1 - out];
        self.add(f, Source::Rest(law, c.fact, id, Rc::new(r)), added)
    }

    /// Does the refutation use the assumption `id`?
    fn depends(&self, r: &Refutation, id: Id) -> bool {
        let mut seen = FastSet::default();
        let mut todo = uses(r);
        while let Some(i) = todo.pop() {
            if i == id {
                return true;
            }
            // facts from before the assumption do not need it
            if i < id || !seen.insert(i) {
                continue;
            }
            match &self.facts[i as usize].source {
                Source::Assumed | Source::NotNegative(_) => {}
                Source::From(_, of) => todo.push(*of),
                Source::Rest(_, of, _, r) => {
                    todo.push(*of);
                    todo.extend(uses(r));
                }
            }
        }
        false
    }

    /// False if the present solution violates the formula. What a known
    /// formula says has been added on its own.
    fn may_hold(&mut self, f: Signed) -> bool {
        let key = Signed { t: self.r.s.alpha(f.t), ..f };
        if self.known.contains_key(&key) {
            return true;
        }
        if self.known.contains_key(&self.r.language.opposite(self.r.s, key)) {
            return false;
        }
        match self.r.language.view(self.r.s, f) {
            View::True | View::Other => true,
            View::False => false,
            View::Same(_, f) => self.may_hold(f),
            View::Both(parts) => parts.into_iter().all(|p| self.may_hold(p.1)),
            View::Either(pairs) => pairs.into_iter().all(|parts| parts.into_iter().any(|p| self.may_hold(p.1))),
            View::Atom(_, a) => match a.relation {
                Relation::Equal => self.satisfied(&a, false) && self.satisfied(&a, true),
                Relation::Different => {
                    let less = Atom { relation: Relation::Less, ..a };
                    self.satisfied(&less, false) || self.satisfied(&less, true)
                }
                _ => self.satisfied(&a, false),
            },
        }
    }

    fn satisfied(&mut self, a: &Atom, reversed: bool) -> bool {
        let Some(mut i) = self.r.inequality(a, reversed) else { return true };
        for x in &mut i.row {
            x.0 = self.variable(x.0);
        }
        self.work += i.row.len() as u64 + 1;
        self.simplex.satisfies(&i)
    }
}

/// The facts that a refutation uses directly.
pub fn uses(r: &Refutation) -> Vec<Id> {
    match r {
        Refutation::False(i) => vec![*i],
        Refutation::Clash(i, j) => vec![*i, *j],
        Refutation::Sum(s) => s.iter().map(|s| s.fact).collect(),
    }
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}
