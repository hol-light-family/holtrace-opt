//! The proofs that belong to what the search has found.

use super::forms::Form;
use super::language::{Atom, Relation, Signed, View};
use super::rational::Q;
use super::search::{uses, Fact, Id, Reader, Refutation, Source, Summand};
use crate::passes::reprove::congruence::language::app;
use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::steps::Steps;
use crate::passes::reprove::sums::{self, Prover, Ring};
use inspect::util::{FastMap, FastSet};
use inspect::{Result, Rule, Thm, Tm};
use std::rc::Rc;

const FORM: &str = "a fact has another form";

/// The laws by name, and those that are equations also from right to left.
pub struct Rules {
    laws: FastMap<String, Thm>,
    reversed: FastMap<String, Thm>,
    p: Tm,
    q: Tm,
}

const LOGIC: &[&str] = &[
    "NOT_NOT",
    "DOUBLE",
    "AND_1",
    "AND_2",
    "NOT_OR_1",
    "NOT_OR_2",
    "NOT_IMP_1",
    "NOT_IMP_2",
    "OR_1",
    "OR_2",
    "NOT_AND_1",
    "NOT_AND_2",
    "IMP_1",
    "IMP_2",
    "IFF_1",
    "IFF_2",
    "IFF_3",
    "IFF_4",
    "NOT_IFF_1",
    "NOT_IFF_2",
    "NOT_IFF_3",
    "NOT_IFF_4",
    "AND",
    "FALSE",
    "CLASH",
    "NOT",
    "CONTRA",
    "TRUE",
];

/// Equations between relations.
const CONVERSIONS: &[&str] = &["GE", "GT", "NOT_LE", "NOT_LT", "NOT_GE", "NOT_GT"];

const ARITHMETIC: &[&str] = &[
    "LT_LE", "EQ_LE", "EQ_GE", "NE_1", "NE_2", "ANTI", "ADD", "MUL", "FALSE_0", "FALSE", "LE_0", "LE", "LT_0", "LT", "LE_ALONE", "LT_ALONE",
];

/// For dense orders.
const STRICT: &[&str] = &["ADD_LT", "ADD_LE_LT", "ADD_LT_LT", "MUL_LT", "SFALSE_0", "SFALSE", "SLE_0", "SLE", "SLT_0", "SLT"];

impl Rules {
    pub fn new(laws: &Laws, s: &mut Steps, rings: &[(&str, bool)]) -> Result<Rules> {
        let mut var = |name| {
            let (name, ty) = (s.name(name), s.bool_ty);
            s.var(name, ty)
        };
        let (p, q) = (var("p"), var("q"));
        let mut r = Rules { laws: FastMap::default(), reversed: FastMap::default(), p, q };
        let mut names: Vec<String> = LOGIC.iter().map(|n| format!("B_{n}")).collect();
        for &(ring, whole) in rings {
            let more = if whole { &[][..] } else { STRICT };
            let positive: &[&str] = if ring == "num" { &[] } else { &["POS"] };
            names.extend([CONVERSIONS, ARITHMETIC, more, positive].concat().iter().map(|n| format!("{ring}_{n}")));
            for name in CONVERSIONS {
                let name = format!("{ring}_{name}");
                let Ok(th) = laws.get(s, &name) else { continue };
                let e = s.equation(th).and_then(|e| s.sym(e))?;
                r.reversed.insert(name, e.thm.ok_or(FORM)?);
            }
        }
        // laws about constants that the proof does not have are left out
        r.laws = names.into_iter().filter_map(|n| laws.get(s, &n).ok().map(|th| (n, th))).collect();
        Ok(r)
    }

    fn law(&self, name: &str) -> Result<Thm> {
        Ok(*self.laws.get(name).ok_or("no such law")?)
    }
}

/// Builds theorems for the facts of a search.
pub struct Builder<'b, 'r, 'a> {
    pub r: &'b mut Reader<'r, 'a>,
    pub rules: &'b Rules,
    pub sums: &'b mut sums::Tools,
    /// the names of the number types in the laws
    pub names: &'b [&'static str],
    pub facts: &'b [Fact],
    pub proved: FastMap<Id, Thm>,
}

/// A sum of relations: `left <= right`, or `left < right` if it is strict.
#[derive(Clone, Copy)]
struct Total {
    thm: Thm,
    left: Tm,
    right: Tm,
    strict: bool,
}

/// `op x y` as x and y.
fn operands(s: &Steps, t: Tm) -> Result<(Tm, Tm)> {
    let (f, y) = app(s, t).ok_or(FORM)?;
    let (_, x) = app(s, f).ok_or(FORM)?;
    Ok((x, y))
}

impl Builder<'_, '_, '_> {
    fn ring(&self, i: usize) -> &'static str {
        self.names[i]
    }

    /// The conclusion whose negation is the first fact.
    pub fn conclusion(&mut self, t: Tm, r: &Refutation) -> Result<Thm> {
        let th = self.opposite(0, r)?;
        self.expect(th, t)
    }

    /// `~~p` from p, if t says that.
    fn expect(&mut self, th: Thm, t: Tm) -> Result<Thm> {
        let p = self.r.s.concl(th);
        if self.r.s.alpha(p) == self.r.s.alpha(t) {
            return Ok(th);
        }
        self.r.s.use_rule(self.rules.law("B_DOUBLE")?, &[(self.rules.p, p)], &[th])
    }

    /// The theorem of a fact.
    fn fact(&mut self, id: Id) -> Result<Thm> {
        if let Some(&th) = self.proved.get(&id) {
            return Ok(th);
        }
        let facts = self.facts;
        let th = match &facts[id as usize].source {
            Source::Assumed => {
                let t = self.r.language.formula(self.r.s, facts[id as usize].formula);
                self.r.s.infer(Rule::Assume, &[t])?
            }
            Source::From(law, of) => {
                let th = self.fact(*of)?;
                self.part(law, facts[*of as usize].formula, th)?
            }
            Source::Rest(law, of, out, refutation) => {
                let th = self.fact(*of)?;
                let other = self.opposite(*out, refutation)?;
                self.other_part(law, facts[*of as usize].formula, th, other)?
            }
            Source::NotNegative(n) => {
                let View::Atom(_, a) = self.r.language.view(self.r.s, facts[id as usize].formula) else { return Err(FORM.into()) };
                let (law, v) = (self.rules.law(&format!("{}_POS", self.ring(a.ring)))?, self.r.rings[a.ring].vars.n);
                self.r.s.use_rule(law, &[(v, *n)], &[])?
            }
        };
        self.proved.insert(id, th);
        Ok(th)
    }

    /// A part of the formula `whole` by a law, from the theorem `th` for it.
    fn part(&mut self, law: &str, whole: Signed, th: Thm) -> Result<Thm> {
        if law == "B_NOT_NOT" {
            let (_, t) = app(self.r.s, whole.t).ok_or(FORM)?; // whole is ~~t
            let e = self.r.s.use_rule(self.rules.law(law)?, &[(self.rules.p, t)], &[])?;
            return self.r.s.infer(Rule::EqMp, &[e, th]);
        }
        let (x, y) = operands(self.r.s, whole.t)?;
        if let View::Atom(_, a) = self.r.language.view(self.r.s, whole) {
            let v = self.r.rings[a.ring].vars;
            let law = self.rules.law(&format!("{}_{law}", self.ring(a.ring)))?;
            return self.r.s.use_rule(law, &[(v.x, x), (v.y, y)], &[th]);
        }
        self.r.s.use_rule(self.rules.law(law)?, &[(self.rules.p, x), (self.rules.q, y)], &[th])
    }

    /// The same for a choice, where `other` says that the other part is false.
    fn other_part(&mut self, law: &str, whole: Signed, th: Thm, other: Thm) -> Result<Thm> {
        if law == "B_IFF_2" {
            return self.r.s.infer(Rule::EqMp, &[th, other]);
        }
        let part = self.part(law, whole, th)?;
        let t = self.r.s.concl(other);
        if self.uses_hypothesis(part, t) {
            return self.r.s.cut(other, part);
        }
        // the other part is `~p`, and the law asks for `~~p` instead of p
        let other = self.r.s.use_rule(self.rules.law("B_DOUBLE")?, &[(self.rules.p, t)], &[other])?;
        self.r.s.cut(other, part)
    }

    /// The opposite of the assumption `x`, from its refutation.
    fn opposite(&mut self, x: Id, r: &Refutation) -> Result<Thm> {
        if let Some(th) = self.directly(x, r)? {
            return Ok(th);
        }
        let f = self.facts[x as usize].formula;
        let no = self.falsity(r)?;
        let (from_false, p) = (self.rules.law("B_FALSE")?, self.rules.p);
        let t = self.r.language.formula(self.r.s, f);
        if !self.uses_hypothesis(no, t) {
            // the other facts contradict each other
            let o = self.r.language.opposite(self.r.s, f);
            let o = self.r.language.formula(self.r.s, o);
            return if o == self.r.language.falsity { Ok(no) } else { self.r.s.use_rule(from_false, &[(p, o)], &[no]) };
        }
        let yes = self.r.s.use_rule(from_false, &[(p, t)], &[])?;
        let e = self.r.s.infer(Rule::Deduct, &[yes, no])?;
        let law = self.rules.law(if f.positive { "B_NOT" } else { "B_CONTRA" })?;
        let law = self.r.s.use_rule(law, &[(p, f.t)], &[])?;
        self.r.s.infer(Rule::EqMp, &[law, e])
    }

    fn uses_hypothesis(&mut self, th: Thm, t: Tm) -> bool {
        let t = self.r.s.alpha(t);
        self.r.s.hyps_contain(self.r.s.hyps_id(th), t)
    }

    /// The opposite of `x` without assuming it, for relations and
    /// conjunctions.
    fn directly(&mut self, x: Id, r: &Refutation) -> Result<Option<Thm>> {
        let facts = self.facts;
        let goal = self.r.language.opposite(self.r.s, facts[x as usize].formula);
        match (self.r.language.view(self.r.s, goal), r) {
            (View::Atom(law, a), Refutation::Sum(sum)) if matches!(a.relation, Relation::AtMost | Relation::Less) => {
                let Some(rest) = self.without(sum, x) else { return Ok(None) };
                let th = self.relation(&a, &rest)?;
                let Some(law) = law else { return Ok(Some(th)) };
                // back to the form of the goal
                let (l, r) = operands(self.r.s, goal.t)?;
                let v = self.r.rings[a.ring].vars;
                let law = *self.rules.reversed.get(&format!("{}_{law}", self.ring(a.ring))).ok_or(FORM)?;
                let e = self.r.s.use_rule(law, &[(v.x, l), (v.y, r)], &[])?;
                self.r.s.infer(Rule::EqMp, &[e, th]).map(Some)
            }
            (View::Atom(_, a), _) if a.relation == Relation::Equal => {
                // `left < right` and `right < left` are both refuted
                let Some((second, out, first)) = self.second_part(x, r) else { return Ok(None) };
                let (Some(le), Some(ge)) = (self.at_most(out, &first)?, self.at_most(second, r)?) else { return Ok(None) };
                let v = self.r.rings[a.ring].vars;
                let law = self.rules.law(&format!("{}_ANTI", self.ring(a.ring)))?;
                self.r.s.use_rule(law, &[(v.x, a.left), (v.y, a.right)], &[le, ge]).map(Some)
            }
            (View::Both([(_, a), (_, b)]), _) if goal.positive => {
                // the negations of both parts are refuted
                let Some((second, out, first)) = self.second_part(x, r) else { return Ok(None) };
                let one = self.opposite(out, &first)?;
                let other = self.assuming(second, |b| b.opposite(second, r))?;
                let (p, q) = (self.r.language.formula(self.r.s, a), self.r.language.formula(self.r.s, b));
                self.r.s.use_rule(self.rules.law("B_AND")?, &[(self.rules.p, p), (self.rules.q, q)], &[one, other]).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// If `x` is a choice and the refutation uses it only through the part
    /// that is left: that part, the assumption for the other part, and the
    /// refutation of that one.
    fn second_part(&self, x: Id, r: &Refutation) -> Option<(Id, Id, Rc<Refutation>)> {
        let mut seen = FastSet::default();
        let mut todo = uses(r);
        while let Some(i) = todo.pop() {
            if i <= x || !seen.insert(i) {
                continue;
            }
            match &self.facts[i as usize].source {
                Source::Assumed | Source::NotNegative(_) => {}
                Source::From(_, of) => todo.push(*of),
                Source::Rest(_, of, out, first) if *of == x => {
                    let only = !self.escapes(r, i, x) && !self.escapes(first, i, x);
                    return only.then(|| (i, *out, first.clone()));
                }
                Source::Rest(_, of, _, r) => {
                    todo.push(*of);
                    todo.extend(uses(r));
                }
            }
        }
        None
    }

    /// The other relations of a sum in which `x` counts once.
    fn without(&self, sum: &[Summand], x: Id) -> Option<Vec<Summand>> {
        let at = sum.iter().position(|s| s.fact == x && s.factor == 1)?;
        let mut rest = sum.to_vec();
        rest.remove(at);
        (!rest.iter().any(|s| self.depends(s.fact, x))).then_some(rest)
    }

    /// `right <= left`, from a refutation of the relation `left < right`.
    fn at_most(&mut self, x: Id, r: &Refutation) -> Result<Option<Thm>> {
        let Refutation::Sum(sum) = r else { return Ok(None) };
        let View::Atom(None, a) = self.r.language.view(self.r.s, self.facts[x as usize].formula) else { return Ok(None) };
        let Some(rest) = self.without(sum, x) else { return Ok(None) };
        self.relation(&Atom { relation: Relation::AtMost, left: a.right, right: a.left, ..a }, &rest).map(Some)
    }

    /// Runs `f` while the fact `x` is an assumption.
    fn assuming<T>(&mut self, x: Id, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let before = std::mem::take(&mut self.proved);
        self.proved = before.iter().filter(|p| *p.0 < x).map(|(&i, &th)| (i, th)).collect();
        let t = self.r.language.formula(self.r.s, self.facts[x as usize].formula);
        let result = match self.r.s.infer(Rule::Assume, &[t]) {
            Ok(th) => {
                self.proved.insert(x, th);
                f(self)
            }
            Err(e) => Err(e),
        };
        self.proved = before;
        result
    }

    /// Does the proof of the fact `id` use the fact `x`?
    fn depends(&self, id: Id, x: Id) -> bool {
        self.reaches(vec![id], x, None)
    }

    /// Does the refutation use the fact `x` other than through `through`?
    fn escapes(&self, r: &Refutation, through: Id, x: Id) -> bool {
        self.reaches(uses(r), x, Some(through))
    }

    fn reaches(&self, mut todo: Vec<Id>, x: Id, except: Option<Id>) -> bool {
        let mut seen = FastSet::default();
        while let Some(i) = todo.pop() {
            if i == x {
                return true;
            }
            if i < x || Some(i) == except || !seen.insert(i) {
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

    /// `|- F` from the facts.
    fn falsity(&mut self, r: &Refutation) -> Result<Thm> {
        match r {
            Refutation::False(id) => {
                let th = self.fact(*id)?;
                if self.facts[*id as usize].formula.positive {
                    return Ok(th);
                }
                let truth = self.rules.law("B_TRUE")?;
                self.r.s.use_rule(self.rules.law("B_CLASH")?, &[(self.rules.p, self.r.language.truth)], &[truth, th])
            }
            Refutation::Clash(yes, no) => {
                let (a, b) = (self.fact(*yes)?, self.fact(*no)?);
                let p = self.r.language.formula(self.r.s, self.facts[*yes as usize].formula);
                self.r.s.use_rule(self.rules.law("B_CLASH")?, &[(self.rules.p, p)], &[a, b])
            }
            Refutation::Sum(sum) => {
                let (ring, total) = self.total(sum)?.ok_or(FORM)?;
                let g = &self.r.rings[ring];
                let (v, name) = (g.vars, self.ring(ring));
                let d = self.difference(ring, total.left, total.right)?;
                let rest = self.rest(ring, d, !total.strict)?;
                let law = match (total.strict, rest) {
                    (true, None) => "SFALSE_0",
                    (true, _) => "SFALSE",
                    (_, None) => "FALSE_0",
                    _ => "FALSE",
                };
                let right = self.with_rest(ring, total.right, rest, !total.strict)?;
                let e = self.identity(ring, total.left, right)?;
                let law = self.rules.law(&format!("{name}_{law}"))?;
                let pairs = [(v.a, total.left), (v.b, total.right), (v.p, rest.unwrap_or(v.p))];
                self.r.s.use_rule(law, &pairs, &[total.thm, e])
            }
        }
    }

    /// `left <= right` or `left < right`, from other relations.
    fn relation(&mut self, goal: &Atom, sum: &[Summand]) -> Result<Thm> {
        let (ring, l, r) = (goal.ring, goal.left, goal.right);
        let less = goal.relation == Relation::Less;
        let v = self.r.rings[ring].vars;
        let name = self.ring(ring);
        let Some((_, total)) = self.total(sum)? else {
            // `r = l + p` or `r = (l + p) + 1`
            let d = self.difference(ring, r, l)?;
            let rest = self.rest(ring, d, less)?;
            let rest = rest.unwrap_or(self.r.rings[0].zero);
            let right = self.with_rest(ring, l, Some(rest), less)?;
            let e = self.identity(ring, r, right)?;
            let law = self.rules.law(&format!("{name}_{}", if less { "LT_ALONE" } else { "LE_ALONE" }))?;
            return self.r.s.use_rule(law, &[(v.l, l), (v.r, r), (v.p, rest)], &[e]);
        };
        // r + a = (l + b) + rest [+ 1]
        let one = less && !total.strict;
        let g = &self.r.rings[ring];
        let (left, right) = (g.plus(self.r.s, r, total.left), g.plus(self.r.s, l, total.right));
        let d = self.difference(ring, left, right)?;
        let rest = self.rest(ring, d, one)?;
        let full = self.with_rest(ring, right, rest, one)?;
        let e = self.identity(ring, left, full)?;
        let law = match (less, total.strict) {
            (false, false) => "LE",
            (true, false) => "LT",
            (true, true) => "SLT",
            (false, true) => "SLE",
        };
        let law = self.rules.law(&format!("{name}_{law}{}", if rest.is_none() { "_0" } else { "" }))?;
        let pairs = [(v.a, total.left), (v.b, total.right), (v.l, l), (v.r, r), (v.p, rest.unwrap_or(v.p))];
        self.r.s.use_rule(law, &pairs, &[total.thm, e])
    }

    /// The sum of relations with their factors. None if there are none.
    fn total(&mut self, sum: &[Summand]) -> Result<Option<(usize, Total)>> {
        let mut result: Option<(usize, Total)> = None;
        for &x in sum {
            let (ring, next) = self.summand(x)?;
            let Some((_, t)) = result else {
                result = Some((ring, next));
                continue;
            };
            let g = &self.r.rings[ring];
            let v = g.vars;
            let law = match (t.strict, next.strict) {
                (false, false) => "ADD",
                (true, false) => "ADD_LT",
                (false, true) => "ADD_LE_LT",
                (true, true) => "ADD_LT_LT",
            };
            let law = self.rules.law(&format!("{}_{law}", self.ring(ring)))?;
            let (left, right) = (g.plus(self.r.s, t.left, next.left), g.plus(self.r.s, t.right, next.right));
            let d = self.d(ring);
            let pairs = [(v.a, t.left), (v.b, t.right), (v.c, next.left), (d, next.right)];
            let thm = self.r.s.use_rule(law, &pairs, &[t.thm, next.thm])?;
            result = Some((ring, Total { thm, left, right, strict: t.strict || next.strict }));
        }
        Ok(result)
    }

    /// The variable `d` of a number type.
    fn d(&mut self, ring: usize) -> Tm {
        let name = self.r.s.name("d");
        self.r.s.var(name, self.r.rings[ring].ty)
    }

    /// One relation with its factor, as `<=` or, in a dense order, `<`.
    fn summand(&mut self, x: Summand) -> Result<(usize, Total)> {
        let formula = self.facts[x.fact as usize].formula;
        let th = self.fact(x.fact)?;
        let View::Atom(law, a) = self.r.language.view(self.r.s, formula) else { return Err(FORM.into()) };
        let g = &self.r.rings[a.ring];
        let (v, name) = (g.vars, self.ring(a.ring));
        let (one, mul) = (g.one, g.mul);
        let mut thm = th;
        if let Some(law) = law {
            let (l, r) = operands(self.r.s, formula.t)?;
            let law = self.rules.law(&format!("{name}_{law}"))?;
            let e = self.r.s.use_rule(law, &[(v.x, l), (v.y, r)], &[])?;
            thm = self.r.s.infer(Rule::EqMp, &[e, thm])?;
        }
        let (mut left, mut right) = (a.left, a.right);
        let whole = self.r.language.relations(a.ring).whole;
        match a.relation {
            Relation::Equal => {
                let law = self.rules.law(&format!("{name}_{}", if x.reversed { "EQ_GE" } else { "EQ_LE" }))?;
                thm = self.r.s.use_rule(law, &[(v.x, left), (v.y, right)], &[thm])?;
                if x.reversed {
                    (left, right) = (right, left);
                }
            }
            Relation::Less if whole => {
                let law = self.rules.law(&format!("{name}_LT_LE"))?;
                let e = self.r.s.use_rule(law, &[(v.x, left), (v.y, right)], &[])?;
                thm = self.r.s.infer(Rule::EqMp, &[e, thm])?;
                left = self.r.rings[a.ring].plus(self.r.s, left, one);
            }
            _ => {}
        }
        let strict = a.relation == Relation::Less && !whole;
        if x.factor != 1 {
            let n = self.numeral(x.factor)?;
            let f = self.literal(a.ring, n);
            let pairs = [(v.n, n), (v.a, left), (v.b, right)];
            if strict {
                let (m, unit) = (self.numeral(x.factor - 1)?, self.numeral(1)?);
                let e = self.sums.numerals.sum(self.r.s, m, unit)?;
                let law = self.rules.law(&format!("{name}_MUL_LT"))?;
                let [a, b, c] = pairs;
                thm = self.r.s.use_rule(law, &[a, b, c, (v.m, m)], &[thm, e.thm.ok_or(FORM)?])?;
            } else {
                let law = self.rules.law(&format!("{name}_MUL"))?;
                thm = self.r.s.use_rule(law, &pairs, &[thm])?;
            }
            let t = self.r.s.app(mul, f);
            (left, right) = (self.r.s.app(t, left), self.r.s.app(t, right));
        }
        Ok((a.ring, Total { thm, left, right, strict }))
    }

    // ---- numbers ----

    fn numeral(&mut self, n: i128) -> Result<Tm> {
        if n < 0 {
            return Err("a negative factor".into());
        }
        let digits: Vec<bool> = (0..127).map(|i| n >> i & 1 == 1).collect();
        let d = self.r.digits;
        let t = d.write(self.r.s, &digits);
        Ok(self.r.s.app(d.numeral, t))
    }

    /// `n` or `&n`.
    fn literal(&mut self, ring: usize, n: Tm) -> Tm {
        match self.r.rings[ring].of_num {
            Some(f) => self.r.s.app(f, n),
            None => n,
        }
    }

    fn difference(&mut self, ring: usize, a: Tm, b: Tm) -> Result<Form> {
        let (a, b) = (self.r.form(ring, a).ok_or(FORM)?, self.r.form(ring, b).ok_or(FORM)?);
        Ok(a.plus(-Q::ONE, &b))
    }

    /// The number for the variable `p` of a law: what a difference is, less 1
    /// if `one`. None for 0.
    fn rest(&mut self, ring: usize, d: Form, one: bool) -> Result<Option<Tm>> {
        let c = if one { d.constant - Q::ONE } else { d.constant };
        let c = c.as_integer().filter(|&c| c >= 0).ok_or("no whole number is left")?;
        let mut terms = vec![];
        let natural = self.r.is_natural(ring);
        for &(v, q) in &d.row {
            let q = q.as_integer().filter(|&q| natural && q > 0).ok_or("a variable is left")?;
            let t = self.r.forms.variables[v as usize].term;
            let g = &self.r.rings[ring];
            terms.push(if q == 1 {
                t
            } else {
                let mul = g.mul;
                let n = self.numeral(q)?;
                let f = self.r.s.app(mul, n);
                self.r.s.app(f, t)
            });
        }
        if c > 0 {
            terms.push(self.numeral(c)?);
        }
        let mut sum = None;
        for t in terms.into_iter().rev() {
            sum = Some(match sum {
                None => t,
                Some(s) => self.r.rings[ring].plus(self.r.s, t, s),
            });
        }
        Ok(sum)
    }

    /// `t [+ rest] [+ 1]`.
    fn with_rest(&mut self, ring: usize, t: Tm, rest: Option<Tm>, one: bool) -> Result<Tm> {
        let mut t = t;
        if let Some(p) = rest {
            let p = self.literal(ring, p);
            t = self.r.rings[ring].plus(self.r.s, t, p);
        }
        if one {
            let unit = self.r.rings[ring].one;
            t = self.r.rings[ring].plus(self.r.s, t, unit);
        }
        Ok(t)
    }

    /// `a = b` for equal polynomials.
    fn identity(&mut self, ring: usize, a: Tm, b: Tm) -> Result<Thm> {
        let rings: &[Ring] = self.r.rings;
        let e = sums::prove(&mut Prover::new(self.r.s, self.sums), &rings[ring], a, b)?;
        match e.thm {
            Some(th) => Ok(th),
            None => self.r.s.refl(a),
        }
    }
}
