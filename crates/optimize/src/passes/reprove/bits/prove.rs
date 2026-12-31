//! Proofs that a field of a word equals its normal form.
//!
//! In HOL a sum is `p1 # (p2 # (.. # word 0))` with # for `word_xor`, and a
//! product is `f1 & (f2 & (.. & word_not (word 0)))`. Each list has its end, so
//! that lists of any length are merged by the same rules.

use super::language::Language;
use super::normal::{step, Field, Form, Node, Normal, Part, Scope, Step, View, ONES, ZERO};
use super::rules::Rules;
use super::Goal;
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::{FastMap, FastSet};
use inspect::{Result, Rule, Term, Thm, Tm, Ty};
use std::cmp::Ordering;

#[derive(Default)]
pub struct Prover {
    /// proofs that two fields are equal
    equal: FastMap<(Field, Field), Equation>,
    /// parts of normal forms as terms
    parts: FastMap<Part, Tm>,
}

/// Proofs that fields equal their normal forms, in one scope.
#[derive(Default)]
pub struct Comparison {
    pub scope: Scope,
    proofs: FastMap<Field, Equation>,
}

/// The two kinds of lists: sums and products.
#[derive(Clone, Copy, PartialEq, Eq)]
enum List {
    Sum,
    Product,
}

impl List {
    fn operator(self) -> &'static str {
        match self {
            List::Sum => "word_xor",
            List::Product => "word_and",
        }
    }
}

/// What the steps of one proof have in common.
pub struct Place<'a, 'p> {
    pub s: &'a mut Steps<'p>,
    pub rules: &'a mut Rules,
    pub l: &'a Language,
    pub n: &'a mut Normal,
    /// the comparison that opens everything
    pub whole: &'a mut Comparison,
}

impl Prover {
    /// Proves `left = right` from the normal forms of all fields.
    pub fn goal(&mut self, at: &mut Place, g: &Goal) -> Result<Thm> {
        let width = at.l.width(at.s, g.left).ok_or("not a word")?;
        if g.fields.len() == 1 {
            return self.same(at, g.left, g.right, View { start: 0, width, turn: 0 });
        }
        let index = |at: &Place, t: Tm| at.l.index(at.s, t).ok_or("not a word");
        let ty = index(at, g.left)?;
        let words = [("x", g.left), ("y", g.right)];
        let mut all = at.rules.law(at.s, "G_NONE", &[("N", ty)], &words, &[], &[])?.thm.ok_or("no theorem")?;
        for &(start, width) in &g.fields {
            let field = self.same(at, g.left, g.right, View { start, width, turn: 0 })?;
            let k = {
                let to = at.s.equation(field)?.to;
                index(at, to)?
            };
            let premises = [at.rules.size(at.s, k)?, at.rules.sum(at.s, start, width)?, all, field];
            let e = at.rules.law(
                at.s,
                "G_NEXT",
                &[("N", ty), ("K", k)],
                &words,
                &[("a", start), ("k", width), ("c", start + width)],
                &premises,
            )?;
            all = e.thm.ok_or("no theorem")?;
        }
        let premises = [at.rules.size(at.s, ty)?, all];
        at.rules.law(at.s, "G_ALL", &[("N", ty)], &words, &[("n", width)], &premises)?.thm.ok_or_else(|| "no theorem".into())
    }

    fn same(&mut self, at: &mut Place, left: Tm, right: Tm, v: View) -> Result<Thm> {
        self.equal(at, (left, v), (right, v))?.thm.ok_or_else(|| "both sides are the same".into())
    }

    /// Proves that two fields are equal which have the same normal form.
    pub fn equal(&mut self, at: &mut Place, x: Field, y: Field) -> Result<Equation> {
        if x == y {
            return Ok(Equation::same(at.rules.field(at.s, at.l, x.0, x.1)?));
        }
        if let Some(&e) = self.equal.get(&(x, y)) {
            return Ok(e);
        }
        // Many fields of a word are compared with those of another one: first
        // without the rotation of x, then as parts of the largest equal ones.
        let e = if x.1.turn > 0 {
            self.turned(at, x, y)?
        } else if let Some((all_x, all_y)) = at.around(x, y) {
            let e = self.equal(at, all_x, all_y)?;
            let e = at.rules.within(at.s, e, View { start: x.1.start - all_x.1.start, ..x.1 })?;
            let (a, b) = (self.part_of(at, all_x, x)?, self.part_of(at, all_y, y)?);
            let a = at.s.sym(a)?;
            at.s.chain(&[a, e, b])?
        } else {
            self.opened(at, x, y)?
        };
        self.equal.insert((x, y), e);
        Ok(e)
    }

    /// The same for fields the first of which is rotated.
    fn turned(&mut self, at: &mut Place, x: Field, y: Field) -> Result<Equation> {
        let View { width, turn, .. } = x.1;
        let back = |(t, v): Field| (t, v.turned(width - turn));
        let e = self.equal(at, back(x), back(y))?;
        let e = at.rules.rotate(at.s, e, turn)?;
        if back(y).1.turn == 0 {
            return Ok(e);
        }
        // y is rotated twice
        let (once, _) = operand(at.s, e.to)?;
        let twice = at.rules.step(at.s, at.l, once, View { start: 0, width, turn })?;
        at.s.trans(e, twice)
    }

    /// The part `y` of a field `x` of the same word, as a part of the field.
    fn part_of(&mut self, at: &mut Place, x: Field, y: Field) -> Result<Equation> {
        let t = at.rules.field(at.s, at.l, x.0, x.1)?;
        let v = View { start: y.1.start - x.1.start, ..y.1 };
        if t == x.0 {
            return Ok(Equation::same(at.rules.field(at.s, at.l, t, v)?));
        }
        at.rules.step(at.s, at.l, t, v)
    }

    /// The same by the normal forms of both, in a scope that opens little.
    fn opened(&mut self, at: &mut Place, x: Field, y: Field) -> Result<Equation> {
        match at.compare(x, y) {
            Some(scope) => self.by_forms(at, &mut Comparison { scope, ..Comparison::default() }, x, y),
            None => {
                let mut whole = std::mem::take(at.whole);
                let e = self.by_forms(at, &mut whole, x, y);
                *at.whole = whole;
                e
            }
        }
    }

    fn by_forms(&mut self, at: &mut Place, c: &mut Comparison, x: Field, y: Field) -> Result<Equation> {
        let (a, b) = (self.field(at, c, x)?, self.field(at, c, y)?);
        let b = at.s.sym(b)?;
        at.s.trans(a, b)
    }

    /// A field equals its normal form.
    pub fn field(&mut self, at: &mut Place, c: &mut Comparison, x: Field) -> Result<Equation> {
        if let Some(&e) = c.proofs.get(&x) {
            return Ok(e);
        }
        let e = match c.scope.atom(x) {
            Some(atom) => {
                let e = self.equal(at, x, atom)?;
                let end = self.law(at, "X_END", &[("x", e.to)], &[])?;
                at.s.trans(e, end)?
            }
            None => self.look(at, c, x)?,
        };
        c.proofs.insert(x, e);
        Ok(e)
    }

    fn look(&mut self, at: &mut Place, c: &mut Comparison, (t, v): Field) -> Result<Equation> {
        let e = at.rules.step(at.s, at.l, t, v)?;
        let step = step(at.s, at.l, t, v).map_err(|_| STOPPED)?;
        let (a, b, op) = match step {
            Step::Zero | Step::Ones => return Ok(e),
            Step::None => {
                let end = self.law(at, "X_END", &[("x", e.to)], &[])?;
                return at.s.trans(e, end);
            }
            Step::Field(x, w) => {
                let rest = self.field(at, c, (x, w))?;
                return at.s.trans(e, rest);
            }
            Step::Not(a) => {
                let (f, a) = (self.field(at, c, (a, v))?, at.form(c, a, v)?);
                let f = self.complement(at, f)?;
                let last = self.not(at, a, f.to)?;
                return at.s.chain(&[e, f, last]);
            }
            Step::Xor(a, b) => (a, b, "word_xor"),
            Step::And(a, b) => (a, b, "word_and"),
            Step::Or(a, b) => (a, b, "word_or"),
        };
        if op == "word_and" {
            let mut zero = |t| at.n.field(at.s, at.l, &mut c.scope, (t, v)) == Ok(ZERO);
            if zero(a) || zero(b) {
                let product = self.nothing(at, c, a, b, v)?;
                return at.s.trans(e, product);
            }
        }
        let (x, y) = (self.field(at, c, (a, v))?, self.field(at, c, (b, v))?);
        let (a, b) = (at.form(c, a, v)?, at.form(c, b, v)?);
        let name = op;
        let op = at.rules.operator(at.s, op, x.from, y.from)?;
        let both = at.s.binary(op, x, y)?;
        let ty = at.s.type_of(e.from);
        match name {
            "word_xor" => {
                let sum = self.add(at, a, b, ty)?;
                at.s.chain(&[e, both, sum])
            }
            "word_and" => {
                let product = self.multiply(at, a, b, ty)?;
                at.s.chain(&[e, both, product])
            }
            _ => {
                // x | y = ~(~x & ~y)
                let or = self.law(at, "N_OR", &[("x", x.to), ("y", y.to)], &[])?;
                let (x, y) = (self.inverted(at, x.to)?, self.inverted(at, y.to)?);
                let (x, y) = (self.not(at, a, x)?, self.not(at, b, y)?);
                let op = at.rules.operator(at.s, "word_and", x.from, y.from)?;
                let and = at.s.binary(op, x, y)?;
                let (a, b) = (at.n.not(a), at.n.not(b));
                let product = self.multiply(at, a, b, ty)?;
                let and = at.s.trans(and, product)?;
                let and = self.complement(at, and)?;
                let form = at.n.and(a, b).map_err(|_| STOPPED)?;
                let last = self.not(at, form, and.to)?;
                at.s.chain(&[e, both, or, and, last])
            }
        }
    }

    /// The product of the fields of `a` and `b` is zero, because one of them is.
    fn nothing(&mut self, at: &mut Place, c: &mut Comparison, a: Tm, b: Tm, v: View) -> Result<Equation> {
        let left = at.n.field(at.s, at.l, &mut c.scope, (a, v)) == Ok(ZERO);
        let (zero, other) = if left { (a, b) } else { (b, a) };
        let zero = self.field(at, c, (zero, v))?;
        let other = at.rules.field(at.s, at.l, other, v)?;
        let same = Equation::same(other);
        let (x, y, law) = if left { (zero, same, "A_ZERO_LEFT") } else { (same, zero, "A_ZERO") };
        let op = at.rules.operator(at.s, "word_and", x.from, y.from)?;
        let both = at.s.binary(op, x, y)?;
        let last = self.law(at, law, &[("x", other)], &[])?;
        at.s.trans(both, last)
    }

    /// From x = y: ~x = ~y.
    fn complement(&mut self, at: &mut Place, e: Equation) -> Result<Equation> {
        let (from, to) = (self.inverted(at, e.from)?, self.inverted(at, e.to)?);
        let Some(th) = e.thm else { return Ok(Equation::same(from)) };
        let Term::App { fun, .. } = at.s.term(from) else { return Err("not a complement".into()) };
        let op = at.s.refl(fun)?;
        let thm = Some(at.s.infer(Rule::Comb, &[op, th])?);
        Ok(Equation { from, to, thm })
    }

    /// `word_not x`
    fn inverted(&self, at: &mut Place, x: Tm) -> Result<Tm> {
        let ty = at.s.type_of(x);
        let ty = at.s.fun_ty(ty, ty);
        let name = at.s.name("word_not");
        let op = at.s.constant(name, ty)?;
        Ok(at.s.app(op, x))
    }

    /// Uses a law about words of one type.
    fn law(&mut self, at: &mut Place, name: &'static str, words: &[(&str, Tm)], premises: &[Equation]) -> Result<Equation> {
        let ty = at.l.index(at.s, words.first().ok_or("no words")?.1).ok_or("not a word")?;
        let premises: Vec<Thm> = premises.iter().filter_map(|e| e.thm).collect();
        at.rules.law(at.s, name, &[("N", ty)], words, &[], &premises)
    }

    // ---- normal forms ----

    /// The normal form as a word of type `ty`.
    pub fn term(&mut self, at: &mut Place, a: Form, ty: Ty) -> Result<Tm> {
        let (inverted, parts) = at.n.parts(a);
        let t = self.list(at, List::Sum, &parts, ty)?;
        if inverted {
            self.inverted(at, t)
        } else {
            Ok(t)
        }
    }

    fn part(&mut self, at: &mut Place, p: Part, ty: Ty) -> Result<Tm> {
        if let Some(&t) = self.parts.get(&p) {
            return Ok(t);
        }
        let t = match at.n.part(p).clone() {
            Node::Atom(t, v) => at.rules.field(at.s, at.l, t, v)?,
            Node::Product(factors) => self.list(at, List::Product, &factors, ty)?,
            Node::Sum(..) => return Err("a sum is no part".into()),
        };
        self.parts.insert(p, t);
        Ok(t)
    }

    fn element(&mut self, at: &mut Place, kind: List, e: u32, ty: Ty) -> Result<Tm> {
        match kind {
            List::Sum => self.part(at, e, ty),
            List::Product => self.term(at, e, ty),
        }
    }

    fn list(&mut self, at: &mut Place, kind: List, elements: &[u32], ty: Ty) -> Result<Tm> {
        let zero = at.rules.zero(at.s, ty)?;
        let mut t = if kind == List::Sum { zero } else { self.inverted(at, zero)? };
        let op = at.rules.operator(at.s, kind.operator(), t, t)?;
        for &e in elements.iter().rev() {
            let e = self.element(at, kind, e, ty)?;
            let f = at.s.app(op, e);
            t = at.s.app(f, t);
        }
        Ok(t)
    }

    /// `~x` as a normal form, where `x` is the form `a` and `t` is `~x`.
    fn not(&mut self, at: &mut Place, a: Form, t: Tm) -> Result<Equation> {
        let Term::App { arg, .. } = at.s.term(t) else { return Err("not a complement".into()) };
        match at.s.term(arg) {
            Term::App { arg: x, .. } if at.n.parts(a).0 => self.law(at, "N_NOT", &[("x", x)], &[]),
            _ => Ok(Equation::same(t)),
        }
    }

    /// The sum of two normal forms.
    fn add(&mut self, at: &mut Place, a: Form, b: Form, ty: Ty) -> Result<Equation> {
        let ((m, xs), (n, ys)) = (at.n.parts(a), at.n.parts(b));
        let e = self.merge(at, List::Sum, &xs, &ys, ty)?;
        let law = match (m, n) {
            (false, false) => return Ok(e),
            (true, false) => "N_LEFT",
            (false, true) => "N_RIGHT",
            (true, true) => "N_BOTH",
        };
        let (x, y) = (self.list(at, List::Sum, &xs, ty)?, self.list(at, List::Sum, &ys, ty)?);
        self.law(at, law, &[("x", x), ("y", y), ("z", e.to)], &[e])
    }

    /// The product of two normal forms.
    fn multiply(&mut self, at: &mut Place, a: Form, b: Form, ty: Ty) -> Result<Equation> {
        let (x, y) = (self.term(at, a, ty)?, self.term(at, b, ty)?);
        if a == ZERO {
            return self.law(at, "A_ZERO_LEFT", &[("x", y)], &[]);
        }
        if b == ZERO {
            return self.law(at, "A_ZERO", &[("x", x)], &[]);
        }
        let (x, xs) = self.factors(at, a, x)?;
        let (y, ys) = self.factors(at, b, y)?;
        let op = at.rules.operator(at.s, "word_and", x.from, y.from)?;
        let both = at.s.binary(op, x, y)?;
        let product = self.merge(at, List::Product, &xs, &ys, ty)?;
        let end = match at.n.and(a, b).map_err(|_| STOPPED)? {
            ONES => Equation::same(product.to),
            f if at.n.factors(f)[..] == [f] => {
                let x = self.term(at, f, ty)?;
                self.law(at, "A_ONES", &[("x", x)], &[])?
            }
            _ => self.law(at, "X_END", &[("x", product.to)], &[])?,
        };
        at.s.chain(&[both, product, end])
    }

    /// The form `a`, which is `t`, as a list of factors.
    fn factors(&mut self, at: &mut Place, a: Form, t: Tm) -> Result<(Equation, Vec<Form>)> {
        let factors = at.n.factors(a);
        if a == ONES {
            return Ok((Equation::same(t), vec![]));
        }
        let e = if factors[..] == [a] {
            self.law(at, "A_END", &[("x", t)], &[])?
        } else {
            let ty = at.s.type_of(t);
            let x = self.list(at, List::Product, &factors, ty)?;
            self.law(at, "X_ZERO", &[("x", x)], &[])?
        };
        Ok((e, factors.to_vec()))
    }

    /// The sum or product of two sorted lists, as a sorted list.
    fn merge(&mut self, at: &mut Place, kind: List, xs: &[u32], ys: &[u32], ty: Ty) -> Result<Equation> {
        let [left, right, both, end, end_left] = match kind {
            List::Sum => ["X_LEFT", "X_RIGHT", "X_BOTH", "X_ZERO", "X_ZERO_LEFT"],
            List::Product => ["A_LEFT", "A_RIGHT", "A_BOTH", "A_ONES", "A_ONES_LEFT"],
        };
        // the pairs of rests, from the whole lists to where one is empty
        let (mut i, mut j) = (0, 0);
        let mut steps = vec![];
        while i < xs.len() && j < ys.len() {
            let order = xs[i].cmp(&ys[j]);
            steps.push((order, i, j));
            i += order.is_le() as usize;
            j += order.is_ge() as usize;
        }
        let (mut x, mut y) = (self.list(at, kind, &xs[i..], ty)?, self.list(at, kind, &ys[j..], ty)?);
        let mut e = if i == xs.len() { self.law(at, end_left, &[("x", y)], &[])? } else { self.law(at, end, &[("x", x)], &[])? };
        let op = at.rules.operator(at.s, kind.operator(), x, y)?;
        for (order, i, j) in steps.into_iter().rev() {
            let a = self.element(at, kind, xs[i].min(ys[j]), ty)?;
            let law = match order {
                Ordering::Less => left,
                Ordering::Greater => right,
                Ordering::Equal => both,
            };
            e = self.law(at, law, &[("a", a), ("x", x), ("y", y), ("z", e.to)], &[e])?;
            let f = at.s.app(op, a);
            if order.is_le() {
                x = at.s.app(f, x);
            }
            if order.is_ge() {
                y = at.s.app(f, y);
            }
        }
        Ok(e)
    }
}

/// The arguments x and y of `f x y`.
fn operand(s: &Steps, t: Tm) -> Result<(Tm, Tm)> {
    let Term::App { fun, arg: y } = s.term(t) else { return Err("no arguments".into()) };
    let Term::App { arg: x, .. } = s.term(fun) else { return Err("no arguments".into()) };
    Ok((x, y))
}

const STOPPED: &str = "a field from different places";

/// Words that consist of more fields are opened at once.
const MAX_FIELDS: usize = 1 << 14;

impl Place<'_, '_> {
    fn form(&mut self, c: &mut Comparison, t: Tm, v: View) -> Result<Form> {
        self.n.field(self.s, self.l, &mut c.scope, (t, v)).map_err(|_| STOPPED.into())
    }

    /// The normal form if everything is opened.
    fn whole(&mut self, x: Field) -> Option<Form> {
        self.n.field(self.s, self.l, &mut self.whole.scope, x).ok()
    }

    /// A scope in which two equal fields have the same normal form, and which
    /// opens little: fields with the same bits that occur on both sides stay
    /// atoms where that is possible. None if everything has to be opened.
    fn compare(&mut self, x: Field, y: Field) -> Option<Scope> {
        let (xs, ys) = (self.below(x)?, self.below(y)?);
        let forms: FastSet<Form> = xs.iter().map(|x| x.1 .0).collect();
        // the first field with a form stands for the others
        let mut common: FastMap<Form, (Field, u32)> =
            ys.iter().rev().filter(|y| forms.contains(&y.1 .0)).map(|&(y, (f, turn))| (f, (y, turn))).collect();
        while !common.is_empty() {
            let atom = |&(x, (f, turn)): &(Field, (Form, u32))| {
                let &((t, v), first) = common.get(&f)?;
                Some((x, (t, v.turned(v.width - first + turn))))
            };
            let mut scope = Scope::new(xs.iter().chain(&ys).filter_map(atom).collect());
            let mut form = |x| self.n.field(self.s, self.l, &mut scope, x).ok();
            let (a, b) = (form(x)?, form(y)?);
            if a == b {
                return Some(scope);
            }
            let number = common.len();
            for atom in self.n.differences(a, b) {
                let f = self.whole(atom)?;
                common.remove(&self.n.still(f).0);
            }
            if common.len() == number {
                return None;
            }
        }
        None
    }

    /// The largest fields around two equal ones that are equal as well.
    fn around(&mut self, x: Field, y: Field) -> Option<(Field, Field)> {
        if x.1.turn > 0 || y.1.turn > 0 {
            return None;
        }
        let above = |x: Field| Some(self.l.width(self.s, x.0)? - x.1.end());
        let (below, above) = (x.1.start.min(y.1.start), above(x)?.min(above(y)?));
        if below + above == 0 {
            return None;
        }
        let wider = |(t, v): Field| (t, View { start: v.start - below, width: v.width + below + above, turn: 0 });
        let (x, y) = (wider(x), wider(y));
        (self.whole(x)? == self.whole(y)?).then_some((x, y))
    }

    /// The fields that one gets to from `x` by opening it, with their normal
    /// forms as [`Normal::still`] gives them. Leaves out those that are zero, or
    /// one atom. None if they are too many.
    fn below(&mut self, x: Field) -> Option<Vec<(Field, (Form, u32))>> {
        let (mut todo, mut seen, mut all) = (vec![x], FastSet::default(), vec![]);
        while let Some((t, v)) = todo.pop() {
            let parts = match step(self.s, self.l, t, v).ok()? {
                Step::Xor(a, b) | Step::And(a, b) | Step::Or(a, b) => [Some((a, v)), Some((b, v))],
                Step::Not(a) => [Some((a, v)), None],
                Step::Field(x, w) => [Some((x, w)), None],
                Step::Zero | Step::Ones | Step::None => [None, None],
            };
            for x in parts.into_iter().flatten() {
                if seen.insert(x) {
                    if let Some(f) = self.whole(x) {
                        todo.push(x);
                        if f != ZERO && f != ONES && !self.n.is_atom(f) {
                            all.push((x, self.n.still(f)));
                        }
                    }
                }
            }
            if seen.len() > MAX_FIELDS {
                return None;
            }
        }
        Some(all)
    }
}
