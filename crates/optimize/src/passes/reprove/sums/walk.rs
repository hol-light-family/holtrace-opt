//! Sorts a long sum in one walk.

use super::ring::{Monomial, Ring, Shape};
use super::rules::{Case, MinusCase, Prover, Second, Spot, SumCase};
use crate::passes::reprove::steps::Equation;
use inspect::util::FastMap;
use inspect::{Result, Tm};

/// If there would be more lists than this, they are merged first: every step
/// at a list has to name the lists before it.
const MAX_LISTS: usize = 24;

/// Where each kind of summand goes, and the form it should have there.
#[derive(Default)]
pub struct Order {
    places: FastMap<u64, u32>,
    forms: FastMap<u64, Tm>,
}

impl Order {
    /// The order of the summands of `t`, if it is a sum of different
    /// monomials, bracketed to the right. The number 0 has no summands.
    pub fn of(p: &mut Prover, g: &Ring, t: Tm) -> Option<Order> {
        let mut order = Order::default();
        let mut rest = (t != g.zero).then_some(t);
        while let Some(t) = rest {
            let first;
            (first, rest) = match p.shape(g, t) {
                Shape::Add(a, b) => (a, Some(b)),
                _ => (t, None),
            };
            let m = p.monomial(g, first).filter(|m| !m.is_zero())?;
            let place = order.places.len() as u32;
            if order.places.insert(m.kind, place).is_some() {
                return None;
            }
            order.forms.insert(m.kind, first);
        }
        Some(order)
    }

    /// The place of a kind; a new one goes to the end.
    fn place(&mut self, kind: u64) -> u32 {
        let end = self.places.len() as u32;
        *self.places.entry(kind).or_insert(end)
    }

    fn form(&self, kind: u64) -> Option<Tm> {
        self.forms.get(&kind).copied()
    }
}

/// A summand in a list.
#[derive(Clone, Copy)]
struct Item {
    term: Tm,
    kind: u64,
    /// the sum of this summand and all behind it in the list
    sum: Tm,
}

/// What moving a term e into the lists has proved. S and S' are the sums of
/// all lists before and after.
enum Moved {
    /// e = t, and t + S is S'
    Summand(Equation),
    /// e + S = S'
    Sum(Equation),
}

/// A walk through a sum from right to left. It multiplies every summand out
/// and puts it in front of a list in which it comes first; the lists are
/// merged at the end. So a summand is touched once or twice, however deep it
/// is nested.
///
/// The lists are sorted by `order`, and their sum is
/// `lists[n-1] + (lists[n-2] + (.. + lists[0]))`: a new list goes to the
/// front, which needs no proof. A summand joins the list with the smallest
/// first element that is not smaller, as in patience sorting; so there are no
/// more lists than the longest falling sequence of places on the way.
pub struct Walk<'w, 'p, 'a> {
    p: &'w mut Prover<'p, 'a>,
    g: &'w Ring,
    order: Order,
    /// first summands at the end of the vectors
    lists: Vec<Vec<Item>>,
    /// `sums[i]` is `lists[i] + (.. + lists[0])`
    sums: Vec<Tm>,
    /// After the first summand the sum of no lists is 0, before it is absent.
    started: bool,
    ranges: FastMap<(Tm, u64), Option<(u32, u32)>>,
    /// see `sorted_from`
    sorted: FastMap<Tm, Option<u32>>,
}

impl<'w, 'p, 'a> Walk<'w, 'p, 'a> {
    pub fn new(p: &'w mut Prover<'p, 'a>, g: &'w Ring, order: Order) -> Self {
        Walk { p, g, order, lists: vec![], sums: vec![], started: false, ranges: FastMap::default(), sorted: FastMap::default() }
    }

    /// Proves e = the sum of its summands in order, without 0. Kinds that the
    /// order does not have are added to it as they come, from the left.
    pub fn sort(&mut self, e: Tm) -> Result<Equation> {
        self.lists.clear();
        self.sums.clear();
        self.started = false;
        self.range(e, Monomial::ONE.kind)?;
        let moved = self.add(None, e)?;
        let walked = self.whole(moved, None)?;
        let merged = self.merge()?;
        self.p.trans(walked, merged)
    }

    /// The sum of all lists.
    fn state(&self) -> Option<Tm> {
        self.sums.last().copied().or(self.started.then_some(self.g.zero))
    }

    /// Recomputes the sums from list `i` on.
    fn update(&mut self, i: usize) {
        self.sums.truncate(i);
        for list in &self.lists[i..] {
            let Some(first) = list.last() else { continue };
            let sum = match self.sums.last() {
                None => first.sum,
                Some(&below) => self.g.plus(self.p, first.sum, below),
            };
            self.sums.push(sum);
        }
        self.started = true;
    }

    /// The equation e [+ S] = S'.
    fn whole(&mut self, moved: Moved, before: Option<Tm>) -> Result<Equation> {
        match moved {
            Moved::Summand(e) => self.p.inside(self.g, None, e, before),
            Moved::Sum(e) => Ok(e),
        }
    }

    // ---- the walk ----

    /// Moves the summands of [c *] e into the lists, for a monomial c.
    fn add(&mut self, c: Option<Tm>, e: Tm) -> Result<Moved> {
        if let Some(m) = self.p.monomial(self.g, e) {
            return self.add_monomial(c, e, m);
        }
        if c.is_none() && self.lists.len() < MAX_LISTS && self.sorted_from(e).is_some() {
            return self.add_list(e);
        }
        match self.p.shape(self.g, e) {
            Shape::Add(a, b) => self.add_sum(c, a, b),
            Shape::Mul(a, b) => self.add_product(c, a, b),
            Shape::Sub(a, b) => self.add_minus(c, a, Some(b)),
            Shape::Neg(a) => self.add_minus(c, a, None),
            _ => Err("not a sum of monomials".into()),
        }
    }

    fn add_monomial(&mut self, c: Option<Tm>, e: Tm, m: Monomial) -> Result<Moved> {
        let g = self.g;
        let before = self.state();
        if m.is_zero() {
            let zero = self.vanish(c, e)?;
            let Some(s) = before else {
                self.started = true;
                return Ok(Moved::Summand(zero));
            };
            let zero = self.p.inside(g, None, zero, before)?;
            let rest = self.p.zero_add(g, s)?;
            return Ok(Moved::Sum(self.p.trans(zero, rest)?));
        }
        let kind = m.kind.wrapping_add(self.kind(c));
        let form = self.order.form(kind);
        let summand = match c {
            Some(c) => self.p.product(g, c, e, form)?,
            None => Equation::same(e),
        };
        let last = self.p.reform(g, summand.to, form)?;
        let summand = self.p.trans(summand, last)?;
        let pushed = self.push(summand.to, kind)?;
        if pushed.thm.is_none() {
            return Ok(Moved::Summand(summand));
        }
        let summand = self.p.inside(g, None, summand, before)?;
        Ok(Moved::Sum(self.p.trans(summand, pushed)?))
    }

    fn add_sum(&mut self, c: Option<Tm>, a: Tm, b: Tm) -> Result<Moved> {
        let (g, v, kind) = (self.g, self.g.vars, self.kind(c));
        // S grows to the left, so b goes first, except if a comes behind it
        let swapped = match (self.range(a, kind)?, self.range(b, kind)?) {
            (Some(a), Some(b)) => b.1 < a.0,
            _ => false,
        };
        let (outer, inner) = if swapped { (b, a) } else { (a, b) };
        let before = self.state();
        let first = self.add(c, inner)?;
        let first = self.whole(first, before)?;
        let second = self.add(c, outer)?;
        if c.is_none() && before.is_none() && !swapped {
            // no law is needed
            return Ok(Moved::Sum(match second {
                Moved::Summand(e) => self.p.binary(g.add, e, first)?,
                Moved::Sum(e) => {
                    let first = self.p.binary(g.add, Equation::same(outer), first)?;
                    self.p.trans(first, e)?
                }
            }));
        }
        let (kind, e) = match second {
            Moved::Summand(e) | Moved::Sum(e) if e.thm.is_none() => (Second::None, e),
            Moved::Summand(e) => (Second::Summand, e),
            Moved::Sum(e) => (Second::Sum, e),
        };
        let case = SumCase { factor: c.is_some(), rest: before.is_some(), swapped, first: first.thm.is_some(), second: kind };
        let rule = self.p.derived(g, Case::Sum(case))?;
        let pairs = [(v.a, Some(a)), (v.b, Some(b)), (v.k, c), (v.r, before), (v.s, Some(first.to)), (v.t, Some(e.to)), (v.l, Some(e.to))];
        Ok(Moved::Sum(self.p.apply(rule, &pairs, &[first, e])?))
    }

    fn add_product(&mut self, c: Option<Tm>, a: Tm, b: Tm) -> Result<Moved> {
        let g = self.g;
        let (swapped, d, sum) = match (self.p.monomial(g, a), self.p.monomial(g, b)) {
            (Some(_), _) => (false, a, b),
            (_, Some(_)) => (true, b, a),
            _ => return Err("a product of two sums".into()),
        };
        if c.is_none() && !swapped {
            return self.add(Some(d), sum);
        }
        let before = self.state();
        // [c *] d = j, and j * sum [+ S] = S'
        let j = match c {
            Some(c) => self.p.product(g, c, d, None)?,
            None => Equation::same(d),
        };
        let moved = self.add(Some(j.to), sum)?;
        let whole = self.whole(moved, before)?;
        Ok(Moved::Sum(self.p.factor(g, c, (swapped, d, sum), before, j, whole)?))
    }

    /// Moves a - b, or -- a if there is no b.
    fn add_minus(&mut self, c: Option<Tm>, a: Tm, b: Option<Tm>) -> Result<Moved> {
        let (g, v) = (self.g, self.g.vars);
        let before = self.state();
        let plus = self.p.minus_form(g, a, b)?;
        let moved = self.add(c, plus)?;
        let whole = self.whole(moved, before)?;
        let case = MinusCase { difference: b.is_some(), factor: c.is_some(), rest: before.is_some(), sum: whole.thm.is_some() };
        let rule = self.p.derived(g, Case::Minus(case))?;
        let pairs = [(v.a, Some(a)), (v.b, b), (v.k, c), (v.r, before), (v.l, Some(whole.to))];
        Ok(Moved::Sum(self.p.apply(rule, &pairs, &[whole])?))
    }

    /// [c *] e = 0 for a product e with a factor 0.
    fn vanish(&mut self, c: Option<Tm>, e: Tm) -> Result<Equation> {
        let g = self.g;
        if let Some(c) = c {
            let zero = self.vanish(None, e)?;
            let zero = self.p.inside(g, Some(c), zero, None)?;
            let law = self.p.mul_zero(g, c)?;
            return self.p.trans(zero, law);
        }
        if e == g.zero {
            return Ok(Equation::same(e));
        }
        match self.p.shape(g, e) {
            Shape::Mul(a, b) if self.p.monomial(g, b).is_some_and(Monomial::is_zero) => self.vanish(Some(a), b),
            Shape::Mul(a, b) => {
                let comm = self.p.mul_comm(g, a, b)?;
                let zero = self.vanish(Some(b), a)?;
                self.p.trans(comm, zero)
            }
            Shape::Neg(a) => {
                let e = self.p.minus(g, a, None)?;
                let zero = self.vanish(None, e.to)?;
                self.p.trans(e, zero)
            }
            _ => self.p.evaluate(g, e).and_then(|e| if e.to == g.zero { Ok(e) } else { Err("0 in another form".into()) }),
        }
    }

    /// The kind of the factor c.
    fn kind(&mut self, c: Option<Tm>) -> u64 {
        c.and_then(|c| self.p.monomial(self.g, c)).unwrap_or(Monomial::ONE).kind
    }

    /// The first and the last place of the summands of e, after a
    /// multiplication by a factor of the given kind. None if all are 0.
    fn range(&mut self, e: Tm, kind: u64) -> Result<Option<(u32, u32)>> {
        if let Some(&r) = self.ranges.get(&(e, kind)) {
            return Ok(r);
        }
        let g = self.g;
        let r = match (self.p.monomial(g, e), self.p.shape(g, e)) {
            (Some(m), _) => (!m.is_zero()).then(|| self.order.place(m.kind.wrapping_add(kind))).map(|p| (p, p)),
            (_, Shape::Add(a, b) | Shape::Sub(a, b)) => match (self.range(a, kind)?, self.range(b, kind)?) {
                (Some(a), Some(b)) => Some((a.0.min(b.0), a.1.max(b.1))),
                (a, b) => a.or(b),
            },
            (_, Shape::Neg(a)) => self.range(a, kind)?,
            (_, Shape::Mul(a, b)) => match (self.p.monomial(g, a), self.p.monomial(g, b)) {
                (Some(m), _) => self.range(b, m.kind.wrapping_add(kind))?,
                (_, Some(m)) => self.range(a, m.kind.wrapping_add(kind))?,
                _ => return Err("a product of two sums".into()),
            },
            _ => return Err("not a sum of monomials".into()),
        };
        self.ranges.insert((e, kind), r);
        Ok(r)
    }

    // ---- the lists ----

    /// The place of the first summand if e is a sum that is bracketed to the
    /// right, in order and with all summands in their final form.
    fn sorted_from(&mut self, e: Tm) -> Option<u32> {
        if let Some(&p) = self.sorted.get(&e) {
            return p;
        }
        let (first, rest) = match self.p.shape(self.g, e) {
            Shape::Add(a, b) => (a, Some(b)),
            _ => (e, None),
        };
        let place = self.p.monomial(self.g, first).filter(|m| !m.is_zero()).and_then(|m| {
            let good = self.order.form(m.kind).is_none_or(|w| self.p.alpha_eq(w, first));
            good.then(|| self.order.place(m.kind))
        });
        let place = match (place, rest) {
            (Some(p), Some(rest)) => self.sorted_from(rest).is_some_and(|q| p < q).then_some(p),
            (p, _) => p,
        };
        self.sorted.insert(e, place);
        place
    }

    /// Makes the sorted sum e a new list. e + S is the new state, unless S is
    /// 0.
    fn add_list(&mut self, e: Tm) -> Result<Moved> {
        let after_zero = self.started && self.lists.is_empty();
        let mut items = vec![];
        let mut rest = Some(e);
        while let Some(sum) = rest {
            let term;
            (term, rest) = match self.p.shape(self.g, sum) {
                Shape::Add(a, b) => (a, Some(b)),
                _ => (sum, None),
            };
            let kind = self.p.monomial(self.g, term).unwrap_or(Monomial::ONE).kind;
            items.push(Item { term, kind, sum });
        }
        items.reverse();
        self.lists.push(items);
        self.update(self.lists.len() - 1);
        Ok(if after_zero { Moved::Sum(self.p.add_zero(self.g, e)?) } else { Moved::Summand(Equation::same(e)) })
    }

    /// The place of the first summand of list `i`.
    fn first_place(&mut self, i: usize) -> u32 {
        self.lists[i].last().map_or(u32::MAX, |x| self.order.place(x.kind))
    }

    /// The spot of list `i`, and terms for the variables that stand for the
    /// other lists.
    fn spot(&mut self, i: usize) -> (Spot, Vec<(Tm, Option<Tm>)>) {
        let mut pairs = vec![(self.g.vars.r, i.checked_sub(1).map(|j| self.sums[j]))];
        for (j, list) in self.lists[i + 1..].iter().rev().enumerate() {
            let h = self.p.list_var(self.g, j);
            pairs.push((h, list.last().map(|x| x.sum)));
        }
        (Spot { above: self.lists.len() - 1 - i, below: i > 0 }, pairs)
    }

    /// Moves the summand t into the lists: t + S = S'.
    fn push(&mut self, t: Tm, kind: u64) -> Result<Equation> {
        let (g, v, n) = (self.g, self.g.vars, self.lists.len());
        let single = Item { term: t, kind, sum: t };
        if n == 0 && self.started {
            // S is 0
            self.lists.push(vec![single]);
            self.update(0);
            return self.p.add_zero(g, t);
        }
        let place = self.order.place(kind);
        let list = (0..n).map(|i| (self.first_place(i), i)).filter(|x| x.0 >= place).min();
        let Some((q, i)) = list else {
            if n == MAX_LISTS {
                // t + S = t + L for the merged list L
                let merged = self.merge()?;
                let e = self.p.binary(g.add, Equation::same(t), merged)?;
                let pushed = self.push(t, kind)?;
                return self.p.trans(e, pushed);
            }
            self.lists.push(vec![single]);
            self.update(n);
            return Ok(Equation::same(self.sums[n]));
        };
        let (spot, mut pairs) = self.spot(i);
        let list = &mut self.lists[i];
        if q > place {
            let behind = list.last().map(|x| x.sum);
            let sum = behind.map_or(t, |a| g.plus(self.p, t, a));
            list.push(Item { term: t, kind, sum });
            self.update(i);
            if n == 1 {
                return Ok(Equation::same(sum));
            }
            pairs.extend([(v.x, Some(t)), (v.a, behind)]);
            let rule = self.p.derived(g, Case::Insert(spot))?;
            return self.p.apply(rule, &pairs, &[]);
        }
        // t and the first summand are of the same kind
        let first = list.pop().ok_or("an empty list")?.term;
        let tail = list.last().map(|x| x.sum);
        let form = self.order.form(kind);
        let sum = self.p.sum(g, t, first, form)?;
        let last = self.p.reform(g, sum.to, form)?;
        let sum = self.p.trans(sum, last)?;
        let zero = sum.to == g.zero;
        if !zero {
            let all = tail.map_or(sum.to, |a| g.plus(self.p, sum.to, a));
            list.push(Item { term: sum.to, kind, sum: all });
        }
        if list.is_empty() {
            self.lists.remove(i);
        }
        self.update(i);
        if n == 1 && tail.is_none() {
            return Ok(sum);
        }
        pairs.extend([(v.x, Some(t)), (v.y, Some(first)), (v.z, Some(sum.to)), (v.v, tail)]);
        let rule = self.p.derived(g, Case::Combine { spot, tail: tail.is_some(), zero })?;
        self.p.apply(rule, &pairs, &[sum])
    }

    /// Merges the lists: S = the only list that is left.
    fn merge(&mut self) -> Result<Equation> {
        let (g, v) = (self.g, self.g.vars);
        // take the first summands off, in order, until one list is left
        let mut taken = vec![];
        while self.lists.len() > 1 {
            let first = (0..self.lists.len()).map(|i| (self.first_place(i), i)).min();
            let i = first.map_or(0, |x| x.1);
            let (spot, mut pairs) = self.spot(i);
            let first = self.lists[i].pop().ok_or("an empty list")?;
            let tail = self.lists[i].last().map(|x| x.sum);
            if tail.is_none() {
                self.lists.remove(i);
            }
            self.update(i);
            pairs.extend([(v.x, Some(first.term)), (v.v, tail)]);
            taken.push((first, spot, tail.is_some(), pairs));
        }
        // and put them back in front of it, the last one first
        let mut e = Equation::same(self.state().ok_or("no summand")?);
        for (first, spot, tail, mut pairs) in taken.into_iter().rev() {
            // from S - x = L: S = x + L
            let split = if spot.above == 0 && !tail {
                // S is x + (S - x) as it stands
                self.p.binary(g.add, Equation::same(first.term), e)?
            } else {
                let rule = self.p.derived(g, Case::Take { spot, tail, changed: e.thm.is_some() })?;
                pairs.push((v.s, Some(e.to)));
                self.p.apply(rule, &pairs, &[e])?
            };
            // x + L = L'
            let pushed = self.push(first.term, first.kind)?;
            e = self.p.trans(split, pushed)?;
        }
        Ok(e)
    }
}
