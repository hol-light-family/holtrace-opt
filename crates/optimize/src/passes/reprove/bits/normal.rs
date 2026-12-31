//! Normal forms for the bits of a word.
//!
//! Operators that move bits are followed down to the terms below them, so a
//! field of a word becomes a combination of fields of other terms, the atoms.
//! What is left are sums (`word_xor`), products (`word_and`) and complements.
//! The normal form is a sum modulo 2, sorted and without equal parts; a part is
//! an atom or a sorted product of such sums. Products are not multiplied out,
//! which could make them exponentially larger. So two words can have the same
//! bits and different normal forms, for example `x & (y ^ z)` and
//! `(x & y) ^ (x & z)`.

use super::language::{Language, Shape};
use super::literals::digit;
use inspect::util::{FastMap, FastSet};
use inspect::{Terms, Tm};
use std::cmp::Ordering;
use std::rc::Rc;

/// A field of a word: `width` bits from the bit `start` on, rotated to the
/// left by `turn`. So the bit i of the field is the bit
/// `start + (i - turn) % width` of the word.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct View {
    pub start: u32,
    pub width: u32,
    pub turn: u32,
}

impl View {
    pub fn end(self) -> u32 {
        self.start + self.width
    }
    pub fn from(self, start: u32) -> View {
        View { start, ..self }
    }
    pub fn turned(self, by: u32) -> View {
        View { turn: (self.turn + by) % self.width, ..self }
    }
    /// The place in the field where the word's bit `at` goes, which lies
    /// inside. If that is the first place, the field wraps around somewhere
    /// else.
    fn cut(self, at: u32) -> Stop {
        let i = (at - self.start + self.turn) % self.width;
        Stop::Cut(if i == 0 { self.turn } else { i })
    }
}

/// A word and the bits of it that a field has.
pub type Field = (Tm, View);

/// Why a field has no normal form.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// The bits before this one and those from it on come from different
    /// places.
    Cut(u32),
    TooLarge,
}

/// How a field of a term comes from its parts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// the same field of each part
    Xor(Tm, Tm),
    And(Tm, Tm),
    Or(Tm, Tm),
    Not(Tm),
    /// a field of one part
    Field(Tm, View),
    Zero,
    Ones,
    /// The term is an atom.
    None,
}

/// Looks at the outermost operator of `t`.
pub fn step(k: &Terms, l: &Language, t: Tm, v: View) -> Result<Step, Stop> {
    let shape = l.shape(k, t);
    let Some(width) = l.width(k, t) else { return Ok(Step::None) };
    let whole = v.width == width;
    if let Some((x, turn)) = l.rotation(k, shape, width) {
        if whole {
            return Ok(Step::Field(x, v.turned(turn)));
        }
        let start = (v.start + width - turn) % width;
        return if start + v.width <= width { Ok(Step::Field(x, v.from(start))) } else { Err(v.cut(turn)) };
    }
    // the field of a word that has `length` bits of `x` from `start` on, and
    // zeros above
    let part = |x: Tm, start: u32, length: u32| {
        let Some(n) = l.width(k, x) else { return Ok(Step::None) };
        let length = length.min(n.saturating_sub(start));
        if v.end() <= length {
            Ok(Step::Field(x, v.from(start + v.start)))
        } else if v.start < length {
            Err(v.cut(length))
        } else if whole {
            Ok(Step::None)
        } else {
            Ok(Step::Zero)
        }
    };
    match shape {
        Shape::Xor(a, b) => Ok(Step::Xor(a, b)),
        Shape::And(a, b) => Ok(Step::And(a, b)),
        Shape::Or(a, b) => Ok(Step::Or(a, b)),
        Shape::Not(a) => Ok(Step::Not(a)),
        Shape::Subword(x, start, length) => part(x, start, length),
        Shape::Ushr(x, by) => part(x, by, width),
        Shape::Zx(x) => part(x, 0, width),
        Shape::Shl(..) | Shape::Twice(_) => {
            let (x, by) = match shape {
                Shape::Shl(x, by) => (x, by),
                Shape::Twice(x) => (x, 1),
                _ => unreachable!(),
            };
            match (v.start.cmp(&by), v.end() <= by) {
                _ if whole && (by == 0 || by >= width) => Ok(Step::None),
                (_, true) => Ok(Step::Zero),
                (Ordering::Less, _) => Err(v.cut(by)),
                _ => Ok(Step::Field(x, v.from(v.start - by))),
            }
        }
        Shape::Join(high, low) => {
            let (Some(h), Some(n)) = (l.width(k, high), l.width(k, low)) else { return Ok(Step::None) };
            if whole && width <= n || width > h + n {
                Ok(Step::None)
            } else if high == low && v.width == n && v.start > 0 && v.start < n {
                Ok(Step::Field(low, v.from(0).turned(n - v.start)))
            } else if v.end() <= n {
                Ok(Step::Field(low, v))
            } else if v.start < n {
                Err(v.cut(n))
            } else {
                Ok(Step::Field(high, v.from(v.start - n)))
            }
        }
        Shape::Duplicate(x) => {
            let Some(n) = l.width(k, x).filter(|&n| n < width) else { return Ok(Step::None) };
            let start = v.start % n;
            if start + v.width <= n {
                Ok(Step::Field(x, v.from(start)))
            } else {
                Err(v.cut(v.start + n - start))
            }
        }
        Shape::Literal(_) if l.is_zero(k, t) => Ok(Step::Zero),
        Shape::Literal(n) if l.literals => {
            let Some(digits) = l.literal(k, n) else { return Ok(Step::None) };
            let one = digit(&digits, v.start);
            match (v.start..v.end()).find(|&i| digit(&digits, i) != one) {
                Some(at) => Err(v.cut(at)),
                None if one => Ok(Step::Ones),
                None if whole => Ok(Step::None),
                None => Ok(Step::Zero),
            }
        }
        Shape::Rol(..) | Shape::Ror(..) | Shape::Literal(_) | Shape::Atom => Ok(Step::None),
    }
}

/// The number of a normal form.
pub type Form = u32;

/// A part of a sum, by its number.
pub type Part = u32;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Node {
    Atom(Tm, View),
    /// of at least two forms
    Product(Rc<[Form]>),
    /// a sum of atoms and products, inverted or not
    Sum(bool, Rc<[Part]>),
}

pub const ZERO: Form = 0;
pub const ONES: Form = 1;

/// Sums with more parts than this are left alone.
const MAX_PARTS: usize = 1 << 12;

/// The normal forms seen so far.
pub struct Normal {
    nodes: Vec<Node>,
    numbers: FastMap<Node, u32>,
    turned: FastMap<(Form, u32), Form>,
}

/// Normal forms of fields, and how far fields are opened for them.
#[derive(Default)]
pub struct Scope {
    /// Fields that count as atoms although one could open them. Another field
    /// with the same bits stands for each.
    atoms: FastMap<Field, Field>,
    forms: FastMap<Field, Result<Form, Stop>>,
}

impl Scope {
    pub fn new(atoms: FastMap<Field, Field>) -> Scope {
        Scope { atoms, forms: FastMap::default() }
    }

    /// The atom that stands for this field, if it is not opened.
    pub fn atom(&self, x: Field) -> Option<Field> {
        self.atoms.get(&x).copied()
    }
}

impl Normal {
    pub fn new() -> Normal {
        let mut n = Normal { nodes: vec![], numbers: FastMap::default(), turned: FastMap::default() };
        assert_eq!(n.sum(false, vec![]), ZERO);
        assert_eq!(n.sum(true, vec![]), ONES);
        n
    }

    fn number(&mut self, n: Node) -> u32 {
        if let Some(&i) = self.numbers.get(&n) {
            return i;
        }
        let i = self.nodes.len() as u32;
        self.nodes.push(n.clone());
        self.numbers.insert(n, i);
        i
    }

    pub fn part(&self, p: Part) -> &Node {
        &self.nodes[p as usize]
    }

    /// Is the form inverted, and the parts of the sum.
    pub fn parts(&self, a: Form) -> (bool, Rc<[Part]>) {
        match &self.nodes[a as usize] {
            Node::Sum(inverted, parts) => (*inverted, parts.clone()),
            _ => unreachable!("not the number of a form"),
        }
    }

    /// The factors of a form that is one product, else the form itself.
    pub fn factors(&self, a: Form) -> Rc<[Form]> {
        if let (false, parts) = self.parts(a) {
            if let [only] = parts[..] {
                if let Node::Product(factors) = self.part(only) {
                    return factors.clone();
                }
            }
        }
        Rc::new([a])
    }

    fn sum(&mut self, inverted: bool, parts: Vec<Part>) -> Form {
        self.number(Node::Sum(inverted, parts.into()))
    }

    pub fn atom(&mut self, t: Tm, v: View) -> Form {
        let a = self.number(Node::Atom(t, v));
        self.sum(false, vec![a])
    }

    pub fn not(&mut self, a: Form) -> Form {
        let (inverted, parts) = self.parts(a);
        self.number(Node::Sum(!inverted, parts))
    }

    pub fn xor(&mut self, a: Form, b: Form) -> Result<Form, Stop> {
        let ((m, x), (n, y)) = (self.parts(a), self.parts(b));
        let parts = merge(&x, &y, false);
        if parts.len() > MAX_PARTS {
            return Err(Stop::TooLarge);
        }
        Ok(self.sum(m != n, parts))
    }

    pub fn and(&mut self, a: Form, b: Form) -> Result<Form, Stop> {
        if a == ZERO || b == ZERO {
            return Ok(ZERO);
        }
        let ones = |f: &[Form]| f.iter().copied().filter(|&f| f != ONES).collect::<Vec<_>>();
        let factors = merge(&ones(&self.factors(a)), &ones(&self.factors(b)), true);
        if factors.len() > MAX_PARTS {
            return Err(Stop::TooLarge);
        }
        Ok(self.product(factors))
    }

    pub fn product(&mut self, factors: Vec<Form>) -> Form {
        match factors[..] {
            [] => ONES,
            [only] => only,
            _ => {
                let p = self.number(Node::Product(factors.into()));
                self.sum(false, vec![p])
            }
        }
    }

    /// The form of the same field, rotated by `by` more.
    fn turned(&mut self, a: Form, by: u32) -> Form {
        if by == 0 {
            return a;
        }
        if let Some(&f) = self.turned.get(&(a, by)) {
            return f;
        }
        let (inverted, parts) = self.parts(a);
        let turn = |p: &Part| match self.part(*p).clone() {
            Node::Product(factors) => {
                let mut factors: Vec<Form> = factors.iter().map(|&f| self.turned(f, by)).collect();
                factors.sort_unstable();
                self.number(Node::Product(factors.into()))
            }
            Node::Atom(t, v) => self.number(Node::Atom(t, v.turned(by))),
            Node::Sum(..) => *p,
        };
        let mut parts: Vec<Part> = parts.iter().map(turn).collect();
        parts.sort_unstable();
        let f = self.sum(inverted, parts);
        self.turned.insert((a, by), f);
        f
    }

    /// The form in which the first atom is not rotated, and by how much it has
    /// to be rotated to give `a`. So forms that differ only by a rotation have
    /// the same one, mostly: several fields of a word can be the first atom.
    pub fn still(&mut self, a: Form) -> (Form, u32) {
        let first = self.atoms(self.parts(a).1.to_vec()).into_iter().min_by_key(|&(t, v)| (t, v.start, v.turn));
        match first {
            Some((_, v)) => (self.turned(a, (v.width - v.turn) % v.width), v.turn),
            None => (a, 0),
        }
    }

    /// Is the form just one atom?
    pub fn is_atom(&self, a: Form) -> bool {
        match self.parts(a) {
            (false, parts) => matches!(parts[..], [only] if matches!(self.part(only), Node::Atom(..))),
            _ => false,
        }
    }

    /// The atoms of what only one of two forms has.
    pub fn differences(&self, a: Form, b: Form) -> Vec<Field> {
        self.atoms(merge(&self.parts(a).1, &self.parts(b).1, false))
    }

    /// All atoms of some parts.
    fn atoms(&self, mut todo: Vec<Part>) -> Vec<Field> {
        let (mut atoms, mut seen) = (vec![], FastSet::default());
        while let Some(p) = todo.pop() {
            if !seen.insert(p) {
                continue;
            }
            match self.part(p) {
                &Node::Atom(t, v) => atoms.push((t, v)),
                Node::Product(factors) => todo.extend(factors.iter().flat_map(|&f| self.parts(f).1.to_vec())),
                Node::Sum(..) => {}
            }
        }
        atoms
    }

    /// The normal form of a field.
    pub fn field(&mut self, k: &Terms, l: &Language, scope: &mut Scope, x: Field) -> Result<Form, Stop> {
        if let Some(&f) = scope.forms.get(&x) {
            return f;
        }
        let f = match scope.atom(x) {
            Some((t, v)) => Ok(self.atom(t, v)),
            None => self.look(k, l, scope, x),
        };
        scope.forms.insert(x, f);
        f
    }

    fn look(&mut self, k: &Terms, l: &Language, scope: &mut Scope, (t, v): Field) -> Result<Form, Stop> {
        match step(k, l, t, v)? {
            Step::Xor(a, b) => {
                let (a, b) = both(self.field(k, l, scope, (a, v)), self.field(k, l, scope, (b, v)))?;
                self.xor(a, b)
            }
            Step::And(a, b) => match (self.field(k, l, scope, (a, v)), self.field(k, l, scope, (b, v))) {
                // whatever the other factor is
                (Ok(ZERO), _) | (_, Ok(ZERO)) => Ok(ZERO),
                (a, b) => {
                    let (a, b) = both(a, b)?;
                    self.and(a, b)
                }
            },
            Step::Or(a, b) => {
                let (a, b) = both(self.field(k, l, scope, (a, v)), self.field(k, l, scope, (b, v)))?;
                let (a, b) = (self.not(a), self.not(b));
                let f = self.and(a, b)?;
                Ok(self.not(f))
            }
            Step::Not(a) => {
                let a = self.field(k, l, scope, (a, v))?;
                Ok(self.not(a))
            }
            Step::Field(x, w) => self.field(k, l, scope, (x, w)),
            Step::Zero => Ok(ZERO),
            Step::Ones => Ok(ONES),
            Step::None => Ok(self.atom(t, v)),
        }
    }
}

/// Both forms, or the lower one of two cuts. The bits above it may be zero
/// because of one side, whatever the other one is.
fn both(a: Result<Form, Stop>, b: Result<Form, Stop>) -> Result<(Form, Form), Stop> {
    match (a, b) {
        (Err(Stop::Cut(a)), Err(Stop::Cut(b))) => Err(Stop::Cut(a.min(b))),
        (a, b) => Ok((a?, b?)),
    }
}

/// Merges two sorted lists. What is in both stays once, or not at all.
fn merge(x: &[u32], y: &[u32], keep: bool) -> Vec<u32> {
    let mut all = Vec::with_capacity(x.len() + y.len());
    let (mut i, mut j) = (0, 0);
    while i < x.len() && j < y.len() {
        let order = x[i].cmp(&y[j]);
        if order != Ordering::Equal || keep {
            all.push(x[i].min(y[j]));
        }
        i += order.is_le() as usize;
        j += order.is_ge() as usize;
    }
    all.extend(&x[i..]);
    all.extend(&y[j..]);
    all
}
