//! Proves that a nested term is congruent to a sum with reduced coefficients.
//!
//! The sum has the same shape as the term: `a + z * (b + y * c)` becomes
//! `a * 1 + (b * z + c * z')` with z' = z * y mod n. So a sum of two parts
//! only costs something for the coefficients of a part with a factor. For
//! each kind of node there is one derived rule over variables, and each node
//! uses it with one INST and one cut for each premise ([`super::nodes`]).

use super::connect::{Connection, ConnectionKey};
use super::facts::Facts;
use super::language::{binary, unary, Reader, UNIT};
use super::nodes::NodeRule;
use super::sides::{Side, Step};
use crate::passes::reprove::steps::Steps;
use inspect::util::FastMap;
use inspect::{Result, Thm, Tm};
use std::rc::Rc;

/// Shapes of sums are numbered: a leaf `x * c`, a leaf `c`, or a sum.
pub(super) type Shape = u32;
pub(super) const LEAF: Shape = 0;
pub(super) const CONSTANT: Shape = 1;

/// A summand `atom * factor`, where the factor has this value.
#[derive(Clone, Copy)]
pub struct Leaf {
    pub atom: Tm,
    pub value: u64,
    /// the literal `&value`, or another closed term
    pub factor: Tm,
}

/// A sum of leaves with reduced coefficients.
pub struct Form {
    pub shape: Shape,
    /// atom (or UNIT) and coefficient, from left to right
    pub leaves: Vec<Leaf>,
    pub term: Tm,
    /// `t == term` for the term t that was read; None if t is `term`
    pub thm: Option<Thm>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct SideKey {
    pub(super) steps: Vec<Step>,
    pub(super) shape: Shape,
    /// 0: the core is a variable, 1: it is the sum itself, 2: there is a proof
    pub(super) core: u8,
}

/// left side, right side and whether it is a difference
pub(super) type Key = (SideKey, Option<(SideKey, bool)>);

pub struct Forms {
    pub facts: Facts,
    pub(super) shapes: Vec<(Shape, Shape, usize)>,
    shape_ids: FastMap<(Shape, Shape), Shape>,
    pub(super) rules: FastMap<Key, Rc<NodeRule>>,
    memo: FastMap<Tm, Rc<Form>>,
    /// conjunctions of equations
    pub(super) conjunctions: FastMap<Vec<Thm>, Thm>,
    pub(super) connections: FastMap<ConnectionKey, Rc<Connection>>,
    vars: FastMap<(char, char, usize), Tm>,
    pub atoms: Vec<Tm>,
}

pub type Named = FastMap<Tm, (Tm, Thm)>;

impl Forms {
    pub fn new(facts: Facts) -> Forms {
        Forms {
            facts,
            shapes: vec![(0, 0, 1), (0, 0, 1)],
            shape_ids: FastMap::default(),
            rules: FastMap::default(),
            memo: FastMap::default(),
            conjunctions: FastMap::default(),
            connections: FastMap::default(),
            vars: FastMap::default(),
            atoms: vec![],
        }
    }

    pub(super) fn var(&mut self, s: &mut Steps, side: char, kind: char, i: usize) -> Tm {
        let int = self.facts.l.int;
        *self.vars.entry((side, kind, i)).or_insert_with(|| {
            let name = s.name(&format!("{side}{kind}{i}"));
            s.var(name, int)
        })
    }

    /// The variable for the i-th atom of a term.
    pub fn atom_var(&mut self, s: &mut Steps, i: usize) -> Tm {
        let v = self.var(s, 'v', '_', i);
        if self.atoms.len() <= i {
            self.atoms.push(v);
        }
        v
    }

    fn sum_shape(&mut self, a: Shape, b: Shape) -> Shape {
        let size = self.shapes[a as usize].2 + self.shapes[b as usize].2;
        let shapes = &mut self.shapes;
        *self.shape_ids.entry((a, b)).or_insert_with(|| {
            shapes.push((a, b, size));
            shapes.len() as u32 - 1
        })
    }

    pub(super) fn size(&self, a: Shape) -> usize {
        self.shapes[a as usize].2
    }

    /// The sum of this shape with the given leaves.
    pub(super) fn build(&self, s: &mut Steps, shape: Shape, leaves: &[Tm]) -> Tm {
        if shape <= CONSTANT {
            return leaves[0];
        }
        let (a, b, _) = self.shapes[shape as usize];
        let n = self.size(a);
        let (x, y) = (self.build(s, a, &leaves[..n]), self.build(s, b, &leaves[n..]));
        self.facts.l.binary(s, self.facts.l.add, x, y)
    }

    fn literal_leaf(&self, s: &mut Steps, atom: Tm, value: u64) -> Leaf {
        Leaf { atom, value, factor: self.facts.l.make_literal(s, value) }
    }

    pub(super) fn leaf(&self, s: &mut Steps, atom: Tm, c: Tm) -> Tm {
        if atom == UNIT {
            c
        } else {
            self.facts.l.binary(s, self.facts.l.mul, atom, c)
        }
    }

    fn form(&self, s: &mut Steps, shape: Shape, leaves: Vec<Leaf>, thm: Option<Thm>) -> Rc<Form> {
        let terms: Vec<Tm> = leaves.iter().map(|x| self.leaf(s, x.atom, x.factor)).collect();
        let term = self.build(s, shape, &terms);
        Rc::new(Form { shape, leaves, term, thm })
    }

    /// The form of a term. It is made for the term with variables for the
    /// atoms, numbered in the order in which they occur, so that parts which
    /// differ only in their atoms have one proof.
    pub fn read(&mut self, s: &mut Steps, r: &mut Reader, named: &Named, t: Tm) -> Result<Rc<Form>> {
        if let Some(f) = self.memo.get(&t) {
            return Ok(f.clone());
        }
        let mut atoms = vec![];
        let general = {
            let mut places: FastMap<Tm, Tm> = FastMap::default();
            let mut atom = |f: &mut Forms, s: &mut Steps, a: Tm| {
                *places.entry(a).or_insert_with(|| {
                    let v = f.atom_var(s, atoms.len());
                    atoms.push(a);
                    v
                })
            };
            self.replace_atoms(s, r, named, t, &mut FastMap::default(), &mut atom)
        };
        let f = if general == t {
            self.read_new(s, r, named, t)?
        } else {
            let g = self.read(s, r, named, general)?;
            let back: FastMap<Tm, Tm> = (0..atoms.len()).map(|i| (self.atom_var(s, i), atoms[i])).collect();
            let leaves = g.leaves.iter().map(|x| Leaf { atom: back.get(&x.atom).copied().unwrap_or(x.atom), ..*x }).collect();
            let thm = match g.thm {
                None => None,
                Some(th) => {
                    let pairs: Vec<(Tm, Tm)> = (0..atoms.len()).map(|i| (self.atoms[i], atoms[i])).collect();
                    Some(s.use_rule(th, &pairs, &[])?)
                }
            };
            self.form(s, g.shape, leaves, thm)
        };
        self.memo.insert(t, f.clone());
        Ok(f)
    }

    fn read_new(&mut self, s: &mut Steps, r: &mut Reader, named: &Named, t: Tm) -> Result<Rc<Form>> {
        let l = self.facts.l;
        if let Some(x) = self.reduced_leaf(s, r, named, t) {
            return Ok(self.form(s, LEAF, vec![x], None));
        }
        if let Some(v) = r.scalar(s, named, t) {
            let x = self.literal_leaf(s, UNIT, v);
            let f = self.form(s, CONSTANT, vec![x], None);
            let thm = if f.term == t { None } else { Some(self.facts.scalar(s, r, named, t)?) };
            return Ok(Rc::new(Form { thm, shape: f.shape, leaves: f.leaves.clone(), term: f.term }));
        }
        if let Some(x) = r.remainder(s, t) {
            let f = self.read(s, r, named, x)?;
            // x == x rem n, reversed
            let e = self.facts.law(s, "C_REM", &[("x", x)], &[])?;
            let mut thm = self.facts.law(s, "C_SYM", &[("x", x), ("y", t)], &[e])?;
            if let Some(th) = f.thm {
                thm = self.facts.law(s, "C_TRANS", &[("x", t), ("y", x), ("z", f.term)], &[thm, th])?;
            }
            return Ok(Rc::new(Form { shape: f.shape, leaves: f.leaves.clone(), term: f.term, thm: Some(thm) }));
        }
        let (sides, minus) = if let Some((x, y)) = binary(s, l.add, t) {
            (vec![self.side(s, r, named, x), self.side(s, r, named, y)], false)
        } else if let Some((x, y)) = binary(s, l.sub, t) {
            let (a, mut b) = (self.side(s, r, named, x), self.side(s, r, named, y));
            b.steps.insert(0, Step::Neg);
            (vec![a, b], true)
        } else {
            let a = self.side(s, r, named, t);
            if a.core == t {
                // an atom
                let thm = self.facts.law(s, "C_VAR1", &[("x", t)], &[])?;
                let x = self.literal_leaf(s, t, 1);
                return Ok(self.form(s, LEAF, vec![x], Some(thm)));
            }
            (vec![a], false)
        };
        self.combine(s, r, named, t, &sides, minus)
    }

    fn side(&self, s: &Steps, r: &mut Reader, named: &Named, t: Tm) -> Side {
        self.facts.side(s, r, named, t, |r, t| self.reduced_leaf(s, r, named, t).is_some())
    }

    /// `x * &c` with an atom x and c below the modulus is a form already. A
    /// power of the known number or a remainder is left as it is, too.
    fn reduced_leaf(&self, s: &Steps, r: &mut Reader, named: &Named, t: Tm) -> Option<Leaf> {
        let l = self.facts.l;
        let (x, y) = binary(s, l.mul, t)?;
        let value = match l.literal(s, y) {
            Some(c) => c,
            None => {
                if r.remainder(s, y).is_none() {
                    r.power(s, y).filter(|x| Some(x.0) == r.base)?;
                }
                r.scalar(s, named, y)?
            }
        };
        let fits = value > 0 && value < self.facts.n && r.scalar(s, named, x).is_none() && self.is_atom(s, r, x);
        fits.then_some(Leaf { atom: x, value, factor: y })
    }

    fn is_atom(&self, s: &Steps, r: &Reader, t: Tm) -> bool {
        let l = &self.facts.l;
        [l.add, l.sub, l.mul].iter().all(|&op| binary(s, op, t).is_none()) && unary(s, l.neg, t).is_none() && r.remainder(s, t).is_none()
    }

    /// The form of t = sides[0] + sides[1], or a difference, or sides[0].
    fn combine(&mut self, s: &mut Steps, r: &mut Reader, named: &Named, t: Tm, sides: &[Side], minus: bool) -> Result<Rc<Form>> {
        let l = self.facts.l;
        let mut keys = vec![];
        let mut parts = vec![];
        for side in sides {
            let variable = self.is_atom(s, r, side.core) && r.scalar(s, named, side.core).is_none();
            let f = if variable { None } else { Some(self.read(s, r, named, side.core)?) };
            keys.push(SideKey {
                steps: side.steps.clone(),
                shape: f.as_ref().map_or(LEAF, |f| f.shape),
                core: f.as_ref().map_or(0, |f| if f.thm.is_some() { 2 } else { 1 }),
            });
            parts.push(f);
        }
        if keys.len() == 2 && !minus && keys.iter().all(|k| k.core == 1 && k.steps.is_empty()) {
            // a sum of two forms is a form
            let parts: Vec<Rc<Form>> = parts.into_iter().flatten().collect();
            let shape = self.sum_shape(parts[0].shape, parts[1].shape);
            let leaves = parts.iter().flat_map(|f| f.leaves.iter().copied()).collect();
            return Ok(self.form(s, shape, leaves, None));
        }
        let shared = s.set_sharing(true);
        let first = keys.remove(0);
        let key = (first, keys.pop().map(|k| (k, minus)));
        let rule = self.node_rule(s, key);
        s.set_sharing(shared);
        let rule = rule?;
        let (mut pairs, mut premises) = (vec![], vec![]);
        let mut leaves: Vec<Leaf> = vec![];
        let mut shape = None;
        for ((side, f), v) in sides.iter().zip(&parts).zip(&rule.sides) {
            let mut z = 1;
            if !side.steps.is_empty() {
                let factor = self.facts.factor(s, side);
                z = r.scalar(s, named, factor).ok_or("not a literal")?;
                premises.push(self.facts.scalar(s, r, named, factor)?);
                pairs.push((v.z, l.make_literal(s, z)));
                pairs.extend(v.factors.iter().copied().zip(side.factors.iter().copied()));
            }
            if let Some(c) = v.core {
                pairs.push((c, side.core));
            }
            match f {
                None => leaves.push(self.literal_leaf(s, side.core, z)),
                Some(f) => {
                    premises.extend(f.thm);
                    for (leaf, &(x, from, to)) in f.leaves.iter().zip(&v.leaves) {
                        if leaf.atom != UNIT {
                            pairs.push((x, leaf.atom));
                        }
                        pairs.push((from, leaf.factor));
                        if side.steps.is_empty() {
                            leaves.push(*leaf);
                            continue;
                        }
                        let (d, th) = self.facts.product_with(s, r, named, z, leaf.factor)?;
                        if d == 0 {
                            return Err("a coefficient vanishes".into());
                        }
                        let new = self.literal_leaf(s, leaf.atom, d);
                        pairs.push((to, new.factor));
                        premises.push(th);
                        leaves.push(new);
                    }
                }
            }
            let part = f.as_ref().map_or(LEAF, |f| f.shape);
            shape = Some(shape.map_or(part, |x| self.sum_shape(x, part)));
        }
        premises.sort_unstable();
        premises.dedup();
        let thm = s.use_rule(rule.thm, &pairs, &premises)?;
        let f = self.form(s, shape.ok_or("no part")?, leaves, Some(thm));
        let expected = l.congruence(s, t, f.term, self.facts.modulus);
        if s.concl(thm) != expected || !s.hyps(s.hyps_id(thm)).is_empty() {
            return Err(format!("internal: {}", s.show_thm(thm, 2000)).into());
        }
        Ok(f)
    }

    pub(super) fn constants(&self, shape: Shape, out: &mut Vec<bool>) {
        if shape <= CONSTANT {
            out.push(shape == CONSTANT);
        } else {
            let (a, b, _) = self.shapes[shape as usize];
            self.constants(a, out);
            self.constants(b, out);
        }
    }
}

type AtomMap<'a> = dyn FnMut(&mut Forms, &mut Steps, Tm) -> Tm + 'a;

impl Forms {
    /// The term with other terms for its atoms.
    fn replace_atoms(&mut self, s: &mut Steps, r: &mut Reader, named: &Named, t: Tm, memo: &mut FastMap<Tm, Tm>, atom: &mut AtomMap) -> Tm {
        if r.scalar(s, named, t).is_some() {
            return t;
        }
        if let Some(&x) = memo.get(&t) {
            return x;
        }
        let l = r.l;
        let two = [l.add, l.sub, l.mul].into_iter().find_map(|op| binary(s, op, t).map(|x| (op, x)));
        let new = if let Some((op, (x, y))) = two.filter(|x| x.0 != l.mul || r.product(s, named, t).is_some()) {
            let x = self.replace_atoms(s, r, named, x, memo, atom);
            let y = self.replace_atoms(s, r, named, y, memo, atom);
            l.binary(s, op, x, y)
        } else if let Some(x) = unary(s, l.neg, t) {
            let x = self.replace_atoms(s, r, named, x, memo, atom);
            s.app(l.neg, x)
        } else if let Some(x) = r.remainder(s, t) {
            let x = self.replace_atoms(s, r, named, x, memo, atom);
            l.binary(s, l.rem, x, r.modulus)
        } else {
            atom(self, s, t)
        };
        memo.insert(t, new);
        new
    }
}
