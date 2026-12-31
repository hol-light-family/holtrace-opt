//! The last step: two sums that differ in the order of the summands.

use super::forms::{Form, Forms, Named, Shape, CONSTANT};
use super::language::{Reader, UNIT};
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Result, Rule, Thm, Tm};
use std::rc::Rc;

/// The shapes of both sums; for each summand of the right one its place in
/// the left one, and how the two differ (1: in the atom, 2: in the factor);
/// which sides have proofs (1: the left one, 2: the right one).
pub(super) type ConnectionKey = (Shape, Shape, Vec<u32>, Vec<u8>, u8);

/// AC rearrangement and the change of the atoms, see [`Forms::connect`].
pub(super) struct Connection {
    thm: Thm,
    /// left side, right side
    ends: (Tm, Tm),
    /// for each leaf of the right sum: the coefficient, the atom there, the
    /// atom of the left sum, and the factor there
    leaves: Vec<[Tm; 4]>,
}

/// More equations between atoms than this are used as one conjunction.
const SINGLE: usize = 2;

impl Forms {
    /// `x == y` from x == f and y == g, where g has the summands of f in
    /// another order. `atoms` gives for atoms of g that f does not have the
    /// atom of f and a theorem `atom of g = atom of f`.
    pub fn connect(
        &mut self,
        s: &mut Steps,
        (r, named): (&mut Reader, &Named),
        (x, f): (Tm, &Form),
        (y, g): (Tm, &Form),
        atoms: &FastMap<Tm, (Tm, Thm)>,
    ) -> Result<Thm> {
        let place: FastMap<Tm, u32> = f.leaves.iter().enumerate().map(|(i, x)| (x.atom, i as u32)).collect();
        if f.leaves.len() != g.leaves.len() || place.len() != f.leaves.len() {
            return Err("other summands".into());
        }
        let mut order = vec![];
        let mut other = vec![];
        for x in &g.leaves {
            let a = atoms.get(&x.atom).map_or(x.atom, |x| x.0);
            let i = *place.get(&a).ok_or("other atoms")?;
            let there = f.leaves[i as usize];
            if there.value != x.value || (there.factor != x.factor && there.factor != self.facts.l.make_literal(s, x.value)) {
                return Err("other coefficients".into());
            }
            order.push(i);
            other.push((a != x.atom) as u8 + 2 * (there.factor != x.factor) as u8);
        }
        let proved = f.thm.is_some() as u8 + 2 * g.thm.is_some() as u8;
        let key = (f.shape, g.shape, order, other, proved);
        let c = match self.connections.get(&key) {
            Some(c) => c.clone(),
            None => {
                let shared = s.set_sharing(true);
                let c = self.derive_connection(s, &key);
                s.set_sharing(shared);
                let c = Rc::new(c?);
                self.connections.insert(key.clone(), c.clone());
                c
            }
        };
        let mut pairs = vec![];
        if f.thm.is_some() {
            pairs.push((c.ends.0, x));
        }
        if g.thm.is_some() {
            pairs.push((c.ends.1, y));
        }
        let mut premises: Vec<Thm> = f.thm.into_iter().chain(g.thm).collect();
        let mut equations = vec![];
        for (x, (&[vc, there, here, factor], &i)) in g.leaves.iter().zip(c.leaves.iter().zip(&key.2)) {
            let atom = x.atom;
            pairs.push((vc, f.leaves[i as usize].factor));
            if f.leaves[i as usize].factor != x.factor {
                pairs.push((factor, x.factor));
                premises.push(self.facts.scalar(s, r, named, x.factor)?);
            }
            if atom != UNIT {
                let a = atoms.get(&atom);
                pairs.push((here, a.map_or(atom, |x| x.0)));
                if let Some(a) = a.filter(|a| a.0 != atom) {
                    pairs.push((there, atom));
                    equations.push(a.1);
                }
            }
        }
        if equations.len() > SINGLE {
            premises.push(self.conjunction(s, equations)?);
        } else {
            premises.extend(equations);
        }
        s.use_rule(c.thm, &pairs, &premises)
    }

    /// `a /\ (b /\ ..)` for theorems a, b, ..
    fn conjunction(&mut self, s: &mut Steps, thms: Vec<Thm>) -> Result<Thm> {
        if let Some(&th) = self.conjunctions.get(&thms) {
            return Ok(th);
        }
        let mut th = *thms.last().ok_or("no equation")?;
        for &a in thms.iter().rev().skip(1) {
            let pairs = [(self.facts.names.bool("p"), s.concl(a)), (self.facts.names.bool("q"), s.concl(th))];
            th = s.use_rule(self.facts.rules.get("B_AND"), &pairs, &[a, th])?;
        }
        self.conjunctions.insert(thms, th);
        Ok(th)
    }

    /// The parts of the assumption `a /\ (b /\ ..)`.
    fn assume_parts(&self, s: &mut Steps, parts: &[Tm]) -> Result<Vec<Thm>> {
        let Some((&last, first)) = parts.split_last() else { return Ok(vec![]) };
        // a law about /\ shows how it is written
        let (p, q) = (self.facts.names.bool("p"), self.facts.names.bool("q"));
        let and = s.concl(self.facts.rules.get("B_AND"));
        let mut rest = vec![last];
        for &x in first.iter().rev() {
            let y = rest[rest.len() - 1];
            rest.push(s.subst(&[(p, x), (q, y)], and));
        }
        rest.reverse();
        let mut th = s.infer(Rule::Assume, &[rest[0]])?;
        let mut out = vec![];
        for (i, &x) in first.iter().enumerate() {
            let pairs = [(p, x), (q, rest[i + 1])];
            out.push(s.use_rule(self.facts.rules.get("B_AND_1"), &pairs, &[th])?);
            th = s.use_rule(self.facts.rules.get("B_AND_2"), &pairs, &[th])?;
        }
        out.push(th);
        Ok(out)
    }

    fn derive_connection(&mut self, s: &mut Steps, key: &ConnectionKey) -> Result<Connection> {
        let (from, to, order, other, proved) = key;
        let n = order.len();
        let mut constants = vec![];
        self.constants(*to, &mut constants);
        let vars: Vec<[Tm; 4]> = (0..n).map(|i| ['c', 'w', 'v', 's'].map(|kind| self.var(s, 'g', kind, i))).collect();
        // the right sum, first with the atoms of the left one
        let same: Vec<Tm> = (0..n).map(|i| self.leaf(s, if constants[i] { UNIT } else { vars[i][2] }, vars[i][0])).collect();
        let mut left = vec![0; n];
        for (i, &j) in order.iter().enumerate() {
            left[j as usize] = i;
        }
        let a = self.tree(s, *from, &left, &same);
        let b = self.tree(s, *to, &(0..n).collect::<Vec<_>>(), &same);
        let (fa, fb) = (a.term, b.term);
        let e = if fa == fb {
            Equation::same(fa)
        } else {
            let x = self.arrange(s, a, 0, n)?;
            let y = self.arrange(s, b, 0, n)?;
            let y = s.sym(y)?;
            s.trans(x, y)?
        };
        // the right sum with its own atoms
        let equations: Vec<Tm> = (0..n).filter(|&i| other[i] & 1 == 1).map(|i| s.eq(vars[i][1], vars[i][2])).collect();
        let equations = if equations.len() > SINGLE {
            self.assume_parts(s, &equations)?
        } else {
            equations.into_iter().map(|t| s.infer(Rule::Assume, &[t])).collect::<Result<_>>()?
        };
        let mut equations = equations.into_iter();
        let mut leaves = vec![];
        for i in 0..n {
            leaves.push(if other[i] & 1 == 1 {
                let h = s.equation(equations.next().ok_or("an equation")?)?;
                s.binary(self.facts.l.mul, h, Equation::same(vars[i][0]))?
            } else {
                Equation::same(same[i])
            });
        }
        let d = self.replace_leaves(s, *to, &leaves)?;
        let ends = (self.var(s, 'g', 'x', 0), self.var(s, 'g', 'y', 0));
        // x == fa = fb = d.from == y
        let d = s.sym(d)?;
        let e = s.trans(e, d)?;
        let x = if proved & 1 == 1 { ends.0 } else { e.from };
        let y = ends.1;
        let mut th = match e.thm {
            Some(th) => self.facts.law(s, "C_EQ", &[("x", e.from), ("y", e.to)], &[th])?,
            None => self.facts.law(s, "C_REFL", &[("x", e.from)], &[])?,
        };
        // the factors of the right side
        let mut end = e.to;
        if other.iter().any(|x| x & 2 == 2) {
            let mut leaves = vec![];
            for i in 0..n {
                let atom = if constants[i] { UNIT } else { vars[i][if other[i] & 1 == 1 { 1 } else { 2 }] };
                let [c, _, _, factor] = vars[i];
                leaves.push(if other[i] & 2 == 0 {
                    let t = self.leaf(s, atom, c);
                    self.facts.law(s, "C_REFL", &[("x", t)], &[])?
                } else {
                    let h = self.facts.assume_congruence(s, factor, c)?;
                    if constants[i] {
                        self.facts.law(s, "C_SYM", &[("x", factor), ("y", c)], &[h])?
                    } else {
                        self.facts.law(s, "C_GIVEN", &[("s", factor), ("c", c), ("x", atom)], &[h])?
                    }
                });
            }
            let h = self.add_leaves(s, *to, &leaves)?;
            end = self.facts.ends(s, h)?.1;
            th = self.facts.law(s, "C_TRANS", &[("x", e.from), ("y", e.to), ("z", end)], &[th, h])?;
        }
        if proved & 1 == 1 {
            let h = self.facts.assume_congruence(s, x, e.from)?;
            th = self.facts.law(s, "C_TRANS", &[("x", x), ("y", e.from), ("z", end)], &[h, th])?;
        }
        if proved & 2 == 2 {
            let h = self.facts.assume_congruence(s, y, end)?;
            let h = self.facts.law(s, "C_SYM", &[("x", y), ("y", end)], &[h])?;
            th = self.facts.law(s, "C_TRANS", &[("x", x), ("y", end), ("z", y)], &[th, h])?;
        }
        Ok(Connection { thm: th, ends, leaves: vars })
    }

    fn add_leaves(&self, s: &mut Steps, shape: Shape, leaves: &[Thm]) -> Result<Thm> {
        if shape <= CONSTANT {
            return Ok(leaves[0]);
        }
        let (a, b, _) = self.shapes[shape as usize];
        let n = self.size(a);
        let (x, y) = (self.add_leaves(s, a, &leaves[..n])?, self.add_leaves(s, b, &leaves[n..])?);
        let ((a, c), (b, d)) = (self.facts.ends(s, x)?, self.facts.ends(s, y)?);
        self.facts.law(s, "C_ADD", &[("a", a), ("c", c), ("b", b), ("d", d)], &[x, y])
    }

    fn replace_leaves(&self, s: &mut Steps, shape: Shape, leaves: &[Equation]) -> Result<Equation> {
        if shape <= CONSTANT {
            return Ok(leaves[0]);
        }
        let (a, b, _) = self.shapes[shape as usize];
        let n = self.size(a);
        let (x, y) = (self.replace_leaves(s, a, &leaves[..n])?, self.replace_leaves(s, b, &leaves[n..])?);
        s.binary(self.facts.l.add, x, y)
    }

    fn tree(&self, s: &mut Steps, shape: Shape, places: &[usize], terms: &[Tm]) -> Tree {
        if shape <= CONSTANT {
            return Tree { term: terms[places[0]], node: Node::Leaf(places[0]) };
        }
        let (a, b, _) = self.shapes[shape as usize];
        let n = self.size(a);
        let (x, y) = (self.tree(s, a, &places[..n], terms), self.tree(s, b, &places[n..], terms));
        self.sum(s, x, y)
    }

    fn sum(&self, s: &mut Steps, x: Tree, y: Tree) -> Tree {
        Tree { term: self.facts.l.binary(s, self.facts.l.add, x.term, y.term), node: Node::Sum(Box::new((x, y))) }
    }

    /// The balanced sum of the summands lo..hi in order.
    fn arrange(&self, s: &mut Steps, t: Tree, lo: usize, hi: usize) -> Result<Equation> {
        if hi - lo == 1 {
            return Ok(Equation::same(t.term));
        }
        let mid = (lo + hi) / 2;
        let from = t.term;
        let (a, b, e) = self.split(s, t, mid)?;
        let (a, b) = (a.ok_or("no summand")?, b.ok_or("no summand")?);
        let (x, y) = (self.arrange(s, a, lo, mid)?, self.arrange(s, b, mid, hi)?);
        let r = s.binary(self.facts.l.add, x, y)?;
        match e {
            None => Ok(Equation { from, ..r }),
            Some(th) => {
                let e = s.equation(th)?;
                s.trans(e, r)
            }
        }
    }

    /// t = a + b, where a has the summands before `mid`. If one is missing or
    /// t is a + b, there is no theorem.
    fn split(&self, s: &mut Steps, t: Tree, mid: usize) -> Result<(Option<Tree>, Option<Tree>, Option<Thm>)> {
        let (x, y) = match t.node {
            Node::Leaf(i) => return Ok(if i < mid { (Some(t), None, None) } else { (None, Some(t), None) }),
            Node::Sum(x) => *x,
        };
        let (xt, yt) = (x.term, y.term);
        let (a, b, e) = self.split(s, x, mid)?;
        let (c, d, f) = self.split(s, y, mid)?;
        let (at, bt) = (a.as_ref().map_or(0, |t| t.term), b.as_ref().map_or(0, |t| t.term));
        let (ct, dt) = (c.as_ref().map_or(0, |t| t.term), d.as_ref().map_or(0, |t| t.term));
        let both = |s: &mut Steps, name: &str, pairs: &[(&str, Tm)], e: Option<Thm>, side: (Tm, Tm, Tm)| -> Result<Thm> {
            // a premise that is t = t was left out
            let e = match e {
                Some(e) => e,
                None => {
                    let sum = self.facts.l.binary(s, self.facts.l.add, side.1, side.2);
                    debug_assert_eq!(sum, side.0);
                    s.refl(side.0)?
                }
            };
            self.facts.law(s, name, pairs, &[e])
        };
        let ac = match (&a, &b, &c, &d) {
            (Some(_), None, Some(_), None) | (None, Some(_), None, Some(_)) => None,
            (Some(_), None, None, Some(_)) => None,
            (None, Some(_), Some(_), None) => Some(self.facts.law(s, "A_COMM", &[("x", xt), ("y", yt)], &[])?),
            (Some(_), Some(_), Some(_), Some(_)) => {
                let e = both(s, "A_AC4", &[("x", xt), ("y", yt), ("a", at), ("b", bt), ("c", ct), ("d", dt)], e, (xt, at, bt))?;
                let f = match f {
                    Some(f) => f,
                    None => s.refl(yt)?,
                };
                Some(s.cut(f, e)?)
            }
            (Some(_), Some(_), Some(_), None) => Some(both(s, "A_ACL", &[("x", xt), ("y", yt), ("a", at), ("b", bt)], e, (xt, at, bt))?),
            (Some(_), Some(_), None, _) => Some(both(s, "A_ACR", &[("x", xt), ("y", yt), ("a", at), ("b", bt)], e, (xt, at, bt))?),
            (Some(_), None, Some(_), Some(_)) => Some(both(s, "A_BCL", &[("x", xt), ("y", yt), ("a", ct), ("b", dt)], f, (yt, ct, dt))?),
            (None, Some(_), Some(_), Some(_)) => Some(both(s, "A_BCR", &[("x", xt), ("y", yt), ("a", ct), ("b", dt)], f, (yt, ct, dt))?),
            _ => return Err("an empty sum".into()),
        };
        let mut join = |x: Option<Tree>, y: Option<Tree>| match (x, y) {
            (Some(x), Some(y)) => Some(self.sum(s, x, y)),
            (x, y) => x.or(y),
        };
        let (a, b) = (join(a, c), join(b, d));
        Ok((a, b, ac))
    }
}

struct Tree {
    term: Tm,
    node: Node,
}

enum Node {
    Leaf(usize),
    Sum(Box<(Tree, Tree)>),
}
