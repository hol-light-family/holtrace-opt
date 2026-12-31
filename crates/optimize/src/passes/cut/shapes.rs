//! Finds pieces of glue that occur several times.
//!
//! The shape of a piece is its rules and the classes of the absorbed
//! theorems below it, and the types of the equations; all inputs look the
//! same otherwise. For every step and every depth the hash of the shape is
//! computed from those of the premises.
//!
//! A piece can be proved from assumptions only if no ABS in it binds a
//! variable that is free in an input. Below the top of such an ABS other
//! depths may still be possible.
//!
//! For each shape that occurs often enough, the most general theorem of the
//! piece is computed from those of the pieces below its premises. They occur
//! at least as often, so they are known.
//!
//! Cost: at most `depth` hashes for each step, one unification for each
//! frequent shape, and the values of its metavariables for three examples.

use super::glue::*;
use crate::passes::lemmas::classes::Classes;
use crate::passes::lemmas::rules::*;
use crate::passes::lemmas::tools::sort_set;
use crate::passes::lemmas::unify::Origin;
use inspect::util::{chain, FastMap, IdTable, NONE};
use inspect::{Proof, Result, Rule, Thm, Tm};

pub type ShapeId = u32;

/// What the pieces of one shape have in common.
#[derive(Clone, Debug)]
pub struct Shape {
    /// first, second and last theorem at the top of such a piece
    examples: [Thm; 3],
    pub depth: usize,
    pub count: u32,
    /// how many pieces of this shape the current plan has
    pub used: u32,
    /// inferences in the piece
    pub lines: u32,
    /// pairs of the INST for one use
    pub pairs: u32,
    /// can and should it be used?
    pub good: bool,
}

pub struct Shapes {
    pub list: Vec<Shape>,
    /// where the pieces of each theorem start in `ids`
    starts: Vec<usize>,
    /// for each step and depth
    ids: Vec<ShapeId>,
}

/// Marks a piece that an ABS makes impossible.
const IMPOSSIBLE: ShapeId = 1 << 31;

/// Pieces with more inputs or absorbed theorems are not considered.
const MOST_INPUTS: usize = 40;
const MOST_ABSORBED: usize = 200;

/// All shapes, while it is not known which ones are frequent. Most of them
/// occur once, and there are several for each theorem, so this keeps little.
#[derive(Default)]
struct Seen {
    hashes: Vec<u64>,
    counts: Vec<u32>,
    known: IdTable,
}

struct Level {
    hash: u64,
    possible: bool,
}

impl Seen {
    fn add(&mut self, x: &Level) -> Result<ShapeId> {
        let id = match self.known.find(x.hash, |id| self.hashes[id as usize] == x.hash) {
            Some(id) => id,
            None => {
                let id = self.hashes.len() as ShapeId;
                if id == IMPOSSIBLE - 1 {
                    return Err("the proof has too many different pieces".into());
                }
                self.known.insert(x.hash, id);
                self.hashes.push(x.hash);
                self.counts.push(0);
                id
            }
        };
        self.counts[id as usize] += x.possible as u32;
        Ok(if x.possible { id } else { id | IMPOSSIBLE })
    }

    fn level(&self, id: ShapeId) -> Level {
        Level { hash: self.hashes[(id & !IMPOSSIBLE) as usize], possible: id & IMPOSSIBLE == 0 }
    }
}

impl Shapes {
    pub fn find(p: &mut Proof, r: &mut Rules, classes: &Classes, g: &Glue, min_uses: u32, max_depth: usize) -> Result<Shapes> {
        let mut s = Shapes { list: vec![], starts: Vec::with_capacity(p.len() as usize + 1), ids: vec![] };
        let mut seen = Seen::default();
        for i in 0..p.len() {
            s.starts.push(s.ids.len());
            for d in (0..=max_depth).take_while(|_| g.is_step(i)) {
                let x = s.level(p, classes, g, &seen, i, d);
                if d > 0 && s.ids.last().is_some_and(|&l| seen.level(l).hash == x.hash) {
                    break;
                }
                s.ids.push(seen.add(&x)?);
            }
        }
        s.starts.push(s.ids.len());
        s.keep_frequent(seen.counts, min_uses);
        let mut generals = Generals { shapes: &s, classes, g, list: FastMap::default() };
        let mut measured = vec![];
        for id in 0..s.list.len() as ShapeId {
            generals.find(p, r, id);
            measured.push((id, generals.measure(p, r, id)));
        }
        for (id, m) in measured {
            let k = &mut s.list[id as usize];
            if let Some((lines, pairs)) = m {
                (k.lines, k.pairs, k.used, k.good) = (lines, pairs, k.count, true);
            }
        }
        Ok(s)
    }

    /// Lists the shapes with at least `min_uses` pieces, in the order of their
    /// first pieces, and forgets the others. `counts`: of the present ids
    fn keep_frequent(&mut self, counts: Vec<u32>, min_uses: u32) {
        let mut new = vec![NONE; counts.len()];
        for i in 0..self.starts.len() - 1 {
            for (depth, at) in (self.starts[i]..self.starts[i + 1]).enumerate() {
                let old = self.ids[at] as usize;
                // an impossible piece is not in the list, either
                let Some(&count) = counts.get(old).filter(|&&n| n >= min_uses) else {
                    self.ids[at] = NONE;
                    continue;
                };
                let i = i as Thm;
                if new[old] == NONE {
                    new[old] = self.list.len() as ShapeId;
                    self.list.push(Shape { examples: [i, NONE, NONE], depth, count, used: 0, lines: 0, pairs: 0, good: false });
                } else {
                    let [_, second, last] = &mut self.list[new[old] as usize].examples;
                    *(if *second == NONE { second } else { last }) = i;
                }
                self.ids[at] = new[old];
            }
        }
        self.ids.shrink_to_fit();
    }

    fn range(&self, i: Thm) -> std::ops::Range<usize> {
        self.starts[i as usize]..self.starts[i as usize + 1]
    }

    /// The shapes of the pieces with `i` at the top, for depth 0, 1, ..;
    /// NONE where there is no such piece or not enough of them.
    pub fn of(&self, i: Thm) -> &[ShapeId] {
        &self.ids[self.range(i)]
    }

    /// The shape of the piece at `i`, however deep it really is.
    fn at(&self, i: Thm, depth: usize) -> ShapeId {
        let r = self.range(i);
        self.ids[(r.start + depth).min(r.end - 1)]
    }

    fn level(&self, p: &Proof, classes: &Classes, g: &Glue, seen: &Seen, i: Thm, depth: usize) -> Level {
        let mut x = Level { hash: chain(p.rule(i) as u64, g.cuts.get(i) as u64), possible: true };
        let is_equation = |k: usize| match p.rule(i) {
            _ if g.cuts.get(i) => false,
            Rule::EqMp => k == 0,
            rule => rule != Rule::Deduct,
        };
        for (k, j) in g.premises[i as usize].into_iter().enumerate().filter(|x| x.1 != NONE) {
            if let Some((l, _)) = p.dest_eq(p.concl(j)).filter(|_| is_equation(k)) {
                x.hash = chain(x.hash, p.type_of(l) as u64);
            }
            x.hash = match g.kind(j, depth) {
                Kind::Absorbed => chain(chain(x.hash, 8), classes.of(j) as u64),
                Kind::Input => chain(x.hash, 0x9e37_79b9),
                Kind::Inside => {
                    let below = seen.level(self.at(j, depth - 1));
                    x.possible &= below.possible;
                    chain(x.hash, below.hash)
                }
            };
        }
        if p.rule(i) == Rule::Abs {
            let v = p.arg(i, 0);
            x.hash = chain(x.hash, p.type_of(v) as u64);
            x.possible &= !g.piece(i, depth).inputs.iter().any(|&j| p.is_free(v, p.concl(j)));
        }
        x
    }
}

/// The most general theorem of a piece whose inputs are assumed.
struct General {
    concl: Tm,
    hyps: Vec<Tm>,
    vars: Vec<Tm>,
    values: ValuesFrom,
}

/// How the values of the metavariables follow from those of the premises.
enum ValuesFrom {
    /// a cut with an input: they are those of the first premise
    First,
    /// a rule with two premises
    Origins(Vec<Origin>),
    /// a cut: DEDUCT_ANTISYM_RULE, then EQ_MP
    Cut([Vec<Origin>; 2]),
    Abs,
}

/// A most general theorem with an instance.
struct Statement {
    general: Tm,
    hyps: Vec<Tm>,
    vars: Vec<Tm>,
    values: Vec<Tm>,
    concl: Tm,
}

impl Statement {
    fn as_premise(&self) -> Premise<'_> {
        Premise { general: self.general, hyps: &self.hyps, vars: &self.vars, values: &self.values, concl: self.concl }
    }
}

struct Generals<'a> {
    shapes: &'a Shapes,
    classes: &'a Classes,
    g: &'a Glue,
    list: FastMap<ShapeId, General>,
}

impl Generals<'_> {
    /// The lines of a piece of this shape, and the number of INST pairs that
    /// a use takes. Metavariables that are the same in all examples need
    /// none, and those that always agree with each other need one: `lemmas`
    /// makes them one variable, as it takes the least general statement that
    /// covers all copies.
    fn measure(&self, p: &mut Proof, r: &mut Rules, id: ShapeId) -> Option<(u32, u32)> {
        let k = &self.shapes.list[id as usize];
        self.list.get(&id)?;
        let piece = self.g.piece(k.examples[0], k.depth);
        if piece.inputs.len() > MOST_INPUTS || piece.absorbed.len() > MOST_ABSORBED {
            return None;
        }
        let first = self.values(p, r, k.examples[0], k.depth)?;
        // for each metavariable its values in the examples
        let mut columns: Vec<[Tm; 3]> = first.iter().map(|&x| [x; 3]).collect();
        let mut comparable = true;
        for (n, &i) in k.examples.iter().enumerate().skip(1).filter(|x| *x.1 != NONE) {
            match self.values(p, r, i, k.depth) {
                Some(v) => columns.iter_mut().zip(v).for_each(|(c, x)| c[n] = x),
                None => comparable = false,
            }
        }
        if comparable {
            columns.retain(|c| c[1] != c[0] || c[2] != c[0]);
        }
        sort_set(&mut columns);
        (columns.len() <= self.classes.limits.vars).then_some((piece.lines, columns.len() as u32))
    }

    /// Computes the general theorem of a shape from its first example.
    fn find(&mut self, p: &mut Proof, r: &mut Rules, id: ShapeId) {
        let k = &self.shapes.list[id as usize];
        if let Some(x) = self.general(p, r, k.examples[0], k.depth) {
            if x.vars.len() <= self.classes.limits.vars {
                self.list.insert(id, x);
            }
        }
    }

    fn general(&self, p: &mut Proof, r: &mut Rules, i: Thm, depth: usize) -> Option<General> {
        let [a, b] = self.g.premises[i as usize];
        let x = self.premise(p, r, a, depth)?;
        if self.g.cuts.get(i) {
            if self.g.kind(b, depth) == Kind::Input {
                return Some(General { concl: x.general, hyps: x.hyps, vars: x.vars, values: ValuesFrom::First });
            }
            let y = self.premise(p, r, b, depth)?;
            let e = self.binary(p, r, Rule::Deduct, &y, &x)?;
            let values = values_of(p, &e.origins, &y, &x);
            let e_concl = self.classes.concl(p.arg(i, 0));
            let eq = Statement { general: e.general, hyps: e.hyps, vars: e.vars, values, concl: e_concl };
            let c = self.binary(p, r, Rule::EqMp, &eq, &y)?;
            return Some(General { concl: c.general, hyps: c.hyps, vars: c.vars, values: ValuesFrom::Cut([e.origins, c.origins]) });
        }
        if p.rule(i) == Rule::Abs {
            let (mut c, _) = r.abs(p, p.arg(i, 0), &x.as_premise())?;
            sort_set(&mut c.hyps);
            return Some(General { concl: c.general, hyps: c.hyps, vars: c.vars, values: ValuesFrom::Abs });
        }
        let y = self.premise(p, r, b, depth)?;
        let c = self.binary(p, r, p.rule(i), &x, &y)?;
        Some(General { concl: c.general, hyps: c.hyps, vars: c.vars, values: ValuesFrom::Origins(c.origins) })
    }

    fn binary(&self, p: &mut Proof, r: &mut Rules, rule: Rule, a: &Statement, b: &Statement) -> Option<Conclusion> {
        let (a, b) = (a.as_premise(), b.as_premise());
        let sides = r.unify(p, rule, &a, &b).ok()?;
        r.conclude(p, rule, sides, &a, &b, self.classes.limits.large_statement).ok()
    }

    fn premise(&self, p: &mut Proof, r: &mut Rules, i: Thm, depth: usize) -> Option<Statement> {
        let concl = self.classes.concl(i);
        let values = self.premise_values(p, r, i, depth)?;
        let c = self.classes.of(i);
        Some(match self.g.kind(i, depth) {
            Kind::Inside => {
                let x = self.list.get(&self.shapes.at(i, depth - 1))?;
                Statement { general: x.concl, hyps: x.hyps.clone(), vars: x.vars.clone(), values, concl }
            }
            Kind::Input => {
                let v = r.metas.var(p, 0, p.bool_ty);
                Statement { general: v, hyps: vec![v], vars: vec![v], values, concl }
            }
            Kind::Absorbed if self.classes.has_general(c) => Statement {
                general: self.classes.class(c).general,
                hyps: self.classes.hyps(c).to_vec(),
                vars: self.classes.vars(c).to_vec(),
                values,
                concl,
            },
            Kind::Absorbed => {
                let hyps = p.hyps(p.hyps_id(i)).to_vec();
                Statement { general: concl, hyps, vars: vec![], values, concl }
            }
        })
    }

    fn premise_values(&self, p: &mut Proof, r: &mut Rules, i: Thm, depth: usize) -> Option<Vec<Tm>> {
        Some(match self.g.kind(i, depth) {
            Kind::Inside => return self.values(p, r, i, depth - 1),
            Kind::Input => vec![self.classes.concl(i)],
            Kind::Absorbed => self.classes.values(i).to_vec(),
        })
    }

    /// The values for the piece at `i`. None if its shape has no general
    /// theorem, or if ABS binds a variable that occurs in the values in
    /// another way than in the example of the shape.
    fn values(&self, p: &mut Proof, r: &mut Rules, i: Thm, depth: usize) -> Option<Vec<Tm>> {
        let x = self.list.get(&self.shapes.at(i, depth))?;
        let [a, b] = self.g.premises[i as usize];
        let v = self.premise_values(p, r, a, depth)?;
        // for `value_of` only the values and conclusions matter
        let bare = |values: Vec<Tm>, i: Thm| Statement { general: NONE, hyps: vec![], vars: vec![], values, concl: self.classes.concl(i) };
        let values = match &x.values {
            ValuesFrom::First => v,
            ValuesFrom::Abs => {
                let mut out = vec![];
                r.abs_values(p, p.arg(i, 0), &v, &mut out);
                out
            }
            ValuesFrom::Origins(o) => {
                let w = self.premise_values(p, r, b, depth)?;
                values_of(p, o, &bare(v, a), &bare(w, b))
            }
            ValuesFrom::Cut([deduct, eq_mp]) => {
                let y = bare(self.premise_values(p, r, b, depth)?, b);
                let e = values_of(p, deduct, &y, &bare(v, a));
                values_of(p, eq_mp, &bare(e, p.arg(i, 0)), &y)
            }
        };
        let fits = values.len() == x.vars.len() && values.iter().zip(&x.vars).all(|(&a, &b)| p.type_of(a) == p.type_of(b));
        fits.then_some(values)
    }
}

fn values_of(p: &Proof, origins: &[Origin], a: &Statement, b: &Statement) -> Vec<Tm> {
    let (a, b) = (a.as_premise(), b.as_premise());
    origins.iter().map(|&o| value_of(p, o, &a, &b)).collect()
}
