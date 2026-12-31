//! Prepares lemmas whose premises are theorems.
//!
//! `lemmas` shares derivations that are equal down to the axioms. But two
//! long chains of steps can be the same except that different subproofs hang
//! below: `x1 = y1 |- f (g x1) = f (g y1)` with x1 = y1 proved in one way
//! here and in another way there. This pass proves such a piece from
//! assumptions and puts the subproofs in afterwards:
//!
//! ```text
//!   ASSUME (x1 = y1)
//!   ..same steps as before..       x1 = y1 |- f (g x1) = f (g y1)
//!   DEDUCT_ANTISYM_RULE, EQ_MP     |- f (g x1) = f (g y1)
//! ```
//!
//! That makes the proof longer. But now the piece repeats as a whole, and
//! `lemmas` after it makes one lemma of all its copies. So this pass is only
//! useful in a group with `lemmas`, whose result is judged as a whole.
//!
//! How: `glue` finds what does not repeat yet, `shapes` the pieces in it
//! that do up to their inputs. A dynamic program from the leaves to the
//! roots chooses the cheapest cover by pieces, where a shape's own cost is
//! divided among its uses; that is repeated a few times, since the uses
//! depend on the choice.
//!
//! Why it is sound: every step is an inference of the kernel. If the inputs
//! of a piece have a hypothesis that is discharged inside it, or a variable
//! that ABS binds there, the piece is not used.
//!
//! Cost: a round visits every piece at every depth, so O(depth^2) for each
//! step of the glue in the worst case. Pieces rarely are that deep.

mod glue;
mod shapes;

use super::lemmas::classes::{use_counts, Classes, Limits, Select};
use super::lemmas::cost::{SlotSet, Weights};
use super::lemmas::rules::Rules;
use crate::outline::Outline;
use crate::pass::{Context, OptionSpec, Pass, Value};
use crate::rebuild::{Rebuild, Rewrite};
use glue::*;
use inspect::util::{FastMap, NONE};
use inspect::{Proof, Result, Rule, Thm};
use shapes::*;

pub struct Cut;

const OPTIONS: &[OptionSpec] = &[OptionSpec { name: "min_uses", default: Value::Int(3), about: "pieces with fewer copies are left alone" }];

/// levels of inferences in a piece
const DEPTH: usize = 24;
/// how often the choice of pieces is improved
const ROUNDS: usize = 5;
/// A single theorem with this many instances or users is a fixed point for
/// the pieces around it.
const MANY: u32 = 12;

impl Pass for Cut {
    fn name(&self) -> &'static str {
        "cut"
    }
    fn about(&self) -> &'static str {
        "proves steps that repeat between different subproofs from assumptions, so that `lemmas` can share them; makes the proof longer until then"
    }
    fn options(&self) -> &'static [OptionSpec] {
        OPTIONS
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let (g, piece_at) = plan(p, o, cx)?;
        let mut w = Cutter { g: &g, piece_at, pieces: 0, inputs: 0 };
        let (outline, counts) = Rebuild::new(p).finish(&mut w, o)?;
        cx.counts.merge(&counts);
        cx.counts.add_many("pieces proved from assumptions", w.pieces);
        cx.counts.add_many("inputs of pieces", w.inputs);
        Ok(outline)
    }
}

/// The steps, and the depth of the piece below each one, see
/// [`Choice::piece_at`].
fn plan(p: &mut Proof, o: &Outline, cx: &Context) -> Result<(Glue, Vec<u8>)> {
    let weights = Weights { inference: cx.inference_weight, tree: 0.0, ..Weights::default() };
    let mut r = Rules::new(p);
    let uses = use_counts(p, o);
    let mut classes = Classes::build(p, &mut r, &uses, Select::Repeated(None), Limits::default());
    let (members, varying) = classes.variation();
    let g = Glue::new(p, &classes, &members, uses, MANY);
    for i in (0..p.len()).filter(|&i| g.absorbed.get(i)) {
        classes.ensure_general(p, &mut r, classes.of(i));
    }
    // identifying variables with equal values would make the general theorem
    // of a shape depend on the example
    r.merge_above = usize::MAX;
    let shapes = Shapes::find(p, &mut r, &classes, &g, cx.int("min_uses").max(2) as u32, DEPTH)?;
    let mut c = Choice { p, g: &g, classes: &classes, varying: &varying, w: &weights, shapes, piece_at: vec![] };
    for _ in 0..ROUNDS {
        c.round();
    }
    let piece_at = c.piece_at;
    Ok((g, piece_at))
}

/// Chooses the pieces.
struct Choice<'a> {
    p: &'a Proof,
    g: &'a Glue,
    classes: &'a Classes,
    varying: &'a [SlotSet],
    w: &'a Weights,
    shapes: Shapes,
    /// for each theorem: 0, or the depth of the piece below it plus one
    piece_at: Vec<u8>,
}

impl Choice<'_> {
    /// Chooses for the present `used` of the shapes, and updates that.
    fn round(&mut self) {
        let n = self.p.len();
        self.piece_at = vec![0; n as usize];
        let mut cost = vec![0f32; n as usize];
        for i in (0..n).filter(|&i| !self.g.hidden.get(i)) {
            let mut best = self.plain(i, &cost);
            if self.g.is_step(i) {
                for (d, &id) in self.shapes.of(i).iter().enumerate() {
                    let Some(k) = self.shapes.list.get(id as usize).filter(|k| k.good) else { continue };
                    if let Some(x) = self.as_piece(i, d, k, &cost, best - 0.01) {
                        best = x;
                        self.piece_at[i as usize] = d as u8 + 1;
                    }
                }
            }
            cost[i as usize] = best as f32;
        }
        self.count_uses();
    }

    /// The price of a premise: nothing if others need it as well.
    fn below(&self, i: Thm, cost: &[f32]) -> f64 {
        if self.g.uses[i as usize] <= 1 {
            cost[i as usize] as f64
        } else {
            0.0
        }
    }

    fn plain(&self, i: Thm, cost: &[f32]) -> f64 {
        let line = match self.p.rule(i) {
            _ if self.g.cuts.get(i) => self.discharge(),
            Rule::Inst => self.w.inst((self.p.args(i).len() / 2) as f64, 0.0, 0.0),
            rule => self.w.line(rule),
        };
        let premises = self.g.premises[i as usize];
        let x = line + premises.iter().filter(|&&j| j != NONE).map(|&j| self.below(j, cost)).sum::<f64>();
        let c = self.classes.of(i);
        if self.g.absorbed.get(i) && self.classes.has_general(c) {
            x.min(self.w.inst(self.varying[c as usize].len() as f64, 0.0, 0.0))
        } else {
            x
        }
    }

    /// The price of putting in one input.
    fn discharge(&self) -> f64 {
        self.w.line(Rule::Deduct) + self.w.line(Rule::EqMp)
    }

    /// The price of proving `i` by a piece, if that is less than `limit`.
    fn as_piece(&self, i: Thm, depth: usize, k: &Shape, cost: &[f32], limit: f64) -> Option<f64> {
        let shared = (k.lines as f64 * self.w.line(Rule::Comb) + 10.0) / k.used as f64;
        let price = self.w.inst(k.pairs as f64, 0.0, 0.0) + shared;
        if price >= limit {
            return None;
        }
        let piece = self.g.piece(i, depth);
        let hyps = self.p.hyps_id(i);
        if !piece.inputs.iter().all(|&j| self.p.hyps_subset(self.p.hyps_id(j), hyps)) {
            return None;
        }
        let inputs: f64 = piece.inputs.iter().map(|&j| self.discharge() + self.below(j, cost)).sum();
        Some(price + inputs).filter(|&x| x < limit)
    }

    /// Counts the pieces of each shape in the choice. A shape that is left
    /// with one use is not tried again.
    fn count_uses(&mut self) {
        self.shapes.list.iter_mut().for_each(|k| k.used = 0);
        let mut todo: Vec<Thm> = (0..self.p.len()).filter(|&i| self.g.uses[i as usize] != 1 && !self.g.hidden.get(i)).collect();
        while let Some(i) = todo.pop() {
            if self.g.absorbed.get(i) {
                // the proof of an absorbed theorem repeats as it is
                continue;
            }
            let next = match self.piece_at[i as usize] {
                0 => self.g.premises[i as usize].into_iter().filter(|&j| j != NONE).collect(),
                d => {
                    let id = self.shapes.of(i)[d as usize - 1];
                    self.shapes.list[id as usize].used += 1;
                    self.g.piece(i, d as usize - 1).inputs
                }
            };
            todo.extend(next.into_iter().filter(|&j| self.g.uses[j as usize] == 1));
        }
        self.shapes.list.iter_mut().for_each(|k| k.good &= k.used >= 2);
    }
}

/// Proves the chosen pieces from assumptions.
struct Cutter<'a> {
    g: &'a Glue,
    piece_at: Vec<u8>,
    pieces: u64,
    inputs: u64,
}

impl Rewrite for Cutter<'_> {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        let depth = match self.piece_at[i as usize] {
            0 => return Ok(None),
            d => d as usize - 1,
        };
        let mut th = self.piece(r, i, depth, &mut FastMap::default())?;
        self.pieces += 1;
        for j in self.g.piece(i, depth).inputs {
            let lemma = r.image(self, j)?;
            th = r.cut(lemma, th)?;
            self.inputs += 1;
        }
        Ok(Some(th))
    }
}

impl Cutter<'_> {
    /// The piece below `i`, with its inputs as hypotheses.
    fn piece(&mut self, r: &mut Rebuild, i: Thm, depth: usize, assumed: &mut FastMap<Thm, Thm>) -> Result<Thm> {
        let [a, b] = self.g.premises[i as usize];
        let x = self.premise(r, a, depth, assumed)?;
        if self.g.cuts.get(i) {
            if self.g.kind(b, depth) == Kind::Input {
                return Ok(x);
            }
            let lemma = self.premise(r, b, depth, assumed)?;
            let e = r.infer(Rule::Deduct, &[lemma, x])?;
            return r.infer(Rule::EqMp, &[e, lemma]);
        }
        if b == NONE {
            return r.same_rule(i, &[x]);
        }
        let y = self.premise(r, b, depth, assumed)?;
        r.same_rule(i, &[x, y])
    }

    fn premise(&mut self, r: &mut Rebuild, i: Thm, depth: usize, assumed: &mut FastMap<Thm, Thm>) -> Result<Thm> {
        match self.g.kind(i, depth) {
            Kind::Absorbed => r.image(self, i),
            Kind::Inside => self.piece(r, i, depth - 1, assumed),
            Kind::Input => {
                if let Some(&h) = assumed.get(&i) {
                    return Ok(h);
                }
                let h = r.infer(Rule::Assume, &[r.p.concl(i)])?;
                assumed.insert(i, h);
                Ok(h)
            }
        }
    }
}

#[cfg(test)]
mod tests;
