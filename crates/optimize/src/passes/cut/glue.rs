//! The part of a proof between its repeated subproofs.
//!
//! A theorem is *absorbed* if `lemmas` will get it from a lemma anyway: the
//! shape of its derivation repeats, or it has many instances or users. The
//! other steps by MK_COMB, ABS, TRANS, EQ_MP and DEDUCT_ANTISYM_RULE are
//! *glue*. Two pieces of glue do not have the same shape as derivations as
//! long as different subproofs hang below them.

use crate::passes::lemmas::classes::{Classes, State};
use crate::rebuild::dest_cut;
use inspect::util::{Bits, NONE};
use inspect::{Proof, Rule, Thm};

/// How a piece of glue sees a premise.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// stays below the piece as it is
    Absorbed,
    /// is assumed in the piece and put in afterwards
    Input,
    /// belongs to the piece
    Inside,
}

pub struct Glue {
    /// Premises, NONE if there is none. A cut `EQ_MP (DEDUCT_ANTISYM l th) l`
    /// is one step with the premises th and l.
    pub premises: Vec<[Thm; 2]>,
    pub cuts: Bits,
    pub absorbed: Bits,
    /// DEDUCT_ANTISYM lines that belong to a cut
    pub hidden: Bits,
    pub uses: Vec<u32>,
    step: Bits,
}

impl Glue {
    /// `members`: the number of theorems in each class. A theorem that does
    /// not repeat is absorbed if it has `many` instances or users.
    pub fn new(p: &Proof, classes: &Classes, members: &[u32], mut uses: Vec<u32>, many: u32) -> Glue {
        let n = p.len() as usize;
        let mut g = Glue {
            premises: vec![[NONE; 2]; n],
            cuts: Bits::new(n),
            absorbed: Bits::new(n),
            hidden: Bits::new(n),
            uses: vec![],
            step: Bits::new(n),
        };
        for i in 0..p.len() {
            let c = classes.of(i);
            let absorbed = p.rule(i) != Rule::TypeDef
                && match classes.class(c).state {
                    State::Schematic => true,
                    State::Concrete => members[c as usize] >= many || uses[i as usize] >= many,
                    State::Opaque => false,
                };
            if absorbed {
                g.absorbed.set(i);
            }
            let mut premises = [NONE; 2];
            for (x, &j) in premises.iter_mut().zip(p.premises(i)) {
                *x = j;
            }
            if let Some((lemma, th)) = dest_cut(p, i).filter(|x| x.0 != x.1) {
                let deduct = p.arg(i, 0);
                if !absorbed && uses[deduct as usize] == 1 && p.arg(deduct, 0) == lemma {
                    g.cuts.set(i);
                    g.hidden.set(deduct);
                    uses[lemma as usize] -= 1;
                    premises = [th, lemma];
                }
            }
            g.premises[i as usize] = premises;
        }
        for i in 0..p.len() {
            let glues = matches!(p.rule(i), Rule::Comb | Rule::Abs | Rule::Trans | Rule::EqMp | Rule::Deduct);
            if glues && !g.absorbed.get(i) && !g.hidden.get(i) {
                g.step.set(i);
            }
        }
        g.uses = uses;
        g
    }

    /// Is the theorem a step that a piece can contain?
    pub fn is_step(&self, i: Thm) -> bool {
        self.step.get(i)
    }

    /// `i` as a premise in a piece that may go `depth` levels further down.
    pub fn kind(&self, i: Thm, depth: usize) -> Kind {
        if self.absorbed.get(i) {
            Kind::Absorbed
        } else if depth == 0 || self.uses[i as usize] > 1 || !self.is_step(i) {
            Kind::Input
        } else {
            Kind::Inside
        }
    }

    pub fn piece(&self, top: Thm, depth: usize) -> Piece {
        let mut x = Piece { inputs: vec![], absorbed: vec![], lines: 0 };
        self.collect(top, depth, &mut x);
        x
    }

    fn collect(&self, i: Thm, depth: usize, out: &mut Piece) {
        let [a, b] = self.premises[i as usize];
        let cut = self.cuts.get(i);
        // a cut with an input is done outside of the piece
        out.lines += match cut {
            true if self.kind(b, depth) == Kind::Input => 0,
            true => 2,
            false => 1,
        };
        for x in [a, b].into_iter().filter(|&x| x != NONE) {
            match self.kind(x, depth) {
                Kind::Absorbed => out.absorbed.push(x),
                Kind::Input if out.inputs.contains(&x) => {}
                Kind::Input => out.inputs.push(x),
                Kind::Inside => self.collect(x, depth - 1, out),
            }
        }
    }
}

/// The glue from a theorem down to a depth.
pub struct Piece {
    /// different theorems that the piece needs
    pub inputs: Vec<Thm>,
    pub absorbed: Vec<Thm>,
    /// inferences in the piece
    pub lines: u32,
}
