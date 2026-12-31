//! Prices of the ways to prove one more instance of a class, before the first
//! plan is made. Later rounds replace them by what the last plan paid.
//!
//! Classes are visited from the first to the last, so the prices of the
//! premises are known. Adding them up counts a shared part of a derivation
//! each time; where that gives large numbers, a sketch of the set of distinct
//! lines gives a better one.

use super::classes::*;
use super::cost::*;
use super::extract::Extraction;
use inspect::util::NONE;
use inspect::{Rule, Thm};

/// Prices per class, in the unit of [`Weights`].
pub struct Prices {
    /// one more derivation by the rule, with what its premises then cost
    pub derive: Vec<f64>,
    /// one more INST of the general theorem
    pub inst: Vec<f64>,
    /// one more instance, the cheaper way
    pub more: Vec<f64>,
    /// concrete classes: the lines that only this one needs
    pub alone: Vec<f64>,
    /// upper bound for `derive` that counts shared lines once
    pub distinct: Vec<f64>,
}

/// The price of what cannot be done.
pub const NEVER: f64 = 1e9;

impl Extraction<'_> {
    pub(super) fn first_prices(&mut self, uses: &[u32]) {
        let (members, varying) = self.classes.variation();
        let mut sketch = Sketches::new(self.classes.count());
        for c in 1..self.classes.count() {
            let k = *self.classes.class(c);
            let i = c as usize;
            if k.general != NONE {
                // if there is only one instance, a second would differ
                // everywhere
                let pairs = if members[i] == 1 { self.classes.vars(c).len() } else { varying[i].len() };
                let size: f64 = std::iter::once(&k.general).chain(self.classes.hyps(c)).map(|&x| self.tree(x)).sum();
                self.price.inst[i] = self.w.inst(pairs as f64, size, 0.0);
            }
            let inst = self.price.inst[i];
            if k.state != State::Schematic {
                self.price.more[i] = inst;
                self.price.derive[i] = NEVER;
                self.price.alone[i] = self.price_alone(k.example, uses);
                if inst > 0.0 && !self.classes.vars(c).is_empty() {
                    sketch.add(c, c, inst);
                }
                continue;
            }
            if k.rule == Rule::InstType {
                self.price.derive[i] = NEVER;
                self.price.more[i] = inst;
                sketch.add(c, c, inst);
                continue;
            }
            self.find_needs(c);
            let line = self.w.line(k.rule);
            let mut derive = line
                + self.w.term
                    * match k.rule {
                        Rule::Refl => 0.5,
                        Rule::Assume => 0.3,
                        Rule::Beta => 2.0,
                        _ => 0.0,
                    };
            for (premise, needs) in self.classes.premises(c).into_iter().zip(self.needs[i]) {
                if !needs.is_empty() {
                    let by = self.covers.representative(premise);
                    derive += self.price.more[by as usize];
                    sketch.join(c, by);
                }
            }
            sketch.add(c, c, line);
            if derive > 200.0 {
                self.price.distinct[i] = sketch.weight(c);
                derive = derive.min(self.price.distinct[i]);
            }
            self.price.derive[i] = derive;
            self.price.more[i] = derive.min(inst);
            if inst < derive {
                sketch.clear(c);
                sketch.add(c, c, inst);
            }
        }
    }

    fn price_alone(&self, i: Thm, uses: &[u32]) -> f64 {
        let rule = self.p.rule(i);
        let mut x = self.w.line(rule);
        for &j in self.p.premises(i) {
            let d = self.classes.of(j);
            if self.classes.is_schematic(d) {
                x += self.price.more[self.covers.representative(d) as usize];
            } else if uses[j as usize] == 1 {
                x += self.price.alone[d as usize];
            }
        }
        if matches!(rule, Rule::Refl | Rule::Assume | Rule::Beta) {
            x += self.w.term;
        }
        x
    }

    /// The metavariables that each premise depends on.
    fn find_needs(&mut self, c: ClassId) {
        for side in 0..2 {
            let mut vars = vec![];
            self.new_terms.start();
            for &x in self.classes.patterns(c, side) {
                self.new_terms.free_vars(self.p, x, &mut vars);
            }
            let needs = &mut self.needs[c as usize][side];
            vars.iter().filter_map(|&v| self.r.metas.index(self.p, v)).for_each(|i| needs.add(i));
        }
    }
}
