//! The rules for the nodes of a nested form.
//!
//! Each is derived once over variables: from `core == sum`, `factor == z` and
//! `z * c == d` for every summand it gives `factors * core == new sum`, for
//! both sides of an addition.

use super::forms::{Forms, Key, Shape, SideKey, CONSTANT};
use super::language::{unary, UNIT};
use super::sides::{Side, Step};
use crate::passes::reprove::steps::Steps;
use inspect::{Result, Thm, Tm};
use std::rc::Rc;

/// The variables of one side of a rule, in the order in which its users give
/// terms for them.
pub(super) struct SideVars {
    pub(super) core: Option<Tm>,
    pub(super) factors: Vec<Tm>,
    pub(super) z: Tm,
    pub(super) leaves: Vec<(Tm, Tm, Tm)>,
}

pub(super) struct NodeRule {
    pub(super) thm: Thm,
    pub(super) sides: Vec<SideVars>,
}

impl Forms {
    pub(super) fn node_rule(&mut self, s: &mut Steps, key: Key) -> Result<Rc<NodeRule>> {
        if let Some(r) = self.rules.get(&key) {
            return Ok(r.clone());
        }
        let r = Rc::new(self.derive_node_rule(s, &key)?);
        self.rules.insert(key, r.clone());
        Ok(r)
    }

    fn derive_node_rule(&mut self, s: &mut Steps, key: &Key) -> Result<NodeRule> {
        let (a, va) = self.derive_side(s, 'l', &key.0)?;
        let Some((b, minus)) = &key.1 else {
            return Ok(NodeRule { thm: a, sides: vec![va] });
        };
        let (b, vb) = self.derive_side(s, 'r', b)?;
        let ((x, x1), (y, y1)) = (self.facts.ends(s, a)?, self.facts.ends(s, b)?);
        let mut th = self.facts.law(s, "C_ADD", &[("a", x), ("c", x1), ("b", y), ("d", y1)], &[a, b])?;
        if *minus {
            let (sum, to) = self.facts.ends(s, th)?;
            let y = unary(s, self.facts.l.neg, y).ok_or("no difference")?;
            let e = self.facts.law(s, "E_SUB", &[("x", x), ("y", y)], &[])?;
            th = self.facts.rewrite_left(s, e, sum, to, th)?;
        }
        Ok(NodeRule { thm: th, sides: vec![va, vb] })
    }

    /// core == T |- steps(core) == T', where the leaves of T' have the
    /// coefficients d with z * c == d, and the factors are congruent to z.
    fn derive_side(&mut self, s: &mut Steps, side: char, key: &SideKey) -> Result<(Thm, SideVars)> {
        let l = self.facts.l;
        let n = self.size(key.shape);
        let z = self.var(s, side, 'z', 0);
        let scaled = !key.steps.is_empty();
        let mut constants = vec![];
        self.constants(key.shape, &mut constants);
        let leaves: Vec<(Tm, Tm, Tm)> =
            (0..n).map(|i| (self.var(s, side, 'v', i), self.var(s, side, 'c', i), self.var(s, side, 'd', i))).collect();
        let atom = |i: usize| if constants[i] { UNIT } else { leaves[i].0 };
        let from: Vec<Tm> = (0..n).map(|i| self.leaf(s, atom(i), leaves[i].1)).collect();
        let sum = self.build(s, key.shape, &from);
        let core = self.var(s, side, 'b', 0);
        // the core and what it is congruent to
        let (core_tm, core_var, base) = match key.core {
            0 => (core, Some(core), None),
            1 => (sum, None, None),
            _ => (core, Some(core), Some(self.facts.assume_congruence(s, core, sum)?)),
        };
        let mut factors = vec![];
        for (i, step) in key.steps.iter().enumerate() {
            if *step != Step::Neg {
                factors.push(self.var(s, side, 's', i));
            }
        }
        let vars = SideVars { core: core_var, factors: factors.clone(), z, leaves: if key.core == 0 { vec![] } else { leaves.clone() } };
        if !scaled {
            let th = match (key.core, base) {
                (0, _) => self.facts.law(s, "C_VAR1", &[("x", core)], &[])?,
                (_, Some(th)) => th,
                _ => self.facts.law(s, "C_REFL", &[("x", sum)], &[])?,
            };
            return Ok((th, vars));
        }
        // steps(core) = factor * core
        let full = Side { steps: key.steps.clone(), factors, core: core_tm };
        let (eq, factor) = self.facts.derive_factor(s, &full)?;
        let zf = self.facts.assume_congruence(s, factor, z)?;
        let product = l.binary(s, l.mul, factor, core_tm);
        let th = if key.core == 0 {
            self.facts.law(s, "C_VAR", &[("s", factor), ("z", z), ("x", core)], &[zf])?
        } else {
            let scaled = self.scale(s, z, key.shape, &from, &leaves, &constants)?;
            let (_, to) = self.facts.ends(s, scaled)?;
            let base = match base {
                Some(th) => th,
                None => self.facts.law(s, "C_REFL", &[("x", sum)], &[])?,
            };
            self.facts.law(s, "C_SUBST", &[("b", core_tm), ("c", sum), ("s", factor), ("z", z), ("d", to)], &[base, zf, scaled])?
        };
        let th = match eq.thm {
            None => th,
            Some(e) => {
                let (_, to) = self.facts.ends(s, th)?;
                self.facts.rewrite_left(s, e, product, to, th)?
            }
        };
        Ok((th, vars))
    }

    /// z * sum == the sum with the coefficients d, from z * c == d.
    fn scale(&self, s: &mut Steps, z: Tm, shape: Shape, from: &[Tm], v: &[(Tm, Tm, Tm)], constants: &[bool]) -> Result<Thm> {
        let l = self.facts.l;
        if shape <= CONSTANT {
            let (x, c, d) = v[0];
            let zc = l.binary(s, l.mul, z, c);
            let th = self.facts.assume_congruence(s, zc, d)?;
            return if constants[0] { Ok(th) } else { self.facts.law(s, "C_LEAF", &[("z", z), ("c", c), ("d", d), ("x", x)], &[th]) };
        }
        let (a, b, _) = self.shapes[shape as usize];
        let n = self.size(a);
        let x = self.scale(s, z, a, &from[..n], &v[..n], &constants[..n])?;
        let y = self.scale(s, z, b, &from[n..], &v[n..], &constants[n..])?;
        let (ta, tb) = (self.build(s, a, &from[..n]), self.build(s, b, &from[n..]));
        let (ta1, tb1) = (self.facts.ends(s, x)?.1, self.facts.ends(s, y)?.1);
        self.facts.law(s, "C_SCALE", &[("z", z), ("a", ta), ("c", ta1), ("b", tb), ("d", tb1)], &[x, y])
    }
}
