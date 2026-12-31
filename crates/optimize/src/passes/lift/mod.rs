//! Moves INST towards the end of a proof, where several become one.
//!
//! A lemma has its own variables and is instantiated where it is used, so
//! after `lemmas` every fourth inference or so is an INST. Two rewrites:
//!
//! - `R (INST s A) (INST s B)` becomes `INST s (R A B)` for the rules with
//!   two premises, if the general statements fit together. That saves one
//!   inference, and lets the INST move on.
//! - An INST that only renames variables goes away, because the lemma is
//!   stated with the names of its user.
//!
//! An INST is moved, merged or removed, and every other inference is
//! replaced by one of the same rule, so the proof does not get longer. It
//! can get more bytes: general statements are new terms.
//!
//! Sound because all steps are run again; a mistake in the plan shows when a
//! named theorem comes out different, and then the proof stays as it was.
//!
//! Cost: near linear in the proof and its terms, except that a pending INST
//! is substituted into the values of the next one it meets.

mod plan;
mod variables;

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::NONE;
use inspect::{Proof, Result, Rule, Term, Thm};
use plan::{General, Join, Plan};

pub struct Lift;

impl Pass for Lift {
    fn name(&self) -> &'static str {
        "lift"
    }
    fn about(&self) -> &'static str {
        "moves INST towards the end and merges them; fewer inferences after lemmas, but often more bytes"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let mut plan = Plan::new(p, o);
        cx.counts.add_many("INST moved behind another step", plan.joins);
        cx.counts.add_many("INST that only renames", plan.renamings);
        plan.vars.choose_names(p)?;
        let mut b = Build { built: vec![NONE; plan.originals as usize + plan.steps.len()], plan };
        let (new, counts) = Rebuild::new(p).finish(&mut b, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// Runs the plan. A theorem of a piece that is not fixed comes out with
/// other variables, so only the end results go through [`Rebuild::image`].
struct Build {
    plan: Plan,
    built: Vec<Thm>,
}

impl Rewrite for Build {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        self.theorem(r, i).map(Some)
    }
}

impl Build {
    fn theorem(&mut self, r: &mut Rebuild, i: General) -> Result<Thm> {
        if self.built[i as usize] == NONE {
            let owner = i.checked_sub(self.plan.originals).map_or(i, |s| self.plan.steps[s as usize].instead_of);
            let outer = r.set_owner(owner);
            let th = self.build(r, i)?;
            r.set_owner(outer);
            if cfg!(any(test, debug_assertions)) && !self.plan.expects(r.p, i, th) {
                return Err(format!("step {i} of the plan came out different").into());
            }
            self.built[i as usize] = th;
        }
        Ok(self.built[i as usize])
    }

    fn build(&mut self, r: &mut Rebuild, i: General) -> Result<Thm> {
        if let Some(s) = i.checked_sub(self.plan.originals) {
            let s = &self.plan.steps[s as usize];
            return self.join(r, s.join, s.premises);
        }
        if self.plan.pending.contains_key(&i) {
            return self.instance(r, i);
        }
        if let Some(&(fact, th)) = self.plan.cuts.get(&i) {
            return self.join(r, Join::Cut, [fact, th]);
        }
        let vars = &mut self.plan.vars;
        match r.p.rule(i) {
            rule @ (Rule::Refl | Rule::Assume) => {
                let t = vars.rename_original(r.p, i, r.p.arg(i, 0));
                r.infer(rule, &[t])
            }
            Rule::Beta => {
                // (\v. b) v
                let (Term::App { arg: v, .. }, Some((_, b))) = (r.p.term(r.p.arg(i, 0)), r.p.dest_eq(r.p.concl(i))) else {
                    return Err("BETA without a redex".into());
                };
                let (v, b) = (vars.rename_original(r.p, i, v), vars.rename_original(r.p, i, b));
                let f = r.p.abs(v, b);
                let t = r.p.app(f, v);
                r.infer(Rule::Beta, &[t])
            }
            Rule::Abs => {
                let v = vars.rename_original(r.p, i, r.p.arg(i, 0));
                let th = self.theorem(r, r.p.arg(i, 1))?;
                r.infer(Rule::Abs, &[v, th])
            }
            Rule::InstType => {
                let th = self.theorem(r, r.p.arg(i, 0))?;
                r.inst_type(th, &r.p.pairs(i))
            }
            Rule::Axiom | Rule::Define | Rule::TypeDef | Rule::TypeDefRep | Rule::Given => Ok(i),
            Rule::Inst => Err("INST without a plan".into()),
            rule => self.join(r, Join::Rule(rule), [r.p.arg(i, 0), r.p.arg(i, 1)]),
        }
    }

    fn join(&mut self, r: &mut Rebuild, join: Join, [a, b]: [General; 2]) -> Result<Thm> {
        let (a, b) = (self.theorem(r, a)?, self.theorem(r, b)?);
        match join {
            Join::Rule(rule) => r.apply(rule, &[a, b]),
            Join::Cut => r.cut(a, b),
        }
    }

    /// Makes a pending INST.
    fn instance(&mut self, r: &mut Rebuild, i: Thm) -> Result<Thm> {
        let pending = &self.plan.pending[&i];
        let values = pending.values.clone();
        let th = self.theorem(r, pending.general)?;
        let mut pairs = vec![];
        for (v, t) in values {
            let (x, t) = (self.plan.vars.name(r.p, v), self.plan.vars.rename(r.p, t));
            if x != t && pairs.iter().all(|q: &(u32, u32)| q.0 != x) {
                pairs.push((x, r.p.named(t)));
            }
        }
        r.inst(th, &pairs)
    }
}

#[cfg(test)]
mod tests;
