use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::{Proof, Result, Rule, Thm};

pub struct Trivial;

impl Pass for Trivial {
    fn name(&self) -> &'static str {
        "trivial"
    }
    fn about(&self) -> &'static str {
        "replaces chains that prove reflexivity or a singleton assumption with one inference"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let (new, counts) = Rebuild::new(p).finish(&mut Replace, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

struct Replace;

impl Rewrite for Replace {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        if r.p.rule(i).is_fixed() || matches!(r.p.rule(i), Rule::Assume | Rule::Refl) {
            return Ok(None);
        }
        let concl = r.p.concl(i);
        let hyps = r.p.hyps_id(i);
        if r.p.hyps(hyps).is_empty() {
            if let Some((left, _)) = r.p.dest_eq(concl).filter(|(left, right)| left == right) {
                r.counts.add("reflexive theorem");
                return r.infer(Rule::Refl, &[left]).map(Some);
            }
        }
        if let &[hyp] = r.p.hyps(hyps) {
            if hyp == r.p.alpha(concl) {
                r.counts.add("assumed conclusion");
                return r.infer(Rule::Assume, &[concl]).map(Some);
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::run_on;

    #[test]
    fn reflexive_congruence_needs_one_inference() {
        let (before, after) = run_on(&Trivial, |p, [x, _, _]| {
            let ty = p.type_of(x);
            let name = p.name("f");
            let fun = p.fun_ty(ty, ty);
            let f = p.var(name, fun);
            let a = p.refl(f)?;
            let b = p.refl(x)?;
            let c = p.mk_comb(a, b)?;
            Ok(vec![c])
        });
        assert_eq!(before.proof.len(), 3);
        assert_eq!(after.proof.len(), 1);
        assert_eq!(after.proof.rule(after.outline.named[0].0), Rule::Refl);
    }

    #[test]
    fn reflexive_congruence_can_require_a_hypothesis() {
        let (before, after) = run_on(&Trivial, |p, [x, y, _]| {
            let h = p.eq(x, x);
            let a = p.assume(h)?;
            let result = p.mk_abs(y, a)?;
            Ok(vec![result])
        });
        assert_eq!(before.proof.len(), 2);
        assert_eq!(after.proof.len(), 2);
        assert_eq!(after.proof.rule(after.outline.named[0].0), Rule::Abs);
    }

    #[test]
    fn an_instantiated_assumption_needs_one_inference() {
        let (before, after) = run_on(&Trivial, |p, [x, y, _]| {
            let h = p.eq(x, x);
            let a = p.assume(h)?;
            let result = p.inst(a, &[(x, y)])?;
            Ok(vec![result])
        });
        assert_eq!(before.proof.len(), 2);
        assert_eq!(after.proof.len(), 1);
        assert_eq!(after.proof.rule(after.outline.named[0].0), Rule::Assume);
    }
}
