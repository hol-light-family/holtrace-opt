//! Makes the INST of one theorem through common instances.
//!
//! `group` and `patterns` both look at all INST of a theorem at once and
//! choose instances that several of them can start from. They differ only
//! in this choice, the [`Plan`]; carrying it out is the same.

use crate::outline::Outline;
use crate::pass::Context;
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::{FastMap, NONE};
use inspect::{Proof, Result, Rule, Thm, Tm};

/// How to make an instance: the pairs, and what they are applied to.
pub struct Way {
    /// number of a common instance of the theorem
    pub from: usize,
    pub pairs: Vec<(Tm, Tm)>,
}

/// The common instances of one theorem.
pub struct Instances {
    /// by number, each after the one it is made from; 0 is the theorem
    /// itself, and its entry is not used
    pub common: Vec<Way>,
    /// how to make each INST of the theorem
    pub users: Vec<(Thm, Way)>,
}

pub trait Plan {
    /// What the statistics call a common instance.
    const COUNT: &'static str;
    /// The common instances for `users`, the INST of `th`. None leaves them
    /// as they are.
    fn plan(&mut self, p: &mut Proof, th: Thm, users: &[Thm]) -> Option<Instances>;
}

/// Rebuilds the proof with a plan for each theorem that has several INST.
pub fn run(p: &mut Proof, o: &Outline, cx: &mut Context, plan: impl Plan) -> Result<Outline> {
    let mut users: FastMap<Thm, Vec<Thm>> = FastMap::default();
    for i in (0..p.len()).filter(|&i| p.rule(i) == Rule::Inst) {
        users.entry(p.arg(i, 0)).or_default().push(i);
    }
    users.retain(|_, v| v.len() > 1);
    let mut b = Builder { plan, users, common: FastMap::default(), ways: FastMap::default() };
    let (new, counts) = Rebuild::new(p).finish(&mut b, o)?;
    cx.counts.merge(&counts);
    Ok(new)
}

struct Builder<P> {
    plan: P,
    /// the INST of each theorem that has no plan yet
    users: FastMap<Thm, Vec<Thm>>,
    /// the common instances of each theorem, and their proofs or NONE
    common: FastMap<Thm, Vec<(Way, Thm)>>,
    /// how to make each INST that has a plan
    ways: FastMap<Thm, Way>,
}

impl<P: Plan> Rewrite for Builder<P> {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        if r.p.rule(i) != Rule::Inst {
            return Ok(None);
        }
        let th = r.p.arg(i, 0);
        if let Some(found) = self.users.remove(&th).and_then(|users| self.plan.plan(r.p, th, &users)) {
            self.common.insert(th, found.common.into_iter().map(|w| (w, NONE)).collect());
            self.ways.extend(found.users);
        }
        let Some(way) = self.ways.remove(&i) else { return Ok(None) };
        let from = self.instance(r, th, way.from)?;
        r.inst(from, &way.pairs).map(Some)
    }
}

impl<P: Plan> Builder<P> {
    /// The common instance `n` of `th`.
    fn instance(&mut self, r: &mut Rebuild, th: Thm, n: usize) -> Result<Thm> {
        if n == 0 {
            return r.image(self, th);
        }
        let (way, built) = &self.common[&th][n];
        if *built != NONE {
            return Ok(*built);
        }
        let (from, pairs) = (way.from, way.pairs.clone());
        let from = self.instance(r, th, from)?;
        let new = r.inst(from, &pairs)?;
        r.counts.add(P::COUNT);
        self.common.get_mut(&th).expect("it was there")[n].1 = new;
        Ok(new)
    }
}
