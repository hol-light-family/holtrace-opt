//! Rebuilds a proof bottom-up, with a hook for every inference.
//!
//! Most passes look like this: plan on the given proof, then prove every
//! needed theorem again from the new proofs of its premises, at some places
//! in a different way. [`Rebuild`] does the second part. A pass implements
//! [`Rewrite`]; where it has nothing to say, the inference is copied by a
//! *smart constructor*, which leaves out steps without effect.
//!
//! Every sequent (hypotheses and conclusion up to alpha-equivalence) is
//! built once: a second derivation returns the first theorem.

use crate::outline::Outline;
use crate::pass::Counts;
use inspect::util::{mix, IdTable, NONE};
use inspect::{Proof, Result, Rule, Thm, Tm, Ty};

/// What a pass does differently.
pub trait Rewrite {
    /// A new proof of the original theorem `i`, or None for a plain copy.
    /// It must have the same conclusion up to alpha-equivalence, and may
    /// have fewer hypotheses. Use [`Rebuild::image`] for the new versions of
    /// other original theorems; asking for a theorem that depends on `i`
    /// would recurse for ever.
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>>;
}

/// Counts rewrites that failed or proved something else. Each one is a
/// mistake in a pass, but only costs its gain.
pub const REFUSED: &str = "refused rewrites";

/// Copies everything.
pub struct Copy;
impl Rewrite for Copy {
    fn rewrite(&mut self, _: &mut Rebuild, _: Thm) -> Result<Option<Thm>> {
        Ok(None)
    }
}

pub struct Rebuild<'a> {
    /// For looking at theorems and making terms. New theorems must come from
    /// the functions of `Rebuild`; [`infer`](Self::infer) and `finish` check
    /// this.
    pub p: &'a mut Proof,
    /// The original inferences are `0..originals`; new ones follow.
    pub originals: Thm,
    /// How often each simplification applied, for the report.
    pub counts: Counts,
    /// Fail on the first refused rewrite. The tests do, to find mistakes.
    pub strict: bool,
    /// new version of each original theorem
    images: Vec<Thm>,
    /// the original theorem for which each new inference was made
    owners: Vec<Thm>,
    /// finds the new inference with a sequent
    built: IdTable,
    current: Thm,
}

impl<'a> Rebuild<'a> {
    /// `p` must be compact: every inference is needed.
    pub fn new(p: &'a mut Proof) -> Self {
        let n = p.len();
        Rebuild {
            p,
            originals: n,
            counts: Counts::default(),
            strict: cfg!(test),
            images: vec![NONE; n as usize],
            owners: vec![],
            built: IdTable::default(),
            current: 0,
        }
    }

    /// The new version of the original theorem `i`.
    ///
    /// If the rewrite fails or proves something else, the inference is copied
    /// instead, and [`REFUSED`] counts it. The copy always works: with
    /// premises that say at least as much, every rule applies again and
    /// gives at least as much. So a pass cannot fail here, whatever the
    /// rewrite does.
    pub fn image(&mut self, w: &mut dyn Rewrite, i: Thm) -> Result<Thm> {
        if self.images[i as usize] == NONE {
            let outer = std::mem::replace(&mut self.current, i);
            let proposed = match w.rewrite(self, i) {
                Ok(Some(r)) if !self.proves(r, i) => Err(format!("the new version of theorem {i} says something else").into()),
                r => r,
            };
            self.current = i;
            let r = match proposed {
                Ok(Some(r)) => r,
                Ok(None) => self.copy(w, i)?,
                Err(e) if self.strict => return Err(e),
                Err(_) => {
                    self.counts.add(REFUSED);
                    self.copy(w, i)?
                }
            };
            self.current = outer;
            self.images[i as usize] = r;
        }
        Ok(self.images[i as usize])
    }

    /// Does `new` say at least what `i` says: the same conclusion up to
    /// alpha-equivalence, and no other hypotheses?
    pub fn proves(&mut self, new: Thm, i: Thm) -> bool {
        let ((h, c), (g, d)) = (self.p.sequent(i), self.p.sequent(new));
        c == d && self.p.hyps_subset(g, h)
    }

    /// Declares new inferences to belong to the original theorem `i`, which
    /// decides where they are written; returns the previous owner. `image`
    /// does this by itself.
    pub fn set_owner(&mut self, i: Thm) -> Thm {
        std::mem::replace(&mut self.current, i)
    }

    /// The same inference from the images of its premises.
    pub fn copy(&mut self, w: &mut dyn Rewrite, i: Thm) -> Result<Thm> {
        if let Some((lemma, th)) = self.dest_cut(i) {
            let (a, b) = (self.image(w, lemma)?, self.image(w, th)?);
            return self.cut(a, b);
        }
        let mut new = [NONE; 2];
        let n = self.p.premises(i).len();
        for (k, new) in new[..n].iter_mut().enumerate() {
            *new = self.image(w, self.p.premises(i)[k])?;
        }
        self.same_rule(i, &new[..n])
    }

    /// The rule of the original theorem `i`, applied to other premises.
    pub fn same_rule(&mut self, i: Thm, premises: &[Thm]) -> Result<Thm> {
        match (self.p.rule(i), premises) {
            // axioms and definitions stay the lines they are
            (Rule::Axiom | Rule::Define | Rule::TypeDef | Rule::TypeDefRep | Rule::Given, _) => Ok(i),
            (Rule::Abs, &[a]) => self.infer(Rule::Abs, &[self.p.arg(i, 0), a]),
            (Rule::Inst, &[a]) => self.inst(a, &self.p.pairs(i)),
            (Rule::InstType, &[a]) => self.inst_type(a, &self.p.pairs(i)),
            (rule, &[_, _]) => self.apply(rule, premises),
            (rule, _) => self.infer(rule, &[self.p.arg(i, 0)]),
        }
    }

    /// A rule that has only premises as arguments.
    pub fn apply(&mut self, rule: Rule, premises: &[Thm]) -> Result<Thm> {
        match (rule, premises) {
            (Rule::EqMp, &[a, b]) => self.eq_mp(a, b),
            (Rule::Trans, &[a, b]) => self.trans(a, b),
            _ => self.infer(rule, premises),
        }
    }

    /// Splits a cut, `EQ_MP (DEDUCT_ANTISYM lemma' th) lemma`, in which
    /// `lemma'` and `lemma` have the same conclusion: (lemma, th).
    pub fn dest_cut(&self, i: Thm) -> Option<(Thm, Thm)> {
        dest_cut(self.p, i)
    }

    // ---- smart constructors ----

    /// Applies a rule as it is; the sequent is still built only once.
    pub fn infer(&mut self, rule: Rule, args: &[u32]) -> Result<Thm> {
        self.check_length()?;
        let next = self.p.len();
        let mut hash = 0;
        let r = self.p.infer_like(self.current, rule, args, |p, (h, c)| {
            hash = mix(h, c, 0);
            self.built.find(hash, |i| p.hyps_id(i) == h && p.known_alpha(p.concl(i)) == Some(c))
        })?;
        if r == next {
            self.built.insert(hash, r);
            self.owners.push(self.current);
        }
        Ok(r)
    }

    /// As [`infer`](Self::infer), but without looking for the same sequent. For
    /// a theorem that only differs in its bound names from one that is there.
    pub fn infer_again(&mut self, rule: Rule, args: &[u32]) -> Result<Thm> {
        self.check_length()?;
        let r = self.p.infer(rule, args)?;
        self.owners.push(self.current);
        Ok(r)
    }

    /// Fails if somebody else has added or dropped theorems: then the numbers
    /// in our tables mean nothing.
    fn check_length(&self) -> Result<()> {
        match self.p.len() as usize == self.originals as usize + self.owners.len() {
            true => Ok(()),
            false => Err("a pass has changed the proof behind the back of Rebuild".into()),
        }
    }

    /// Is the theorem `t = t`, up to alpha-equivalence?
    pub fn is_refl(&mut self, i: Thm) -> bool {
        let c = self.p.concl(i);
        self.p.dest_eq(c).is_some_and(|(l, r)| self.p.alpha_eq(l, r))
    }

    /// EQ_MP; with `p = p` it is just the theorem. With DEDUCT_ANTISYM a b it
    /// is `b`, if that does not assume `p`.
    pub fn eq_mp(&mut self, eq: Thm, th: Thm) -> Result<Thm> {
        if self.is_refl(eq) {
            self.counts.add("EQ_MP with REFL");
            return Ok(th);
        }
        if self.p.rule(eq) == Rule::Deduct {
            let (b, a) = (self.p.arg(eq, 1), self.p.sequent(th).1);
            if !self.p.hyps_contain(self.p.hyps_id(b), a) {
                self.counts.add("EQ_MP with DEDUCT_ANTISYM");
                return Ok(b);
            }
        }
        self.infer(Rule::EqMp, &[eq, th])
    }

    /// From `a = b`: `b = a`, in three inferences and two REFL, or in one for
    /// DEDUCT_ANTISYM.
    pub fn sym(&mut self, th: Thm) -> Result<Thm> {
        if self.is_refl(th) {
            return Ok(th);
        }
        if self.p.rule(th) == Rule::Deduct {
            return self.infer(Rule::Deduct, &[self.p.arg(th, 1), self.p.arg(th, 0)]);
        }
        let (a, _) = self.p.dest_eq(self.p.concl(th)).ok_or("SYM: not an equation")?;
        let eq = self.p.eq_const(self.p.type_of(a));
        let (eq, a) = (self.infer(Rule::Refl, &[eq])?, self.infer(Rule::Refl, &[a])?);
        let e = self.infer(Rule::Comb, &[eq, th])?;
        let e = self.infer(Rule::Comb, &[e, a])?;
        self.infer(Rule::EqMp, &[e, a])
    }

    /// TRANS; `t = t` is left out.
    pub fn trans(&mut self, a: Thm, b: Thm) -> Result<Thm> {
        if self.is_refl(a) {
            self.counts.add("TRANS with REFL");
            return Ok(b);
        }
        if self.is_refl(b) {
            self.counts.add("TRANS with REFL");
            return Ok(a);
        }
        self.infer(Rule::Trans, &[a, b])
    }

    /// From G |- a and H |- p: G, H - a |- p. Nothing happens if `a` is no
    /// hypothesis, or if the lemma just assumes it.
    pub fn cut(&mut self, lemma: Thm, th: Thm) -> Result<Thm> {
        let (g, a) = self.p.sequent(lemma);
        if !self.p.hyps_contain(self.p.hyps_id(th), a) {
            self.counts.add("cut without use");
            return Ok(th);
        }
        if self.p.hyps(g) == [a] {
            self.counts.add("cut with ASSUME");
            return Ok(th);
        }
        let e = self.infer(Rule::Deduct, &[lemma, th])?;
        self.infer(Rule::EqMp, &[e, lemma])
    }

    /// Is the variable `v` free in the theorem?
    pub fn is_free(&self, v: Tm, i: Thm) -> bool {
        self.p.is_free(v, self.p.concl(i)) || self.p.hyps(self.p.hyps_id(i)).iter().any(|&h| self.p.is_free(v, h))
    }

    /// INST without the pairs that have no effect.
    pub fn inst(&mut self, th: Thm, pairs: &[(Tm, Tm)]) -> Result<Thm> {
        let mut args = vec![th];
        for (k, &(v, t)) in pairs.iter().enumerate() {
            // the first pair for a variable counts, also if it does nothing
            if v != t && self.is_free(v, th) && pairs[..k].iter().all(|q| q.0 != v) {
                args.extend([v, t]);
            }
        }
        if args.len() < 2 * pairs.len() + 1 {
            self.counts.add("INST pairs without effect");
        }
        if args.len() == 1 {
            return Ok(th);
        }
        self.infer(Rule::Inst, &args)
    }

    /// The type variables of a theorem.
    pub fn type_vars(&self, i: Thm) -> Vec<Ty> {
        let mut v = vec![];
        self.p.term_type_vars(self.p.concl(i), &mut v);
        for &h in self.p.hyps(self.p.hyps_id(i)) {
            self.p.term_type_vars(h, &mut v);
        }
        v
    }

    /// INST_TYPE without the pairs that have no effect.
    pub fn inst_type(&mut self, th: Thm, pairs: &[(Ty, Ty)]) -> Result<Thm> {
        let vars = self.type_vars(th);
        let mut args = vec![th];
        for (k, &(v, y)) in pairs.iter().enumerate() {
            if v != y && vars.contains(&v) && pairs[..k].iter().all(|q| q.0 != v) {
                args.extend([v, y]);
            }
        }
        if args.len() == 1 {
            return Ok(th);
        }
        self.infer(Rule::InstType, &args)
    }

    // ---- result ----

    /// Rebuilds the named theorems and the premises of type definitions.
    /// New inferences are written where their owners were.
    pub fn finish(mut self, w: &mut dyn Rewrite, o: &Outline) -> Result<(Outline, Counts)> {
        let mut new = Outline::default();
        for i in 0..self.originals {
            if self.p.rule(i) == Rule::TypeDef {
                let premise = o.premises(self.p, i)[0];
                let j = self.image(w, premise)?;
                new.typedef_premises.push((i, j));
            }
        }
        for (i, name) in &o.named {
            new.named.push((self.image(w, *i)?, name.clone()));
        }
        self.check_length()?;
        new.order = Some(self.order());
        Ok((new, self.counts))
    }

    /// New inferences sorted by owner, definitions at their own place.
    fn order(&self) -> Vec<Thm> {
        let mut by_owner: Vec<Thm> = (0..self.owners.len() as u32).collect();
        by_owner.sort_by_key(|&j| self.owners[j as usize]);
        let mut new = by_owner.into_iter().peekable();
        let mut order = Vec::with_capacity(self.owners.len());
        for i in 0..self.originals {
            if self.p.rule(i).is_fixed() {
                order.push(i);
            }
            while let Some(j) = new.next_if(|&j| self.owners[j as usize] == i) {
                order.push(self.originals + j);
            }
        }
        order
    }
}

/// Splits a cut, `EQ_MP (DEDUCT_ANTISYM lemma' th) lemma`: (lemma, th).
pub fn dest_cut(p: &Proof, i: Thm) -> Option<(Thm, Thm)> {
    if p.rule(i) != Rule::EqMp {
        return None;
    }
    let (e, lemma) = (p.arg(i, 0), p.arg(i, 1));
    // EQ_MP has checked that the conclusions agree
    (p.rule(e) == Rule::Deduct).then(|| (lemma, p.arg(e, 1)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Proposes nonsense or fails, except for the first theorem.
    struct Wrong;
    impl Rewrite for Wrong {
        fn rewrite(&mut self, _: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
            match i % 3 {
                0 => Err("no idea".into()),
                1 => Ok(Some(0)),
                _ => Ok(None),
            }
        }
    }

    /// Whatever a rewrite proposes, the result is right.
    #[test]
    fn refused_rewrites_are_copied() {
        for seed in 0..200 {
            let (p, o) = crate::testing::random_proof(seed, 100);
            let before = crate::pipeline::State::new(&p, &o).unwrap();
            let mut p = before.proof.clone();
            let mut r = Rebuild::new(&mut p);
            r.strict = false;
            let (mut new, counts) = r.finish(&mut Wrong, &before.outline).unwrap();
            assert!(counts.0[REFUSED] > 0);
            crate::outline::restate_all(&mut p, &before.outline, &mut new).unwrap();
            let after = crate::pipeline::State::new(&p, &new).unwrap();
            crate::testing::assert_same_theorems(&before, &after);
            let mut p = before.proof.clone();
            assert!(Rebuild::new(&mut p).finish(&mut Wrong, &before.outline).is_err());
        }
    }

    /// In `INST [x := x; x := y]` the first pair counts, so it does nothing.
    /// Leaving out only that pair would turn it into `INST [x := y]`.
    #[test]
    fn first_pair_for_a_variable_counts() {
        let mut p = Proof::new();
        let (b, x, y) = (p.bool_ty, p.name("x"), p.name("y"));
        let (x, y) = (p.var(x, b), p.var(y, b));
        let a = p.assume(x).unwrap();
        let i = p.infer(Rule::Inst, &[a, x, x, x, y]).unwrap();
        assert_eq!((p.concl(i), p.pairs(i)), (x, vec![(x, x)]));
        let mut r = Rebuild::new(&mut p);
        let new = r.image(&mut Copy, i).unwrap();
        assert_eq!(r.p.rule(new), Rule::Assume);
        assert_eq!(r.inst(a, &[(x, x), (x, y)]).unwrap(), a);

        let (s, t) = (r.p.name("A"), r.p.name("B"));
        let (s, t) = (r.p.type_var(s), r.p.type_var(t));
        let v = r.p.name("v");
        let v = r.p.var(v, s);
        let e = r.p.refl(v).unwrap();
        assert_eq!(r.inst_type(e, &[(s, s), (s, t)]).unwrap(), e);
    }
}
