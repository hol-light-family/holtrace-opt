//! Recognises the derived rules of HOL Light's `bool.ml` in a proof.
//!
//! `MP`, `SPEC`, `GEN` and the others are not kernel rules. Each is a few
//! kernel steps around an instance of a fixed lemma, and that lemma tells
//! which rule it was. For example, `MP ith th` is
//!
//! ```text
//! EQ_MP (cut th (INST [p, q] ([p] |- (p ==> q) = q))) ith
//! ```

use crate::analysis::{Lemmas, Shape};
use crate::rebuild::dest_cut;
use inspect::util::Bits;
use inspect::{Proof, Rule, Term, Thm, Tm};

/// How a theorem follows from others, in the terms of derived rules.
#[derive(Clone, Copy, Debug)]
pub enum Derived {
    /// Nothing below is of interest.
    Other,
    Inst(Thm),
    InstType(Thm),
    /// `th` without the hypothesis that `lemma` proves
    Cut {
        lemma: Thm,
        th: Thm,
    },
    /// `EQ_MP` with an equation `p = p`
    Same(Thm),
    /// any other `EQ_MP`
    Convert {
        eq: Thm,
        th: Thm,
    },
    /// `|- p = T` from `|- p`
    EqtIntro(Thm),

    // eliminations
    Conjunct1(Thm),
    Conjunct2(Thm),
    Mp {
        imp: Thm,
        th: Thm,
    },
    /// `[p] |- q` from `|- p ==> q`
    Undisch(Thm),
    /// `|- P t` from `|- !x. P x`
    Spec {
        all: Thm,
        at: Tm,
    },
    /// `|- p ==> F` from `|- ~p`
    NotElim(Thm),
    /// `|- q` from `|- !x. P x ==> q` and `|- ?x. P x`; without the second,
    /// that is a hypothesis of the result
    Choose {
        all: Thm,
        exists: Option<Thm>,
    },

    // introductions
    /// None: the left theorem is `p |- p`
    Conj {
        left: Option<Thm>,
        right: Thm,
    },
    Disch(Thm),
    Gen {
        var: Tm,
        th: Thm,
    },
    NotIntro(Thm),
    /// `|- ?x. P x` from `fact: |- P t`, by an instance `[P t] |- ?x. P x`
    /// of the lemma
    Exists {
        fact: Thm,
        lemma: Thm,
    },
    /// `|- p = q` from `|- p ==> q` and `|- q ==> p`
    ImpAntisym(Thm, Thm),
}

/// The derived rule behind every theorem. Linear.
pub fn derived_rules(p: &Proof, lemmas: &Lemmas, trivial: &Bits) -> Vec<Derived> {
    let mut v = Vec::with_capacity(p.len() as usize);
    for i in 0..p.len() {
        let rule = match p.rule(i) {
            Rule::Inst => Derived::Inst(p.arg(i, 0)),
            Rule::InstType => Derived::InstType(p.arg(i, 0)),
            Rule::EqMp => Reader { p, lemmas, trivial, below: &v }.eq_mp(i),
            _ => Derived::Other,
        };
        v.push(rule);
    }
    v
}

struct Reader<'a> {
    p: &'a Proof,
    lemmas: &'a Lemmas,
    trivial: &'a Bits,
    /// the rules of the theorems before this one
    below: &'a [Derived],
}

impl Reader<'_> {
    fn rule(&self, i: Thm) -> Derived {
        self.below[i as usize]
    }

    fn eq_mp(&self, i: Thm) -> Derived {
        let (eq, th) = (self.p.arg(i, 0), self.p.arg(i, 1));
        let is = |i: Thm, s: Shape| self.lemmas.is(i, s);
        if let Some((lemma, th)) = dest_cut(self.p, i) {
            return if is(th, Shape::Conjunct1) {
                Derived::Conjunct1(lemma)
            } else if is(th, Shape::Conjunct2) {
                Derived::Conjunct2(lemma)
            } else if is(th, Shape::Exists) {
                Derived::Exists { fact: lemma, lemma: th }
            } else {
                Derived::Cut { lemma, th }
            };
        }
        // lemmas with a hypothesis that has been proved
        if let Derived::Cut { lemma: fact, th: by } = self.rule(eq) {
            if is(by, Shape::Mp) {
                return self.choose(th, Some(fact)).unwrap_or(Derived::Mp { imp: th, th: fact });
            }
            if is(by, Shape::Conj) {
                return Derived::Conj { left: Some(fact), right: th };
            }
        }
        if is(eq, Shape::Mp) {
            return self.choose(th, None).unwrap_or(Derived::Undisch(th));
        }
        if is(eq, Shape::Conj) {
            return Derived::Conj { left: None, right: th };
        }
        if is(eq, Shape::Disch) {
            if let Some(y) = self.disch(th) {
                return Derived::Disch(y);
            }
        }
        if is(eq, Shape::Gen) {
            if let Some((var, th)) = self.gen(th) {
                return Derived::Gen { var, th };
            }
        }
        if is(eq, Shape::NotIntro) {
            return Derived::NotIntro(th);
        }
        if is(eq, Shape::NotElim) {
            return Derived::NotElim(th);
        }
        if is(eq, Shape::EqtIntro) {
            return Derived::EqtIntro(th);
        }
        if is(eq, Shape::ImpAntisym) {
            if let Derived::Conj { left: Some(a), right: b } = self.rule(th) {
                return Derived::ImpAntisym(a, b);
            }
        }
        if let Some(rule) = self.spec(eq, th) {
            return rule;
        }
        if self.trivial.get(eq) {
            return Derived::Same(th);
        }
        Derived::Convert { eq, th }
    }

    /// `MP (MP lemma all) exists`, given the inner `MP`.
    fn choose(&self, inner: Thm, exists: Option<Thm>) -> Option<Derived> {
        match self.rule(inner) {
            Derived::Mp { imp, th } if self.lemmas.is(imp, Shape::Choose) => Some(Derived::Choose { all: th, exists }),
            _ => None,
        }
    }

    /// `DISCH p y` shows `(p /\ q) = p` by `DEDUCT_ANTISYM` from
    /// `CONJ (ASSUME p) y` and `CONJUNCT1 (ASSUME (p /\ q))`. Both are cuts
    /// with an `ASSUME`, but a trace may leave these cuts out, because they
    /// have no effect.
    fn disch(&self, th: Thm) -> Option<Thm> {
        if self.p.rule(th) != Rule::Deduct {
            return None;
        }
        let is_assumed = |i: Thm| self.p.rule(i) == Rule::Assume;
        let (both, first) = (self.p.arg(th, 0), self.p.arg(th, 1));
        let is_first = self.lemmas.is(first, Shape::Conjunct1) || matches!(self.rule(first), Derived::Conjunct1(a) if is_assumed(a));
        match self.rule(both) {
            Derived::Conj { left, right } if is_first && left.is_none_or(is_assumed) => Some(right),
            _ => None,
        }
    }

    /// `GEN x y` shows `(\x. b) = (\x. T)` by `ABS x (EQT_INTRO y)`.
    fn gen(&self, th: Thm) -> Option<(Tm, Thm)> {
        if self.p.rule(th) != Rule::Abs {
            return None;
        }
        let (var, eq) = (self.p.arg(th, 0), self.p.arg(th, 1));
        match self.rule(eq) {
            Derived::EqtIntro(y) => Some((var, y)),
            _ if self.p.rule(eq) == Rule::Deduct && self.lemmas.is(self.p.arg(eq, 1), Shape::Truth) => Some((var, self.p.arg(eq, 0))),
            _ => None,
        }
    }

    /// `SPEC t all` gives `(\x. b) t` by `MP` with a lemma, or by a cut, and
    /// then reduces it by an instance `eq` of `BETA`.
    fn spec(&self, eq: Thm, th: Thm) -> Option<Derived> {
        let mut beta = eq;
        while matches!(self.p.rule(beta), Rule::Inst | Rule::InstType) {
            beta = self.p.arg(beta, 0);
        }
        if self.p.rule(beta) != Rule::Beta {
            return None;
        }
        let all = match self.rule(th) {
            Derived::Mp { imp, th } if self.lemmas.is(imp, Shape::Spec) => th,
            Derived::Cut { lemma, th } if self.lemmas.is(th, Shape::SpecHyp) => lemma,
            _ => return None,
        };
        let (redex, _) = self.p.dest_eq(self.p.concl(eq))?;
        let Term::App { arg, .. } = self.p.term(redex) else { return None };
        Some(Derived::Spec { all, at: arg })
    }
}
