//! The hypotheses of every theorem as HOL Light has them.
//!
//! The kernel here keeps hypotheses as a set of nameless terms. A line that
//! states a theorem must list them as terms with names, in the order and
//! with the bound names that HOL Light gives them: checkers compare exactly.
//! Rules choose bound names, for example when two premises have hypotheses
//! that differ only in these. So this repeats what the rules of HOL Light's
//! `fusion.ml` do with hypotheses.

use crate::outline::Renamed;
use compact::order::{compare, compare_as};
use inspect::util::{chain, mix, FastMap};
use inspect::{Proof, Rule, Term, Thm, Tm};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::ops::Range;

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Hyp {
    pub named: Tm,
    /// the same term without bound names
    nameless: Tm,
}

/// The number of a list of hypotheses.
type List = u32;
const EMPTY: List = 0;
/// Unions to remember.
const UNIONS: usize = 1 << 16;

#[derive(Clone)]
pub struct Claims {
    /// for each theorem
    lists: Vec<List>,
    /// where each list is in `hyps`
    places: Vec<Range<usize>>,
    hyps: Vec<Hyp>,
    /// lists by their hash; if two have the same one, only the first
    known: FastMap<u64, List>,
    /// two lists, their union, and the nodes compared for it
    unions: Vec<(List, List, List, u64)>,
    /// Only for [`compared`]: counts `nodes`, and leaves out hypotheses without
    /// bound variables, since they look the same everywhere.
    counts: bool,
    nodes: u64,
    /// what [`Claims::compare`] has found
    pairs: FastMap<(Tm, Tm), u64>,
}

impl Default for Claims {
    fn default() -> Self {
        Claims {
            lists: vec![],
            places: std::iter::once(0..0).collect(),
            hyps: vec![],
            known: FastMap::default(),
            unions: vec![(EMPTY, EMPTY, EMPTY, 0); UNIONS],
            counts: false,
            nodes: 0,
            pairs: FastMap::default(),
        }
    }
}

/// The nodes that a kernel visits where a rule compares terms that are equal
/// but have other bound names. `alphaorder` of HOL Light passes over shared
/// parts only as long as the names agree. Below `!x. t` and `!y. t'` it walks
/// both terms as trees, which can be exponentially larger than the graphs.
///
/// Comparisons of different terms are left out. They mostly end early, and
/// the outputs for 60 proofs came close to what a checker visits. Linear in
/// the size of the proof. Adds terms to it, the instances of hypotheses.
pub fn compared(p: &mut Proof) -> u64 {
    let mut c = Claims { counts: true, ..Claims::default() };
    (0..p.len()).for_each(|i| c.add(p, i));
    c.nodes
}

impl Claims {
    /// For all theorems of the proof. Adds terms to it.
    pub fn new(p: &mut Proof) -> Claims {
        let mut c = Claims::default();
        (0..p.len()).for_each(|i| c.add(p, i));
        c
    }

    /// Those of theorem `i`, in order.
    pub fn hyps(&self, i: Thm) -> &[Hyp] {
        self.list(self.lists[i as usize])
    }

    /// The same if constants and types have other names, which can change the
    /// order.
    pub fn hyps_as(&self, p: &Proof, i: Thm, names: Option<&Renamed>) -> Cow<'_, [Hyp]> {
        let hyps = self.hyps(i);
        match names.filter(|n| hyps.len() > 1 && !n.is_empty()) {
            None => hyps.into(),
            Some(names) => {
                let mut v = hyps.to_vec();
                v.sort_by(|a, b| compare_as(p, names, a.nameless, b.nameless));
                v.into()
            }
        }
    }

    /// Adds the next theorem, whose number is `i`.
    pub fn add(&mut self, p: &mut Proof, i: Thm) {
        debug_assert_eq!(i as usize, self.lists.len());
        let premise = |k: usize| self.lists[p.premises(i)[k] as usize];
        let list = match p.rule(i) {
            Rule::Refl | Rule::Beta | Rule::Axiom | Rule::Define | Rule::TypeDef | Rule::TypeDefRep => EMPTY,
            Rule::Given => {
                let hyps = p.term_args(i)[1..].to_vec();
                let mut v: Vec<Hyp> = hyps.into_iter().map(|named| Hyp { named, nameless: p.alpha(named) }).collect();
                v.retain(|h| !self.counts || h.named != h.nameless);
                v.sort_by(|a, b| compare(p, a.nameless, b.nameless));
                self.insert(&v)
            }
            Rule::Assume => {
                let named = p.arg(i, 0);
                let nameless = p.alpha(named);
                if self.counts && named == nameless {
                    EMPTY
                } else {
                    self.insert(&[Hyp { named, nameless }])
                }
            }
            Rule::Abs => premise(0),
            rule @ (Rule::Comb | Rule::Trans | Rule::EqMp) => {
                let (a, b) = (premise(0), premise(1));
                if self.counts && rule != Rule::Comb {
                    let [x, y] = [0, 1].map(|k| p.concl(p.premises(i)[k]));
                    let sides = |t| p.dest_eq(t).expect("the kernel has checked it");
                    let (x, y) = if rule == Rule::Trans { (sides(x).1, sides(y).0) } else { (sides(x).0, y) };
                    let nodes = self.compare(p, x, y);
                    self.count(nodes);
                }
                self.union(p, a, b)
            }
            Rule::Deduct => {
                let [a, b] = [0, 1].map(|k| p.premises(i)[k]);
                let [x, y] = [a, b].map(|j| p.concl(j)).map(|named| Hyp { named, nameless: p.alpha(named) });
                let (a, b) = (self.without(p, self.lists[a as usize], y), self.without(p, self.lists[b as usize], x));
                self.union(p, a, b)
            }
            rule @ (Rule::Inst | Rule::InstType) => {
                let j = p.premises(i)[0];
                if p.hyps(p.hyps_id(j)).is_empty() {
                    EMPTY
                } else {
                    let pairs: Vec<(u32, u32)> = p.args(i)[1..].chunks_exact(2).map(|x| (x[0], x[1])).collect();
                    // a value can bring bound variables into any hypothesis
                    let binds = rule == Rule::Inst && pairs.iter().any(|x| !p.is_nameless(x.0) || !p.is_nameless(x.1));
                    let more = if self.counts && binds { self.left_out(p, j) } else { vec![] };
                    let f = |p: &mut Proof, t| if rule == Rule::Inst { p.subst(&pairs, t) } else { p.subst_types(&pairs, t) };
                    self.image(premise(0), more, p, f)
                }
            }
        };
        debug_assert!(self.counts || self.list(list).len() == p.hyps(p.hyps_id(i)).len());
        self.lists.push(list);
    }

    fn list(&self, a: List) -> &[Hyp] {
        &self.hyps[self.places[a as usize].clone()]
    }

    fn insert(&mut self, hyps: &[Hyp]) -> List {
        if hyps.is_empty() {
            return EMPTY;
        }
        let hash = hyps.iter().fold(hyps.len() as u64, |h, t| chain(h, t.named as u64));
        if let Some(&a) = self.known.get(&hash).filter(|&&a| self.list(a) == hyps) {
            return a;
        }
        let start = self.hyps.len();
        self.hyps.extend_from_slice(hyps);
        self.places.push(start..self.hyps.len());
        let a = self.places.len() as List - 1;
        self.known.entry(hash).or_insert(a);
        a
    }

    /// `term_union`: of two that differ only in bound names, the one of `a`.
    fn union(&mut self, p: &Proof, a: List, b: List) -> List {
        if a == b || b == EMPTY {
            return a;
        }
        if a == EMPTY {
            return b;
        }
        let at = mix(a, b, 5) as usize % UNIONS;
        if (self.unions[at].0, self.unions[at].1) != (a, b) {
            let mut both = vec![];
            let v = merge(p, self.list(a), self.list(b), |x, y| both.push((x, y)));
            let nodes = if self.counts { both.iter().map(|&(x, y)| self.compare(p, x, y)).sum() } else { 0 };
            self.unions[at] = (a, b, self.insert(&v), nodes);
        }
        self.count(self.unions[at].3);
        self.unions[at].2
    }

    /// `term_remove`
    fn without(&mut self, p: &Proof, a: List, t: Hyp) -> List {
        match self.list(a).iter().position(|h| h.nameless == t.nameless) {
            None => a,
            Some(k) => {
                let mut v = self.list(a).to_vec();
                let h = v.remove(k);
                if self.counts {
                    let nodes = self.compare(p, h.named, t.named);
                    self.count(nodes);
                }
                self.insert(&v)
            }
        }
    }

    fn count(&mut self, nodes: u64) {
        self.nodes = self.nodes.saturating_add(nodes);
    }

    /// The nodes that `alphaorder` visits for two terms that are equal up to
    /// bound names, at most 2^40.
    fn compare(&mut self, p: &Proof, x: Tm, y: Tm) -> u64 {
        const MOST: u64 = 1 << 40;
        if x == y {
            return 0;
        }
        if let Some(&n) = self.pairs.get(&(x, y)) {
            return n;
        }
        let n = match (p.term(x), p.term(y)) {
            (Term::App { fun: f, arg: a }, Term::App { fun: g, arg: b }) => 1 + self.compare(p, f, g) + self.compare(p, a, b),
            (Term::Abs { var: v, body: s }, Term::Abs { var: w, body: t }) if v == w => 1 + self.compare(p, s, t),
            _ => p.tree_size(x) as u64,
        };
        self.pairs.insert((x, y), n.min(MOST));
        n.min(MOST)
    }

    /// The hypotheses of theorem `i` that are not in its list.
    fn left_out(&self, p: &Proof, i: Thm) -> Vec<Hyp> {
        let hyps = p.hyps(p.hyps_id(i)).iter();
        hyps.filter(|&&t| p.is_named(t)).map(|&t| Hyp { named: t, nameless: t }).collect()
    }

    /// `term_image`: of two that become equal up to bound names, the first.
    /// `more` are hypotheses that are not in the list.
    fn image(&mut self, a: List, more: Vec<Hyp>, p: &mut Proof, f: impl Fn(&mut Proof, Tm) -> Tm) -> List {
        let mut v = self.list(a).to_vec();
        if !more.is_empty() {
            v.extend(more);
            v.sort_by(|a, b| compare(p, a.nameless, b.nameless));
        }
        let mut changed = false;
        for h in &mut v {
            let named = f(p, h.named);
            if named != h.named {
                changed = true;
                *h = Hyp { named, nameless: p.alpha(named) };
            }
        }
        if !changed {
            return a;
        }
        if self.counts {
            v.retain(|h| h.named != h.nameless);
        }
        // a stable sort
        v.sort_by(|a, b| compare(p, a.nameless, b.nameless));
        v.dedup_by_key(|h| h.nameless);
        self.insert(&v)
    }
}

/// `both` gets the terms that are in both lists.
fn merge(p: &Proof, mut a: &[Hyp], mut b: &[Hyp], mut both: impl FnMut(Tm, Tm)) -> Vec<Hyp> {
    let mut v = Vec::with_capacity(a.len() + b.len());
    while let (Some(x), Some(y)) = (a.first(), b.first()) {
        let order = compare(p, x.nameless, y.nameless);
        if order == Ordering::Equal {
            both(x.named, y.named);
        }
        v.push(if order == Ordering::Greater { *y } else { *x });
        if order != Ordering::Greater {
            a = &a[1..];
        }
        if order != Ordering::Less {
            b = &b[1..];
        }
    }
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;
    use crate::testing::{assume_eq, cut};

    fn var(p: &mut Proof, s: &str) -> Tm {
        let n = p.name(s);
        p.var(n, p.bool_ty)
    }

    /// `\v. t`, where `t` has `v` 2^`depth` times.
    fn wide(p: &mut Proof, v: &str, depth: u32) -> Tm {
        let v = var(p, v);
        let t = (0..depth).fold(v, |t, _| p.eq(t, t));
        p.abs(v, t)
    }

    #[test]
    fn a_walk_starts_at_the_first_other_name() {
        let mut p = Proof::new();
        let [s, t] = ["x", "y"].map(|v| wide(&mut p, v, 10));
        let tree = p.tree_size(s) as u64;
        assert!(tree > 1 << 10);
        let [a, b] = [s, t].map(|t| p.refl(t).unwrap());
        p.trans(a, a).unwrap();
        assert_eq!(compared(&mut p), 0);
        p.trans(a, b).unwrap();
        assert_eq!(compared(&mut p), tree);
        // the function comes first: `=` and `s` agree, `s` and `t` do not
        let [a, b] = [s, t].map(|t| p.eq(s, t)).map(|t| p.refl(t).unwrap());
        p.trans(a, b).unwrap();
        assert_eq!(compared(&mut p), 2 * tree + 1);
    }

    #[test]
    fn a_hypothesis_is_compared_when_it_goes() {
        for (lemma, walks) in [("x", false), ("y", true)] {
            let mut p = Proof::new();
            let [s, t] = ["x", lemma].map(|v| wide(&mut p, v, 5));
            let q = var(&mut p, "q");
            // q, s = s |- q = (s = s), then without its second hypothesis
            let th = assume_eq(&mut p, s, s).unwrap();
            let q = p.assume(q).unwrap();
            let th = p.deduct(q, th).unwrap();
            assert_eq!(compared(&mut p), 0);
            let lemma = p.refl(t).unwrap();
            let th = cut(&mut p, lemma, th).unwrap();
            assert_eq!(p.hyps(p.hyps_id(th)).len(), 1);
            // DEDUCT_ANTISYM_RULE removes it, and EQ_MP has the same names
            let e = 2 * p.tree_size(s) as u64 + 2;
            assert_eq!(compared(&mut p), if walks { e } else { 0 });
        }
    }

    /// The same from the complete lists, without anything remembered.
    fn compared_slowly(p: &mut Proof) -> u64 {
        fn visits(p: &Proof, x: Tm, y: Tm) -> u64 {
            match (p.term(x), p.term(y)) {
                _ if x == y => 0,
                (Term::App { fun: f, arg: a }, Term::App { fun: g, arg: b }) => 1 + visits(p, f, g) + visits(p, a, b),
                (Term::Abs { var: v, body: s }, Term::Abs { var: w, body: t }) if v == w => 1 + visits(p, s, t),
                _ => p.tree_size(x) as u64,
            }
        }
        let c = Claims::new(p);
        let mut nodes = 0;
        for i in 0..p.len() {
            let rule = p.rule(i);
            if !matches!(rule, Rule::EqMp | Rule::Trans | Rule::Comb | Rule::Deduct) {
                continue;
            }
            let [a, b] = [0, 1].map(|k| p.premises(i)[k]);
            let [x, y] = [a, b].map(|j| p.concl(j));
            let [mut s, mut t] = [a, b].map(|j| c.hyps(j).to_vec());
            match rule {
                Rule::EqMp => nodes += visits(p, p.dest_eq(x).unwrap().0, y),
                Rule::Trans => nodes += visits(p, p.dest_eq(x).unwrap().1, p.dest_eq(y).unwrap().0),
                Rule::Deduct => {
                    for (hyps, t) in [(&mut s, y), (&mut t, x)] {
                        let nameless = p.alpha(t);
                        hyps.iter().filter(|h| h.nameless == nameless).for_each(|h| nodes += visits(p, h.named, t));
                        hyps.retain(|h| h.nameless != nameless);
                    }
                }
                _ => {}
            }
            for h in &s {
                t.iter().filter(|k| k.nameless == h.nameless).for_each(|k| nodes += visits(p, h.named, k.named));
            }
        }
        nodes
    }

    /// A random theorem whose conclusion, or the given side of it, is `t` up to
    /// bound names.
    fn find(p: &mut Proof, random: &mut Random, t: Tm, side: Option<usize>) -> Option<Thm> {
        let t = p.alpha(t);
        let part = |p: &Proof, i| side.map_or(Some(p.concl(i)), |k| p.dest_eq(p.concl(i)).map(|s| [s.0, s.1][k]));
        let found: Vec<Thm> = (0..p.len()).filter(|&i| part(p, i).is_some_and(|s| p.alpha(s) == t)).collect();
        (!found.is_empty()).then(|| found[random.below(found.len() as u32) as usize])
    }

    /// Random steps from a few formulas, most of which are equal up to bound
    /// names or become so by INST.
    fn proof_with_variants(seed: u64) -> Proof {
        let mut p = Proof::new();
        let mut random = Random::new(seed);
        let [x, y, c, d] = ["x", "y", "c", "d"].map(|s| var(&mut p, s));
        let mut formulas = vec![c, d, p.eq(c, d)];
        for v in [x, y] {
            for t in [c, d, v] {
                let same = p.eq(v, t);
                let f = p.abs(v, same);
                formulas.push(p.eq(f, f));
            }
        }
        for &t in &formulas {
            p.assume(t).unwrap();
        }
        while p.len() < 150 {
            let [a, b] = [0; 2].map(|_| random.below(p.len()));
            match (random.below(6), p.dest_eq(p.concl(a))) {
                (0, _) if p.tree_size(p.concl(a)) < 1000 => {
                    let v = if random.coin() { c } else { d };
                    let t = formulas[random.below(formulas.len() as u32) as usize];
                    p.inst(a, &[(v, t)]).unwrap();
                }
                (1 | 2, Some((l, _))) => _ = find(&mut p, &mut random, l, None).map(|b| p.eq_mp(a, b).unwrap()),
                (3, Some((_, r))) => _ = find(&mut p, &mut random, r, Some(0)).map(|b| p.trans(a, b).unwrap()),
                _ => _ = p.deduct(a, b).unwrap(),
            }
        }
        p
    }

    #[test]
    fn the_count_is_that_of_the_complete_lists() {
        let mut sum = 0;
        for seed in 0..100 {
            let mut p = proof_with_variants(seed);
            let nodes = compared_slowly(&mut p);
            assert_eq!(compared(&mut p), nodes, "seed {seed}");
            sum += nodes;
        }
        assert!(sum > 1000, "{sum}");
    }
}
