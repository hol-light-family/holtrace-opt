//! Adds single inferences between sequents that are known already.
//!
//! For a node, every rule is run backwards: which pairs of known sequents
//! give it by `EQ_MP`, `TRANS`, `MK_COMB` or `DEDUCT_ANTISYM`, is it `REFL`
//! or `ASSUME`, and of which theorems is it an instance?
//!
//! The nodes are taken in batches: threads look for the steps of each node,
//! and then these are added in the order of the nodes. The only thing that the
//! nodes of a batch share is the budget of the search for instances, and its
//! size does not depend on the threads.

use super::graph::{Graph, Node, Step};
use crate::analysis::{Budget, Index, Matcher};
use inspect::util::{both, in_batches, FastMap, NONE};
use inspect::{Hyps, Proof, Result, Rule, Term, Tm, NO_HYPS};
use std::hash::Hash;

pub struct Closure {
    by_concl: Groups<Tm>,
    /// equations by their left side, their right side and both
    by_left: Groups<Tm>,
    by_right: Groups<Tm>,
    by_sides: Groups<(Tm, Tm)>,
    /// nodes `|- t = t` by t
    refl: FastMap<Tm, Node>,
    /// theorems without hypotheses
    general: Index,
    budget: Budget,
    /// steps for each search of the batch
    each: usize,
    matcher: Matcher,
    /// most new steps for each node and rule
    pub most: usize,
}

/// most pairs of premises, and most steps of the search for instances, for
/// each node and rule
const EFFORT: usize = 2000;
/// largest statement, in term nodes, that is used for instances
const MAX_SIZE: u32 = 200;
/// Steps of the search for instances for each node, on average. More make
/// little difference: on four finished proofs less than 0.02%.
const AVERAGE: usize = 150;

/// nodes that are treated at the same time
const BATCH: usize = 4096;

/// A premise that is not there yet: the node `|- t = t` for a term of the
/// node, see `Steps::refl`.
const NEW: Node = NONE - 1;

/// New steps for a node, in the order in which they are found.
#[derive(Default)]
struct Steps {
    assume: bool,
    /// is it `|- t = t`? Then REFL is the only step.
    is_refl: bool,
    pairs: Vec<(Rule, [Node; 2])>,
    /// nodes `|- t = t` to make for `pairs`, as first and second premise
    refl: [Option<Tm>; 2],
    /// theorems and what to put in for their variables
    instances: Vec<(Node, Vec<(Tm, Tm)>)>,
    /// steps in the index
    used: usize,
}

/// Nodes by a key, in one array.
struct Groups<K> {
    ranges: FastMap<K, (u32, u32)>,
    nodes: Vec<Node>,
}

impl<K: Hash + Eq + Ord + Copy> Groups<K> {
    fn new(mut pairs: Vec<(K, Node)>) -> Self {
        pairs.sort_unstable();
        let mut ranges = FastMap::default();
        let mut start = 0;
        for g in pairs.chunk_by(|a, b| a.0 == b.0) {
            ranges.insert(g[0].0, (start, start + g.len() as u32));
            start += g.len() as u32;
        }
        Groups { ranges, nodes: pairs.into_iter().map(|p| p.1).collect() }
    }
    fn get(&self, k: K) -> &[Node] {
        self.ranges.get(&k).map_or(&[], |r| &self.nodes[r.0 as usize..r.1 as usize])
    }
}

impl Closure {
    pub fn new(p: &Proof, g: &Graph, most: usize, threads: usize) -> Self {
        let (mut concl, mut left, mut right, mut sides) = (vec![], vec![], vec![], vec![]);
        let mut refl = FastMap::default();
        let mut small = vec![];
        for (n, s) in (0..).zip(&g.nodes) {
            concl.push((s.concl, n));
            if let Some((l, r)) = p.dest_eq(s.concl) {
                if l == r {
                    if s.hyps == NO_HYPS {
                        refl.insert(l, n);
                    }
                } else {
                    left.push((l, n));
                    right.push((r, n));
                    sides.push(((l, r), n));
                }
            }
            if s.hyps == NO_HYPS && p.has_vars(s.concl) && p.tree_size(s.concl) <= MAX_SIZE {
                small.push(n);
            }
        }
        let index = || {
            let mut general = Index::default();
            small.iter().for_each(|&n| general.insert(p, g.nodes[n as usize].concl, n));
            general
        };
        let (by_concl, by_left) = (|| Groups::new(concl), || Groups::new(left));
        let (by_right, by_sides) = (|| Groups::new(right), || Groups::new(sides));
        let ((by_concl, by_left), ((by_right, by_sides), general)) =
            both(threads, || both(threads, by_concl, by_left), || both(threads, || both(threads, by_right, by_sides), index));
        Closure {
            by_concl,
            by_left,
            by_right,
            by_sides,
            refl,
            general,
            budget: Budget::new(AVERAGE),
            each: 0,
            matcher: Matcher::default(),
            most,
        }
    }

    /// Adds steps that derive these nodes.
    pub fn close(&mut self, p: &mut Proof, g: &mut Graph, nodes: &[Node], threads: usize) -> Result<()> {
        self.matcher.learn(p);
        let look = |s: &(&mut Self, &mut Proof, &mut Graph, Result<()>), _: &mut (), &n: &Node| s.0.steps(s.1, s.2, n);
        let next = |s: &mut (&mut Self, &mut Proof, &mut Graph, Result<()>), batch: &[Node], found: Vec<Steps>, next: &[Node]| {
            let (c, p, g, result) = s;
            for (&n, s) in batch.iter().zip(found) {
                c.budget.spend(s.used);
                if result.is_ok() {
                    *result = c.add(p, g, n, s);
                }
            }
            c.each = c.budget.each(next.len(), EFFORT);
        };
        in_batches(threads, BATCH, nodes, (self, p, g, Ok(())), || (), look, next).3
    }

    fn add(&mut self, p: &mut Proof, g: &mut Graph, node: Node, s: Steps) -> Result<()> {
        if s.assume {
            let t = p.named(g.nodes[node as usize].concl);
            g.try_step(p, node, Rule::Assume, &[t], NONE)?;
        }
        if s.is_refl {
            let t = p.dest_eq(g.nodes[node as usize].concl).ok_or("not an equation")?.0;
            let t = p.named(t);
            g.try_step(p, node, Rule::Refl, &[t], NONE)?;
            return Ok(());
        }
        let mut new = [NONE; 2];
        for (n, t) in new.iter_mut().zip(s.refl) {
            if let Some(t) = t {
                *n = self.refl(p, g, t)?;
            }
        }
        for (rule, [a, b]) in s.pairs {
            let premises = [if a == NEW { new[0] } else { a }, if b == NEW { new[1] } else { b }];
            g.push(node, Step { rule: Some(rule), thm: NONE, terms: NONE, premises, next: NONE });
        }
        for (n, terms) in s.instances {
            g.push_instance(node, n, terms);
        }
        Ok(())
    }

    fn steps(&self, p: &Proof, g: &Graph, node: Node) -> Steps {
        let mut out = Steps::default();
        let s = &g.nodes[node as usize];
        let (h, c) = (s.hyps, s.concl);
        if matches!(p.rule(s.thm), Rule::Axiom | Rule::Define | Rule::TypeDef | Rule::TypeDefRep | Rule::Given) {
            return out;
        }
        out.assume = p.hyps_contain(h, c);
        if let Some((l, r)) = p.dest_eq(c) {
            if l == r {
                out.is_refl = true;
                return out;
            }
            self.trans(&mut self.pairs(p, g, node, Rule::Trans, &mut out), h, l, r);
            self.comb(p, g, node, h, l, r, &mut out);
            if p.type_of(l) == p.bool_ty {
                self.deduct(&mut self.pairs(p, g, node, Rule::Deduct, &mut out), h, l, r);
            }
        }
        self.eq_mp(&mut self.pairs(p, g, node, Rule::EqMp, &mut out), h, c);
        out.used = self.inst(p, g, node, c, &mut out.instances);
        out
    }

    fn eq_mp(&self, pairs: &mut Pairs, h: Hyps, c: Tm) {
        let p = pairs.p;
        for &e in self.by_right.get(c).iter().take(EFFORT) {
            let Some((l, _)) = fits(p, pairs.g, e, h) else { continue };
            for &q in self.by_concl.get(l) {
                if !pairs.offer(e, q, |s| p.hyps_subset(s, h)) {
                    return;
                }
            }
        }
    }

    fn trans(&self, pairs: &mut Pairs, h: Hyps, l: Tm, r: Tm) {
        let p = pairs.p;
        let below = |s| p.hyps_subset(s, h);
        let (from, to) = (self.by_left.get(l), self.by_right.get(r));
        // from the side with fewer equations
        if from.len() <= to.len() {
            for &a in from.iter().take(EFFORT) {
                let Some((_, m)) = fits(p, pairs.g, a, h) else { continue };
                for &b in self.by_sides.get((m, r)) {
                    if !pairs.offer(a, b, below) {
                        return;
                    }
                }
            }
        } else {
            for &b in to.iter().take(EFFORT) {
                let Some((m, _)) = fits(p, pairs.g, b, h) else { continue };
                for &a in self.by_sides.get((l, m)) {
                    if !pairs.offer_reverse(a, b, below) {
                        return;
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn comb(&self, p: &Proof, g: &Graph, node: Node, h: Hyps, l: Tm, r: Tm, out: &mut Steps) {
        let (Term::App { fun: f, arg: x }, Term::App { fun: k, arg: y }) = (p.term(l), p.term(r)) else { return };
        let nothing = |a: Tm, b: Tm| a != b && self.by_sides.get((a, b)).is_empty();
        if nothing(f, k) || nothing(x, y) {
            return;
        }
        let known = |t: Tm| self.refl.get(&t).copied();
        let same_fun = [known(f).unwrap_or(NEW)];
        let same_arg = [known(x).unwrap_or(NEW)];
        let funs = if f == k { &same_fun[..] } else { self.by_sides.get((f, k)) };
        let args = if x == y { &same_arg[..] } else { self.by_sides.get((x, y)) };
        out.refl = [(f == k && known(f).is_none()).then_some(f), (x == y && known(x).is_none()).then_some(x)];
        let mut pairs = self.pairs(p, g, node, Rule::Comb, out);
        for &a in funs.iter().take(EFFORT) {
            if a != NEW && fits(p, g, a, h).is_none() {
                continue;
            }
            for &b in args {
                if !pairs.offer(a, b, |s| p.hyps_subset(s, h)) {
                    return;
                }
            }
        }
    }

    fn deduct(&self, pairs: &mut Pairs, h: Hyps, l: Tm, r: Tm) {
        let p = pairs.p;
        let below = |s: Hyps, except: Tm| p.hyps(s).iter().all(|&t| t == except || p.hyps_contain(h, t));
        for &a in self.by_concl.get(l).iter().take(EFFORT) {
            if !below(pairs.g.nodes[a as usize].hyps, r) {
                continue;
            }
            for &b in self.by_concl.get(r) {
                if !pairs.offer(a, b, |s| below(s, l)) {
                    return;
                }
            }
        }
    }

    /// Returns the steps in the index.
    fn inst(&self, p: &Proof, g: &Graph, node: Node, c: Tm, found: &mut Vec<(Node, Vec<(Tm, Tm)>)>) -> usize {
        let mut looked = 0;
        self.general.search(p, c, self.each, &mut |n| {
            if n == node {
                return false;
            }
            // with types it would be two steps
            let instance = self.matcher.instance(p, g.nodes[n as usize].concl, c);
            if let Some(mut i) = instance.filter(|i| i.types.iter().all(|t| t.0 == t.1)) {
                looked += 1;
                if !g.has_step(node, Some(Rule::Inst), [n, NONE]) {
                    i.terms.retain(|x| x.0 != x.1);
                    found.push((n, i.terms));
                }
            }
            looked >= self.most
        })
    }

    /// The node `|- t = t`, new if necessary.
    fn refl(&mut self, p: &mut Proof, g: &mut Graph, t: Tm) -> Result<Node> {
        if let Some(&n) = self.refl.get(&t) {
            return Ok(n);
        }
        let named = p.named(t);
        let n = g.refl(p, named)?;
        self.refl.insert(t, n);
        Ok(n)
    }

    fn pairs<'a>(&self, p: &'a Proof, g: &'a Graph, node: Node, rule: Rule, out: &'a mut Steps) -> Pairs<'a> {
        Pairs { p, g, node, rule, most: self.most, effort: EFFORT, first: out.pairs.len(), found: &mut out.pairs }
    }
}

/// The sides of an equation with hypotheses among `h`.
fn fits(p: &Proof, g: &Graph, e: Node, h: Hyps) -> Option<(Tm, Tm)> {
    let s = &g.nodes[e as usize];
    p.hyps_subset(s.hyps, h).then(|| p.dest_eq(s.concl)).flatten()
}

/// Takes pairs of premises for a rule until there are enough.
struct Pairs<'a> {
    p: &'a Proof,
    g: &'a Graph,
    node: Node,
    rule: Rule,
    most: usize,
    effort: usize,
    /// the pairs, those for this rule from `first` on
    found: &'a mut Vec<(Rule, [Node; 2])>,
    first: usize,
}

impl Pairs<'_> {
    /// Adds a step whose premises have the right conclusions, if the
    /// hypotheses of `b` are `good`. False if it is time to stop.
    fn offer(&mut self, a: Node, b: Node, good: impl FnOnce(Hyps) -> bool) -> bool {
        self.offer_if(a, b, b, good)
    }
    /// The same for the hypotheses of `a`.
    fn offer_reverse(&mut self, a: Node, b: Node, good: impl FnOnce(Hyps) -> bool) -> bool {
        self.offer_if(a, b, a, good)
    }
    fn offer_if(&mut self, a: Node, b: Node, unknown: Node, good: impl FnOnce(Hyps) -> bool) -> bool {
        if self.most == 0 || self.effort == 0 {
            return false;
        }
        self.effort -= 1;
        let hyps = if unknown == NEW { NO_HYPS } else { self.g.nodes[unknown as usize].hyps };
        let new = |s: &Self| {
            let pair = [a, b];
            !pair.contains(&s.node) && !s.found[s.first..].iter().any(|x| x.1 == pair) && !s.g.has_step(s.node, Some(s.rule), pair)
        };
        if good(hyps) && new(self) {
            self.found.push((self.rule, [a, b]));
            self.most -= 1;
        }
        true
    }
}
