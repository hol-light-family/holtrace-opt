//! `relay`: an order of the lines that makes the numbers in them short. The
//! proof stays the same.
//!
//! - Axioms and definitions come first, with the proofs that they need.
//! - Types and terms that are mentioned very often are written as soon as
//!   the definitions allow it, the most expensive ones first, so that they
//!   get short numbers.
//! - After the last definition come all other types, and at their end the
//!   types that are mentioned most, once more. No type follows, so the last
//!   ten have a number of one character in the rest of the trace. Each
//!   application mentions its type.
//! - The other inferences follow in depth-first order, the premise with the
//!   larger proof first, so that both premises are close to their use.
//! - They come in blocks of some hundred. A block starts with its new terms,
//!   and then has the terms that its inferences mention most once more, which
//!   costs about 7 bytes each. As no term follows in the block, the last ten
//!   have a number of one character for all its inferences.
//!
//! A checker sees more terms, but not one inference more.
//!
//! Cost: goes through the trace about ten times to count bytes, for several
//! orders at the same time if there are threads.
//!
//! With claims, the terms that a claim needs follow each inference. They
//! would push the terms of a block away, and blocks and early terms make the
//! file larger. Only the types come early then.
//!
//! A trace can have several parts, in files of their own. Each part
//! continues the numbers of those before it. If other parts continue one,
//! its order also counts how often they mention its types and terms.

use super::claims::Claims;
use super::lines::Lines;
use super::pieces::Map;
use super::write::{Emitter, Numbers, RefCost, Size, Source, Whole};
use crate::outline::{definitions, needed, schedule_lines, Outline, Renamed};
use inspect::util::{in_batches, Bits, NONE};
use inspect::{Proof, Result, Rule, Thm, Tm, Ty};
use std::io::Write;

/// Bytes of a reference to a term near its use, which a hoisted term would
/// have cost anyway. Several values are tried.
const NEAR_COSTS: [(usize, f32); 3] = [(900, 3.7), (3000, 4.5), (900, 4.5)];
/// Inferences in a block; the first value is used until the terms are chosen.
const BLOCKS: [usize; 3] = [500, 250, 1000];
const MOST_TYPES: usize = 200;
const MOST_TERMS: usize = 30000;
/// In tenths of a byte: a term once more, and the blank that some numbers
/// need and those of one character never do.
const LINE: i64 = 70;
const BLANK: i64 = 5;
/// Terms to write again in a block, at most.
const REPEATED_TERMS: usize = 41;
/// Types to write again: 10 get one character, and 31 get two.
const REPEATED_TYPES: usize = 41;
const MIN_USES: u32 = 12;

/// Writes the trace in the better of the usual order and the order above.
pub fn write(p: &Proof, o: &Outline, claims: Option<&Claims>, threads: usize, out: &mut dyn Write) -> Result<Size> {
    let definitions = definitions(p);
    let lines = needed(p, o);
    let part = Part { p, o, lines: &lines, definitions, terms: vec![], before: None, renamed: None, claims, later: vec![], threads };
    part.write(None, out).map(|x| x.0)
}

/// The same without claims. Also returns what [`check`](super::pieces::check)
/// needs.
pub fn write_with_map(p: &Proof, o: &Outline, threads: usize, out: &mut dyn Write) -> Result<(Size, Map)> {
    let definitions = definitions(p);
    let lines = needed(p, o);
    let part = Part { p, o, lines: &lines, definitions, terms: vec![], before: None, renamed: None, claims: None, later: vec![], threads };
    let lines = part.schedule(o.order.as_deref().unwrap_or(&[]))?;
    let order = part.depth_first(&lines)?;
    let mut map = Map::default();
    let (size, _) = part.write_alone(&lines, &order, Some(&mut map), out)?;
    Ok((size, map))
}

/// Some lines of a proof, to be written as a trace or after other parts of
/// one.
pub struct Part<'a> {
    pub p: &'a Proof,
    /// the theorems to name
    pub o: &'a Outline,
    /// with what is written before, these contain all that they need
    pub lines: &'a Bits,
    /// the axioms and definitions among the lines, in the order wanted
    pub definitions: Vec<Thm>,
    /// terms to write in any case, after the lines
    pub terms: Vec<Tm>,
    /// the lines of the parts before this one
    pub before: Option<&'a Bits>,
    /// see [`Emitter::after`]
    pub renamed: Option<&'a Renamed>,
    /// if the trace states its theorems
    pub claims: Option<&'a Claims>,
    /// the parts that will continue this one, each on its own
    pub later: Vec<Part<'a>>,
    pub threads: usize,
}

impl<'a> Part<'a> {
    /// Writes the part in a good order, for the last one the best of several.
    /// `at` has the numbers of what is written before. Also returns those for
    /// the next parts.
    pub fn write(&self, at: Option<&Numbers>, out: &mut dyn Write) -> Result<(Size, Numbers)> {
        let lines = self.schedule(self.o.order.as_deref().unwrap_or(&[]))?;
        let order = self.depth_first(&lines)?;
        if at.is_none() && self.later.is_empty() && self.terms.is_empty() && self.claims.is_none() {
            return self.write_alone(&lines, &order, None, out);
        }
        self.write_part(at, &lines, &order, out)
    }

    /// [`write`](Self::write) for any part. `lines` is the usual order.
    fn write_part(&self, at: Option<&Numbers>, lines: &[Thm], order: &[Thm], out: &mut dyn Write) -> Result<(Size, Numbers)> {
        let (here, numbers) = self.costs(at, order, self.no_costs())?;
        let mut all = here.clone();
        for x in &self.later {
            all = x.all_costs(&numbers, all)?;
        }
        // only what this part has can come early in it
        let own = |all: &[u32], old: Option<&Vec<u32>>, k: usize| all[k] != NONE && old.is_none_or(|n| n[k] == NONE);
        let own_terms: Vec<bool> = (0..numbers.terms.len()).map(|t| own(&numbers.terms, at.map(|n| &n.terms), t)).collect();
        let only_own = |mut terms: Vec<RefCost>| {
            terms.iter_mut().zip(&own_terms).filter(|x| !x.1).for_each(|x| *x.0 = RefCost::default());
            terms
        };
        let (mut types, terms) = (all.0, only_own(all.1));
        (0..types.len()).filter(|&y| !own(&numbers.types, at.map(|n| &n.types), y)).for_each(|y| types[y] = RefCost::default());
        drop(numbers);

        let near = near_plans(&types, &here.0, &terms, |t| t);
        let write = |plan: &Plan, order: &[Thm], e| plan.write(self, order, e);
        let count = || self.emitter(at, None);
        if !self.later.is_empty() {
            let [plan, ..] = near;
            let plan = if self.claims.is_some() { Plan { terms: vec![], block: 0, ..plan } } else { plan };
            return write(&plan, order, self.emitter(at, Some(out))).finish_part();
        }
        let bytes = |plans: &[(Plan, &[Thm])]| -> Result<Vec<u64>> {
            let mut bytes = vec![];
            let look = |_: &(), _: &mut (), (plan, order): &(Plan, &[Thm])| Ok(write(plan, order, count()).finish()?.bytes);
            let next = |_: &mut (), _: &[_], found: Vec<Result<u64>>, _: &[_]| bytes.extend(found);
            in_batches(self.threads.min(plans.len()), plans.len(), plans, (), || (), look, next);
            bytes.into_iter().collect()
        };
        let best = |plans: Vec<Plan>| -> Result<(u64, Plan)> {
            let mut plans: Vec<(Plan, &[Thm])> = plans.into_iter().map(|p| (p, order)).collect();
            let (k, bytes) = bytes(&plans)?.into_iter().enumerate().min_by_key(|x| x.1).ok_or("no plan")?;
            Ok((bytes, plans.swap_remove(k).0))
        };
        let nothing = Plan::default();
        if self.claims.is_some() {
            let plan = Plan { terms: vec![], block: 0, ..near[0].clone() };
            return match write(&plan, order, count()).finish()?.bytes < write(&nothing, lines, count()).finish()?.bytes {
                true => write(&plan, order, self.emitter(at, Some(out))).finish_part(),
                false => write(&nothing, lines, self.emitter(at, Some(out))).finish_part(),
            };
        }
        let (_, plan) = best(near.into())?;
        // which terms still have long numbers with this plan?
        let mut e = count();
        e.costs = Some(self.no_costs());
        let far = only_own(write(&plan, order, e).costs.unwrap_or_default().1);
        let mut plans = vec![plan];
        plans.extend(far_plans(&types, &here.0, &far, |t| t));
        let (_, plan) = best(plans)?;
        let (bytes, plan) = best(BLOCKS.map(|block| Plan { block, ..plan.clone() }).into())?;
        match bytes < write(&nothing, lines, count()).finish()?.bytes {
            true => write(&plan, order, self.emitter(at, Some(out))).finish_part(),
            false => write(&nothing, lines, self.emitter(at, Some(out))).finish_part(),
        }
    }

    /// The same as [`write_part`](Self::write_part) for a trace with one part and
    /// without claims, but faster: see [`Lines`]. If a map is wanted, it leaves
    /// out the numbers.
    fn write_alone(&self, lines: &[Thm], order: &[Thm], map: Option<&mut Map>, out: &mut dyn Write) -> Result<(Size, Numbers)> {
        let source = &Lines::new(self.p, self.o, order);
        let all: Vec<Thm> = (0..order.len() as Thm).collect();
        let emitter = |out| Emitter::start(source, self.renamed, None, out);
        let no_costs = || (vec![RefCost::default(); self.p.type_count()], vec![RefCost::default(); source.term_count()]);
        let old = |t: Tm| source.original_term(t);
        let mut e = emitter(None);
        e.costs = Some(no_costs());
        all.iter().for_each(|&i| e.thm(i));
        let (types, terms) = e.costs.take().unwrap_or_default();
        e.finish()?;

        // The size with each of these plans, or with none in the usual order. For
        // some it also tells which terms still have long numbers.
        let measure = |jobs: &[(Option<Plan>, bool)]| -> Result<Vec<(u64, Vec<RefCost>)>> {
            let mut found = vec![];
            let look = |_: &(), _: &mut (), (plan, far): &(Option<Plan>, bool)| {
                let Some(plan) = plan else {
                    let e = Plan::default().write(self, lines, self.emitter(None, None));
                    return Ok((e.finish()?.bytes, vec![]));
                };
                let mut e = emitter(None);
                e.costs = far.then(no_costs);
                let mut e = plan.write(self, &all, e);
                let costs = e.costs.take().unwrap_or_default().1;
                Ok((e.finish()?.bytes, costs))
            };
            let next = |_: &mut (), _: &[_], more: Vec<Result<_>>, _: &[_]| found.extend(more);
            in_batches(self.threads.min(jobs.len()), jobs.len(), jobs, (), || (), look, next);
            found.into_iter().collect()
        };
        let first_best = |sizes: &[u64]| (0..sizes.len()).min_by_key(|&k| sizes[k]).ok_or("no plan");

        let mut jobs: Vec<_> = near_plans(&types, &types, &terms, old).map(|plan| (Some(plan), true)).into();
        drop(terms);
        jobs.push((None, false));
        let mut found = measure(&jobs)?;
        let (usual, _) = found.pop().ok_or("no plan")?;
        let k = first_best(&found.iter().map(|x| x.0).collect::<Vec<_>>())?;
        let (mut bytes, far) = found.swap_remove(k);
        let mut plan = jobs.swap_remove(k).0.unwrap_or_default();
        drop(found);

        // the first of these with the best size, where the plan so far is the
        // first one
        let mut improve = |plan: &mut Plan, plans: Vec<Plan>| -> Result<()> {
            let mut jobs: Vec<_> = plans.into_iter().map(|p| (Some(p), false)).collect();
            let sizes: Vec<u64> = measure(&jobs)?.into_iter().map(|x| x.0).collect();
            let k = first_best(&sizes)?;
            if sizes[k] < bytes {
                bytes = sizes[k];
                *plan = jobs.swap_remove(k).0.unwrap_or_default();
            }
            Ok(())
        };
        improve(&mut plan, far_plans(&types, &types, &far, old).into())?;
        drop(far);
        let blocks = BLOCKS[1..].iter().map(|&block| Plan { block, ..plan.clone() }).collect();
        improve(&mut plan, blocks)?;
        fn last<S: Source>(
            mut e: Emitter<S>,
            map: Option<&mut Map>,
            write: impl FnOnce(Emitter<S>) -> Emitter<S>,
        ) -> Result<(Size, Numbers)> {
            e.map = map.is_some().then(Map::default);
            let mut e = write(e);
            if let (Some(to), Some(map)) = (map, e.map.take()) {
                *to = map;
            }
            e.finish_part()
        }
        if bytes >= usual {
            return last(self.emitter(None, Some(out)), map, |e| Plan::default().write(self, lines, e));
        }
        let no_numbers = map.is_some();
        let (mut size, numbers) = last(emitter(Some(out)), map, |e| plan.write(self, &all, e))?;
        size.walk = source.total_walk();
        Ok((size, if no_numbers { Numbers::default() } else { source.numbers(numbers) }))
    }

    fn no_costs(&self) -> Costs {
        (vec![RefCost::default(); self.p.type_count()], vec![RefCost::default(); self.p.term_count()])
    }

    /// Adds what references cost if this part is written in this order.
    /// Also returns the numbers of this part.
    fn costs(&self, at: Option<&Numbers>, order: &[Thm], costs: Costs) -> Result<(Costs, Numbers)> {
        let mut e = self.emitter(at, None);
        e.costs = Some(costs);
        order.iter().for_each(|&i| e.thm(i));
        e.ready_terms(&self.terms);
        let costs = e.costs.take().unwrap_or_default();
        Ok((costs, e.finish_part()?.1))
    }

    /// The same for this part and all later ones.
    fn all_costs(&self, at: &Numbers, costs: Costs) -> Result<Costs> {
        let (mut costs, numbers) = self.costs(Some(at), &self.depth_first(&self.schedule(&[])?)?, costs)?;
        for x in &self.later {
            costs = x.all_costs(&numbers, costs)?;
        }
        Ok(costs)
    }

    /// The lines in an order in which they can be written.
    fn schedule(&self, order: &[Thm]) -> Result<Vec<Thm>> {
        schedule_lines(self.p, self.o, self.lines, self.before, self.definitions.clone(), order)
    }

    fn emitter<'b>(&'b self, at: Option<&Numbers>, out: Option<&'b mut dyn Write>) -> Emitter<'b, Whole<'b>> {
        match at {
            None => Emitter::new(self.p, self.o, self.renamed, self.claims, out),
            Some(numbers) => Emitter::after(self.p, self.o, numbers.clone(), self.renamed, self.claims, out),
        }
    }

    /// Proofs one after another, first those of the definitions.
    fn depth_first(&self, lines: &[Thm]) -> Result<Vec<Thm>> {
        let (p, o) = (self.p, self.o);
        let mut uses = vec![0u32; p.len() as usize];
        for &i in lines {
            o.premises(p, i).iter().for_each(|&j| uses[j as usize] += 1);
        }
        // estimated lines of a proof, shared parts divided among their users
        let mut weight = vec![0f32; p.len() as usize];
        for &i in lines {
            let premises: f32 = o.premises(p, i).iter().map(|&j| weight[j as usize] / uses[j as usize] as f32).sum();
            weight[i as usize] = 1.0 + 0.5 * p.args(i).len() as f32 + premises;
        }
        let mut order = Vec::with_capacity(lines.len());
        let mut done = self.before.map_or_else(|| Bits::new(p.len() as usize), Bits::clone);
        let roots = lines.iter().copied().filter(|&i| p.rule(i).is_fixed());
        for i in roots.chain(o.named.iter().map(|x| x.0)) {
            visit(p, o, &weight, &mut done, i, &mut order);
        }
        // what only other parts use
        for &i in lines.iter().rev().filter(|&&i| uses[i as usize] == 0) {
            visit(p, o, &weight, &mut done, i, &mut order);
        }
        // a definition may be needed for the justification of an earlier one
        self.schedule(&order)
    }
}

fn visit(p: &Proof, o: &Outline, weight: &[f32], done: &mut Bits, i: Thm, order: &mut Vec<Thm>) {
    if !done.add(i) {
        return;
    }
    match o.premises(p, i) {
        &[a, b] if weight[a as usize] < weight[b as usize] => {
            visit(p, o, weight, done, b, order);
            visit(p, o, weight, done, a, order);
        }
        premises => premises.iter().for_each(|&j| visit(p, o, weight, done, j, order)),
    }
    order.push(i);
}

/// Plans by what early terms save, for several costs of a term that is near.
fn near_plans(types: &[RefCost], here: &[RefCost], terms: &[RefCost], old: impl Fn(Tm) -> Tm) -> [Plan; 3] {
    NEAR_COSTS.map(|(first, near)| Plan::new(types, here, terms, first, |c| c.bytes as f32 - near * c.count as f32, &old))
}

/// Plans for terms that have long numbers with another plan.
fn far_plans(types: &[RefCost], here: &[RefCost], far: &[RefCost], old: impl Fn(Tm) -> Tm) -> [Plan; 3] {
    NEAR_COSTS.map(|(first, _)| Plan::new(types, here, far, first, |c| c.far as f32, &old))
}

/// What references to each type and term cost.
type Costs = (Vec<RefCost>, Vec<RefCost>);

/// Types and terms to write early, best first.
#[derive(Clone, Default)]
struct Plan {
    types: Vec<Ty>,
    /// all types that are mentioned, with the most frequent ones last
    all_types: Vec<Ty>,
    terms: Vec<Tm>,
    /// this many terms may come between the definitions, the rest after them
    first: usize,
    /// inferences in a block, or 0 for no blocks
    block: usize,
}

impl Plan {
    /// From the costs of all references to the types and terms of a part.
    /// `here` has only those in this part, also to what comes before it. `old`
    /// gives the number of a term in the proof, which decides between equals.
    fn new(
        type_costs: &[RefCost],
        here: &[RefCost],
        term_costs: &[RefCost],
        first: usize,
        gain: impl Fn(&RefCost) -> f32,
        old: impl Fn(Tm) -> Tm,
    ) -> Plan {
        let mut types: Vec<Ty> = (0..type_costs.len() as u32).filter(|&y| type_costs[y as usize].bytes > 60).collect();
        types.sort_by_key(|&y| (std::cmp::Reverse(type_costs[y as usize].bytes), y));
        types.truncate(MOST_TYPES);
        let mut all_types: Vec<Ty> = (0..here.len() as u32).filter(|&y| here[y as usize].count > 0).collect();
        all_types.sort_by_key(|&y| (here[y as usize].count, y));
        let mut gains: Vec<(f32, Tm)> = vec![];
        for (t, c) in term_costs.iter().enumerate() {
            let gain = gain(c);
            if c.count >= MIN_USES && gain > 6.0 {
                gains.push((gain, t as Tm));
            }
        }
        gains.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| old(a.1).cmp(&old(b.1))));
        gains.truncate(MOST_TERMS);
        let mut terms: Vec<Tm> = gains.into_iter().map(|g| g.1).collect();
        // among the first ones, the most frequent get the shortest numbers
        let n = first.min(terms.len());
        terms[..n].sort_by_key(|&t| (std::cmp::Reverse(term_costs[t as usize].count), old(t)));
        Plan { types, all_types, terms, first, block: BLOCKS[0] }
    }

    fn write<'a, S: Source>(&self, part: &Part, order: &[Thm], mut e: Emitter<'a, S>) -> Emitter<'a, S> {
        let s = e.source();
        let introduces = |i: Thm| matches!(s.rule(i), Rule::Define | Rule::TypeDef);
        let definitions = order.iter().filter(|&&i| introduces(i)).count();
        let (mut types, mut terms) = (self.types.clone(), self.terms.clone());
        let n = self.first.min(terms.len());
        let mut left = definitions;
        let mut hoist = |e: &mut Emitter<'a, S>, all: bool| {
            if all {
                self.all_types.iter().for_each(|&y| e.ty(y));
                let repeated = self.all_types.len().saturating_sub(REPEATED_TYPES);
                self.all_types[repeated..].iter().for_each(|&y| e.ty_again(y));
            }
            for y in types.iter_mut().filter(|y| **y != NONE) {
                if e.ty_ready(*y) {
                    e.ty(*y);
                    *y = NONE;
                }
            }
            let end = if all { terms.len() } else { n };
            for t in terms[..end].iter_mut().filter(|t| **t != NONE) {
                if e.term_ready(*t) {
                    e.term(*t);
                    *t = NONE;
                }
            }
        };
        hoist(&mut e, left == 0);
        let end = order.iter().rposition(|&i| introduces(i)).map_or(0, |k| k + 1);
        for &i in &order[..end] {
            e.thm(i);
            if introduces(i) {
                left -= 1;
                hoist(&mut e, left == 0);
            }
        }
        match self.block {
            0 => order[end..].iter().for_each(|&i| e.thm(i)),
            n => {
                let mut count = (vec![0; s.term_count()], vec![]);
                order[end..].chunks(n).for_each(|block| write_block(s, &mut e, &mut count, block))
            }
        }
        e.ready_terms(&part.terms);
        e
    }
}

/// Writes the terms of these inferences, then those of them once more that
/// the inferences mention most, then the inferences.
/// `count` has 0 for each term, and an empty list.
fn write_block<S: Source>(s: S, e: &mut Emitter<S>, (count, terms): &mut (Vec<u32>, Vec<Tm>), block: &[Thm]) {
    for &i in block {
        let (rule, args) = (s.rule(i), s.args(i));
        for &t in rule.terms(args) {
            e.term(t);
            // the variable of ABS counts twice
            let n = &mut count[t as usize];
            if *n == 0 {
                terms.push(t);
            }
            *n += if rule == Rule::Abs { 2 } else { 1 };
        }
    }
    let gain = |t: Tm| count[t as usize] as i64 * (10 * e.term_cost(t) as i64 - 10 + BLANK) - LINE;
    let mut gains: Vec<(i64, Tm)> = terms.iter().map(|&t| (gain(t), t)).filter(|x| x.0 > 0).collect();
    gains.sort_unstable_by_key(|x| (std::cmp::Reverse(x.0), s.original_term(x.1)));
    gains.truncate(REPEATED_TERMS);
    // from the eleventh on, a number takes two characters
    let near = gains.len().min(10);
    let mut again: Vec<Tm> = gains[near..].iter().filter(|x| x.0 > 10 * count[x.1 as usize] as i64).map(|x| x.1).collect();
    again.reverse();
    again.extend(gains[..near].iter().rev().map(|x| x.1));
    again.iter().for_each(|&t| e.term_again(t));
    block.iter().for_each(|&i| e.thm(i));
    terms.drain(..).for_each(|t| count[t as usize] = 0);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::random_proof;

    /// Both ways to write a whole proof give the same bytes and numbers.
    #[test]
    fn a_trace_with_one_part_is_as_any_other() {
        // a recorded proof, for which a plan is better than the usual order
        let laws = || crate::trace::read::read(include_bytes!("../passes/reprove/laws.50")).unwrap();
        for seed in 0..50 {
            let (p, o) = if seed == 0 { laws() } else { random_proof(seed, 40 * seed as usize) };
            let lines = needed(&p, &o);
            let (definitions, threads) = (definitions(&p), 1 + seed as usize % 4);
            let part = Part {
                p: &p,
                o: &o,
                lines: &lines,
                definitions,
                terms: vec![],
                before: None,
                renamed: None,
                claims: None,
                later: vec![],
                threads,
            };
            let lines = part.schedule(&[]).unwrap();
            let order = part.depth_first(&lines).unwrap();
            let (mut a, mut b, mut usual) = (vec![], vec![], vec![]);
            let (size, x) = part.write_part(None, &lines, &order, &mut a).unwrap();
            let (other, y) = part.write_alone(&lines, &order, None, &mut b).unwrap();
            assert_eq!(size, other);
            assert!(a == b, "seed {seed}");
            assert_eq!((x.types, x.terms, x.thms, x.typedefs), (y.types, y.terms, y.thms, y.typedefs));
            assert_eq!((x.first, x.type_count, x.term_count, x.thm_count), (y.first, y.type_count, y.term_count, y.thm_count));
            crate::trace::write::write(&p, &o, None, &mut usual).unwrap();
            assert!(seed != 0 || a != usual);
        }
    }
}
