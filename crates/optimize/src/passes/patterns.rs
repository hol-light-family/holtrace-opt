//! Instantiates the common structure of values only once.
//!
//! Many INST of one theorem give a variable terms of the same form:
//!
//! ```text
//!   INST [x := word_join (f a1) b1] th
//!   INST [x := word_join (f a2) b2] th
//! ```
//!
//! If nobody else needs these terms, the file has all their parts, for each
//! INST again. With `th' = INST [x := word_join (f y) z] th`, the INST name
//! only what differs, `y := a1, z := b1`. The result is the same theorem.
//! Two variables that get equal values in all INST become one variable.
//!
//! `lemmas` makes a theorem as general as its proof allows, which is best for
//! the number of inferences. This pass finds how special it should be for the
//! size of the file. Each theorem with several INST becomes the root of a
//! tree. A node stands for some of the INST and has the pattern that their
//! values have in common. The children split the INST by the form of the value
//! that saves most. `group` does the same for equal values only.
//!
//! A pattern makes the statement larger, and a checker may walk it as a tree
//! for each INST. So each node that is walked has a price, as in `lemmas`. A
//! part that all values share, but that costs more than a pair in each INST,
//! stays in the pairs. A theorem that would use too much of what the limit
//! for all walks leaves keeps its INST as they are.
//!
//! Sound because each instance is made by INST and compared with the old
//! statement. Cost: for each level of a tree near linear in its pairs.

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::passes::common::{self, Instances, Plan, Way};
use crate::passes::lemmas::cost::{Weights, INST, PAIR, TERM};
use crate::passes::lemmas::tree::Pool;
use crate::trace::write::{statement_size, walk};
use inspect::util::{FastMap, FastSet, NONE};
use inspect::{Proof, Result, Term, Thm, Tm};
use std::collections::BTreeMap;

/// What a pattern must save on top of its INST. The savings are estimates,
/// and without this margin the pass adds a percent of inferences for almost
/// no bytes.
const MARGIN: f64 = 3.2;
/// The part of the term nodes left until the limit that one theorem may add
/// to the INST walks. The rest is for the theorems after it.
const WALK_SHARE: f64 = 0.1;

pub struct Patterns;

impl Pass for Patterns {
    fn name(&self) -> &'static str {
        "patterns"
    }
    fn about(&self) -> &'static str {
        "instantiates the common structure of the values of several INST only once; more inferences and fewer bytes; use it near the end"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let plan = Planner {
            uses: term_uses(p),
            line: INST + MARGIN + cx.inference_weight,
            tree: Weights::default().tree,
            walk_left: cx.walk_limit as f64 - (0..p.len()).map(|i| walk(p, i)).sum::<u64>() as f64,
            walked: 0.0,
            pool: Pool::default(),
        };
        common::run(p, o, cx, plan)
    }
}

/// How often each variable occurs in these terms as trees.
fn occurrences(p: &Proof, terms: impl IntoIterator<Item = Tm>) -> FastMap<Tm, f64> {
    let mut found = FastMap::default();
    // parts have smaller numbers, so a term comes after all that contain it
    let mut todo: BTreeMap<Tm, f64> = BTreeMap::new();
    let mut add = |todo: &mut BTreeMap<Tm, f64>, t, n| {
        if p.is_var(t) {
            *found.entry(t).or_default() += n;
        } else if p.has_vars(t) {
            *todo.entry(t).or_default() += n;
        }
    };
    terms.into_iter().for_each(|t| add(&mut todo, t, 1.0));
    while let Some((t, n)) = todo.pop_last() {
        match p.term(t) {
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                add(&mut todo, a, n);
                add(&mut todo, b, n);
            }
            Term::Lam { body, .. } => add(&mut todo, body, n),
            _ => {}
        }
    }
    found
}

/// How often the lines of the file refer to each term.
fn term_uses(p: &Proof) -> Vec<u32> {
    let mut uses = vec![0u32; p.term_count()];
    let mut todo = vec![];
    for i in 0..p.len() {
        for &t in p.term_args(i) {
            uses[t as usize] += 1;
            if uses[t as usize] == 1 {
                todo.push(t);
            }
        }
        while let Some(t) = todo.pop() {
            let (a, b) = match p.term(t) {
                Term::App { fun, arg } => (fun, arg),
                Term::Abs { var, body, .. } => (var, body),
                _ => continue,
            };
            for c in [a, b] {
                uses[c as usize] += 1;
                if uses[c as usize] == 1 {
                    todo.push(c);
                }
            }
        }
    }
    uses
}

struct Planner {
    uses: Vec<u32>,
    /// price of a pattern without its pairs
    line: f64,
    /// price of a term node that INST walks
    tree: f64,
    /// term nodes that INST may walk in addition, see `Context::walk_limit`
    walk_left: f64,
    /// term nodes that all INST of the present plan walk
    walked: f64,
    pool: Pool,
}

/// A variable of a node with its value in each INST of the node.
struct Column {
    var: Tm,
    /// how often it occurs in the statement of the node, read as a tree
    times: f64,
    values: Vec<Tm>,
}

/// The form of a value that a pattern can fix.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Form {
    head: Tm,
    args: u32,
}

fn form(p: &Proof, mut t: Tm) -> Form {
    let mut args = 0;
    while let Term::App { fun, .. } = p.term(t) {
        t = fun;
        args += 1;
    }
    Form { head: t, args }
}

fn arguments(p: &Proof, mut t: Tm, n: u32) -> Vec<Tm> {
    let mut v = Vec::with_capacity(n as usize);
    for _ in 0..n {
        let Term::App { fun, arg } = p.term(t) else { unreachable!("it has n arguments") };
        v.push(arg);
        t = fun;
    }
    v.reverse();
    v
}

impl Plan for Planner {
    const COUNT: &'static str = "patterns";

    fn plan(&mut self, p: &mut Proof, th: Thm, users: &[Thm]) -> Option<Instances> {
        let mut vars: Vec<Tm> = users.iter().flat_map(|&i| p.pairs(i)).map(|q| q.0).collect();
        vars.sort_unstable();
        vars.dedup();
        let statement = p.hyps(p.hyps_id(th)).iter().copied().chain([p.concl(th)]);
        let times = occurrences(p, statement);
        let column = |&var| Column { var, times: times.get(&var).copied().unwrap_or(0.0), values: vec![var; users.len()] };
        let mut columns: Vec<Column> = vars.iter().map(column).collect();
        for (k, &i) in users.iter().enumerate() {
            for (v, x) in p.pairs(i) {
                columns[vars.binary_search(&v).expect("it is in the list")].values[k] = x;
            }
        }
        let mut used = FastSet::default();
        // bound variables, too: a value with the name of one would make INST
        // give the abstraction another name
        let mut mentioned = vec![];
        for &x in p.hyps(p.hyps_id(th)).iter().chain([&p.concl(th)]) {
            p.mentioned_vars(x, &mut mentioned);
        }
        used.extend(mentioned);
        used.extend(vars);
        let mut f = Instances { common: vec![Way { from: 0, pairs: vec![] }], users: vec![] };
        let size = statement_size(p, th) as f64;
        self.walked = 0.0;
        self.split(p, &mut f, (0, size), columns, users.to_vec(), &used);
        let more = self.walked - size * users.len() as f64;
        if f.common.len() == 1 || more > WALK_SHARE * self.walk_left {
            return None;
        }
        self.walk_left -= more;
        Some(f)
    }
}

impl Planner {
    /// Makes children of node `n`, whose statement has `size` tree nodes, as
    /// long as that saves bytes, and then the remaining INST from `n` itself.
    fn split(
        &mut self,
        p: &mut Proof,
        f: &mut Instances,
        (n, size): (usize, f64),
        mut columns: Vec<Column>,
        mut users: Vec<Thm>,
        used: &FastSet<Tm>,
    ) {
        while users.len() > 1 {
            let Some(groups) = self.best_split(p, size, &columns) else { break };
            let mut gone = vec![false; users.len()];
            for g in groups {
                g.iter().for_each(|&k| gone[k as usize] = true);
                let part = |c: &Column| Column { values: g.iter().map(|&k| c.values[k as usize]).collect(), ..*c };
                let mut sub: Vec<Column> = columns.iter().map(part).collect();
                let mut used = used.clone();
                let (pairs, more) = self.refine(p, &mut sub, &mut used);
                f.common.push(Way { from: n, pairs });
                self.walked += size;
                let child = (f.common.len() - 1, size + more);
                self.split(p, f, child, sub, g.iter().map(|&k| users[k as usize]).collect(), &used);
            }
            let mut k = 0;
            users.retain(|_| {
                k += 1;
                !gone[k - 1]
            });
            for c in &mut columns {
                let mut k = 0;
                c.values.retain(|_| {
                    k += 1;
                    !gone[k - 1]
                });
            }
        }
        self.walked += size * users.len() as f64;
        for (k, &i) in users.iter().enumerate() {
            let pairs = columns.iter().filter(|c| c.values[k] != c.var).map(|c| (c.var, c.values[k])).collect();
            f.users.push((i, Way { from: n, pairs }));
        }
    }

    /// Bytes that the applications in the spine of `t` cost for one user.
    fn spine(&self, p: &Proof, mut t: Tm) -> f64 {
        let mut s = 0.0;
        while let Term::App { fun, .. } = p.term(t) {
            // a part that others need stays, and so do its parts
            if self.uses.get(t as usize).is_some_and(|&u| u > 1) {
                break;
            }
            s += TERM;
            t = fun;
        }
        s
    }

    /// The price of the walks through a part of a pattern in one INST. The
    /// statement has this part `times` times in place of a variable.
    fn walks(&self, p: &Proof, times: f64, part: Tm) -> f64 {
        self.tree * times * (p.tree_size(part) as f64 - 1.0)
    }

    /// What it saves to give the variable the form that all these values
    /// have, and to repeat only the arguments that differ, or that all share
    /// but that are too large to walk. The variable occurs `times` times.
    fn gain(&self, p: &Proof, var: Tm, times: f64, values: &[Tm]) -> f64 {
        let first = values[0];
        let n = values.len() as f64;
        if values.iter().all(|&v| v == first) {
            return if first == var { 0.0 } else { (PAIR - self.walks(p, times, first)) * n };
        }
        let f = form(p, first);
        if f.args == 0 {
            return 0.0;
        }
        let args = arguments(p, first, f.args);
        let mut same = vec![true; args.len()];
        let mut saved = 0.0;
        for &v in values {
            if form(p, v) != f {
                return 0.0;
            }
            let mut t = v;
            for k in (0..args.len()).rev() {
                let Term::App { fun, arg } = p.term(t) else { unreachable!("it has this form") };
                same[k] &= arg == args[k];
                t = fun;
            }
            saved += self.spine(p, v);
        }
        let parts = args.iter().zip(same).map(|(&t, same)| if same { PAIR.min(self.walks(p, times, t)) } else { PAIR });
        let count = f64::from(f.args);
        // the form has a node for each application and one for each argument
        let each = PAIR - parts.sum::<f64>() - self.tree * times * 2.0 * count;
        saved + each * n - count * TERM
    }

    /// The groups of INST that become children, chosen by the column where
    /// that saves most. The statement has `size` tree nodes.
    fn best_split(&self, p: &Proof, size: f64, columns: &[Column]) -> Option<Vec<Vec<u32>>> {
        // without pairs, all INST are the same, and there is nothing to choose
        let n = columns.first()?.values.len();
        let mut best = (0.0, vec![]);
        let mut consider = |by: &dyn Fn(usize) -> (Tm, u32)| {
            let mut groups: FastMap<(Tm, u32), Vec<u32>> = FastMap::default();
            for k in 0..n {
                groups.entry(by(k)).or_default().push(k as u32);
            }
            let mut groups: Vec<Vec<u32>> = groups.into_values().filter(|g| g.len() > 1).collect();
            groups.sort_unstable();
            let mut total = 0.0;
            groups.retain(|g| {
                let mut part = vec![];
                // one more INST
                let mut s = -self.line - self.tree * size;
                for c in columns {
                    part.clear();
                    part.extend(g.iter().map(|&k| c.values[k as usize]));
                    s += self.gain(p, c.var, c.times, &part).max(0.0);
                }
                if s > 0.0 {
                    total += s;
                }
                s > 0.0
            });
            if total > best.0 {
                best = (total, groups);
            }
        };
        for c in columns {
            consider(&|k| (c.values[k], NONE));
            consider(&|k| {
                let f = form(p, c.values[k]);
                (f.head, f.args)
            });
        }
        (best.0 > 0.0).then_some(best.1)
    }

    /// Gives the variables the structure that all values have. Returns the
    /// pairs that make the new node from its parent, and the number of tree
    /// nodes that they add to the statement.
    fn refine(&mut self, p: &mut Proof, columns: &mut Vec<Column>, used: &mut FastSet<Tm>) -> (Vec<(Tm, Tm)>, f64) {
        // What the pattern fixes occurs in the first row. Its variables are
        // there to stay, so no variable of the node may have their name.
        let mut fixed = vec![];
        columns.iter().filter(|c| c.values[0] != c.var).for_each(|c| p.mentioned_vars(c.values[0], &mut fixed));
        let fixed: FastSet<Tm> = fixed.into_iter().collect();
        used.extend(&fixed);
        let mut pairs: Vec<(Tm, Tm)> = vec![];
        let mut result = vec![];
        let mut more = 0.0;
        for c in std::mem::take(columns) {
            let var = Some(c.var).filter(|v| !fixed.contains(v));
            let t = self.pattern(p, var, c.times, &c.values, used, &mut result);
            more += c.times * (p.tree_size(t) as f64 - 1.0);
            pairs.push((c.var, t));
        }
        // equal columns become one
        let mut first: FastMap<Vec<Tm>, usize> = FastMap::default();
        let mut merged: Vec<(Tm, Tm)> = vec![];
        for c in result {
            if let Some(&k) = first.get(&c.values) {
                merged.push((c.var, columns[k].var));
                columns[k].times += c.times;
            } else {
                first.insert(c.values.clone(), columns.len());
                columns.push(c);
            }
        }
        if !merged.is_empty() {
            pairs.iter_mut().for_each(|q| q.1 = p.subst(&merged, q.1));
        }
        pairs.retain(|q| q.0 != q.1);
        (pairs, more)
    }

    /// The pattern for one variable, which occurs `times` times; the
    /// variables of the pattern go to `leaves`.
    fn pattern(
        &mut self,
        p: &mut Proof,
        var: Option<Tm>,
        times: f64,
        values: &[Tm],
        used: &mut FastSet<Tm>,
        leaves: &mut Vec<Column>,
    ) -> Tm {
        let first = values[0];
        let equal = values.iter().all(|&v| v == first);
        if equal && self.walks(p, times, first) < PAIR {
            return first;
        }
        if equal || self.gain(p, NONE, times, values) <= 0.0 {
            let ty = p.type_of(first);
            let var = var.unwrap_or_else(|| self.pool.unused(p, ty, used));
            leaves.push(Column { var, times, values: values.to_vec() });
            return var;
        }
        let f = form(p, first);
        let rows: Vec<Vec<Tm>> = values.iter().map(|&v| arguments(p, v, f.args)).collect();
        let mut t = f.head;
        for k in 0..f.args as usize {
            let part: Vec<Tm> = rows.iter().map(|r| r[k]).collect();
            let x = self.pattern(p, None, times, &part, used, leaves);
            t = p.app(t, x);
        }
        t
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::State;
    use crate::testing::{assert_same_theorems, random_proof};
    use inspect::{Rule, Ty};

    #[test]
    fn random_proofs_keep_their_theorems() {
        for seed in 0..1000 {
            let (p, o) = random_proof(seed, 200);
            let mut before = State::new(&p, &o).unwrap();
            let mut cx = Context::new(&Patterns);
            cx.inference_weight = 0.0;
            let after = before.apply(&Patterns, &mut cx).unwrap();
            assert_same_theorems(&before, &after);
        }
    }

    /// Two INST without pairs, which HOL Light can record.
    #[test]
    fn instances_without_pairs() {
        let text = "HOLTrace 1 noclaims\nb0bool\nb2 0 0 fun\nb2 0 1 fun\nd0 p\nd0 q\nU0\nS0\nS0\nZ1 2\n/3 A\n";
        let (p, o) = crate::trace::read::read(text.as_bytes()).unwrap();
        let mut before = State::new(&p, &o).unwrap();
        let after = before.apply(&Patterns, &mut Context::new(&Patterns)).unwrap();
        assert_same_theorems(&before, &after);
    }

    fn var(p: &mut Proof, name: &str, ty: Ty) -> Tm {
        let name = p.name(name);
        p.var(name, ty)
    }

    /// Runs the pass on `INST [x := value k] (REFL x)` for twenty k.
    fn run(value: impl Fn(&mut Proof, usize) -> Tm) -> (State, State, Context) {
        let mut p = Proof::new();
        let bool_ty = p.bool_ty;
        let x = var(&mut p, "x", bool_ty);
        let th = p.refl(x).unwrap();
        let mut named = vec![];
        for k in 0..20 {
            let v = value(&mut p, k);
            named.push((p.inst(th, &[(x, v)]).unwrap(), format!("thm{k}")));
        }
        let o = Outline { named, ..Outline::default() };
        let mut before = State::new(&p, &o).unwrap();
        let mut cx = Context::new(&Patterns);
        let after = before.apply(&Patterns, &mut cx).unwrap();
        assert_same_theorems(&before, &after);
        assert_eq!(cx.counts.0.get(crate::rebuild::REFUSED), None);
        (before, after, cx)
    }

    fn values(p: &Proof) -> Vec<String> {
        let inst = (0..p.len()).filter(|&i| p.rule(i) == Rule::Inst);
        inst.flat_map(|i| p.pairs(i)).map(|q| p.show(q.1, 100)).collect()
    }

    /// `((a = b) = (c = v_k)) = d`: only v_k stays in the INST.
    #[test]
    fn a_common_structure_is_written_once() {
        let (_, after, cx) = run(|p, k| {
            let b = p.bool_ty;
            let [a, c, d] = ["a", "c", "d"].map(|n| var(p, n, b));
            let v = var(p, &format!("v{k}"), b);
            let (l, r) = (p.eq(a, c), p.eq(c, v));
            let t = p.eq(l, r);
            p.eq(t, d)
        });
        assert_eq!(cx.counts.0.get("patterns"), Some(&1));
        let v = values(&after.proof);
        assert_eq!(v.iter().filter(|s| s.starts_with('v')).count(), 20, "{v:?}");
        assert_eq!(v.len(), 21);
    }

    /// `(v_k = c) = v_k`: one variable for both places.
    #[test]
    fn equal_arguments_become_one_variable() {
        let (_, after, _) = run(|p, k| {
            let b = p.bool_ty;
            let (c, v) = (var(p, "c", b), var(p, &format!("v{k}"), b));
            let t = p.eq(v, c);
            p.eq(t, v)
        });
        assert_eq!(values(&after.proof).len(), 21);
    }

    /// The pattern has 2^`depth` leaves, and each of the twenty INST would
    /// walk it.
    fn large_pattern(depth: u32) -> State {
        let mut p = Proof::new();
        let bool_ty = p.bool_ty;
        let x = var(&mut p, "x", bool_ty);
        let th = p.refl(x).unwrap();
        let mut large = var(&mut p, "a", bool_ty);
        for _ in 0..depth {
            large = p.eq(large, large);
        }
        let mut named = vec![];
        for k in 0..20 {
            let v = var(&mut p, &format!("v{k}"), bool_ty);
            let t = p.eq(large, v);
            named.push((p.inst(th, &[(x, t)]).unwrap(), format!("thm{k}")));
        }
        State::new(&p, &Outline { named, ..Outline::default() }).unwrap()
    }

    #[test]
    fn a_limit_for_walks_is_kept() {
        let mut before = large_pattern(8);
        // the pattern has 2^10 nodes on each side of the theorem
        let more = 20.0 * 2.0 * f64::from(1 << 10);
        for (part, patterns) in [(0.9, None), (1.1, Some(&1))] {
            let mut cx = Context::new(&Patterns);
            cx.walk_limit = before.size.walk + (part * more / WALK_SHARE) as u64;
            let after = before.apply(&Patterns, &mut cx).unwrap();
            assert_eq!(cx.counts.0.get("patterns"), patterns);
            let added = (after.size.walk - before.size.walk) as f64;
            assert!(patterns.is_none() || (added / more - 1.0).abs() < 0.05, "{added} {more}");
        }
    }

    /// A pair for the common part costs less than walks through 2^14 nodes.
    #[test]
    fn large_common_parts_stay_in_the_pairs() {
        for (depth, pairs) in [(8, 1 + 20), (12, 1 + 2 * 20)] {
            let mut before = large_pattern(depth);
            let mut cx = Context::new(&Patterns);
            cx.inference_weight = 0.0;
            let after = before.apply(&Patterns, &mut cx).unwrap();
            assert_same_theorems(&before, &after);
            assert_eq!(values(&after.proof).len(), pairs);
            assert_eq!(after.size.walk < 4 * before.size.walk, depth == 12);
        }
    }

    /// The structure has the variable x of the theorem itself. Later pairs
    /// for x must not reach it.
    #[test]
    fn fixed_variables_are_not_instantiated() {
        let (_, _, cx) = run(|p, k| {
            let b = p.bool_ty;
            let (x, v) = (var(p, "x", b), var(p, &format!("v{k}"), b));
            let (l, r) = (p.eq(x, x), p.eq(v, x));
            p.eq(l, r)
        });
        assert_eq!(cx.counts.0.get("patterns"), Some(&1));
    }
}
