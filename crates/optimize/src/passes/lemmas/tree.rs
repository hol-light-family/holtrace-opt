//! How to make many instances of one lemma with few and short INST lines.
//!
//! Example: a lemma over (x, y, z) is needed at (a, b, 1), (a, b, 2),
//! (a, b, 3). Three INST lines with three pairs cost nine pairs; first
//! instantiating x := a, y := b and then z three times costs five. In
//! general the instances form a tree: the root is the lemma, a node fixes
//! some arguments, and every needed instance is made from one node.
//!
//! The tree is built greedily from the root: take the argument whose
//! grouping by value saves most, make a node for each group that pays, and
//! go on in the groups. Finding the best tree is a hard problem.
//!
//! A node is an INST of its parent or, if the class can be derived by its
//! rule and that is cheaper, another derivation; the same holds for the
//! needed instances.
//!
//! Cost: for n instances and k arguments O(k n log n) for each level of the
//! tree, since only the five most promising arguments are tried.

use super::cost::Weights;
use super::tools::*;
use inspect::util::FastSet;
use inspect::{Name, Proof, Terms, Tm};

/// Variables x0, x1, .. for lemmas. Few names give short references.
#[derive(Default)]
pub struct Pool(Vec<Name>);

impl Pool {
    pub fn var(&mut self, t: &mut Proof, i: usize, ty: inspect::Ty) -> Tm {
        while self.0.len() <= i {
            let n = t.name(&format!("x{}", self.0.len()));
            self.0.push(n);
        }
        t.var(self.0[i], ty)
    }

    /// The first variable of the type that is not in `used`; adds it.
    pub fn unused(&mut self, t: &mut Proof, ty: inspect::Ty, used: &mut FastSet<Tm>) -> Tm {
        (0..).map(|i| self.var(t, i, ty)).find(|&v| used.insert(v)).expect("the pool is endless")
    }
}

/// The instances that are needed, and what is known about the lemma.
pub struct Needed<'a> {
    /// arguments of the lemma
    pub width: usize,
    /// `width` values for each instance, one instance after the other
    pub rows: &'a [Tm],
    /// the variables of the lemma, one for each argument
    pub root: &'a [Tm],
    /// variables that occur in the lemma besides `root`
    pub fixed: &'a [Tm],
    /// how often each argument occurs in the statement, as a tree
    pub occurrences: &'a [f64],
    /// tree size of the statement
    pub size: f64,
    /// price of one more derivation; None: only the root can be derived
    pub derive: Option<f64>,
    pub weights: &'a Weights,
}

#[derive(Debug)]
pub struct Node {
    pub parent: usize,
    /// derived by the rule instead of an INST of the parent
    pub derived: bool,
    args: usize,
    /// tree size of the statement at this node
    pub size: f64,
}

pub struct InstanceTree<'a> {
    n: Needed<'a>,
    /// the root is node 0; parents come first
    pub nodes: Vec<Node>,
    args: Vec<Tm>,
    /// for each argument of a node: is it fixed here?
    fixed: Vec<bool>,
    /// for each needed instance its node; None: derive it
    pub node_of: Vec<Option<usize>>,
    /// price of everything except the root
    pub cost: f64,
    tables: Tables,
}

/// Tables that are too large to be made for each tree.
#[derive(Default)]
pub struct Tables {
    walk: Walk,
    distinct: StampMap,
}

/// Arguments tried at each step.
const CANDIDATES: usize = 5;

impl<'a> InstanceTree<'a> {
    pub fn build(t: &mut Proof, pool: &mut Pool, tables: &mut Tables, n: Needed<'a>) -> Self {
        let count = n.rows.len() / n.width.max(1);
        let mut tree = InstanceTree {
            nodes: vec![Node { parent: 0, derived: true, args: 0, size: n.size }],
            args: n.root.to_vec(),
            fixed: vec![false; n.width],
            node_of: vec![Some(0); count],
            cost: 0.0,
            tables: std::mem::take(tables),
            n,
        };
        tree.split(t, pool, 0, (0..count as u32).collect());
        *tables = std::mem::take(&mut tree.tables);
        tree
    }

    pub fn row(&self, i: usize) -> &[Tm] {
        &self.n.rows[i * self.n.width..][..self.n.width]
    }

    /// The arguments at a node.
    pub fn args(&self, node: usize) -> &[Tm] {
        &self.args[self.nodes[node].args..][..self.n.width]
    }

    fn is_fixed(&self, node: usize, j: usize) -> bool {
        self.fixed[self.nodes[node].args + j]
    }

    /// Distributes `rows` over new children of `node`; the rest hangs
    /// directly below it.
    fn split(&mut self, t: &mut Proof, pool: &mut Pool, node: usize, mut rows: Vec<u32>) {
        while rows.len() >= 2 {
            let mut best = (0.5, None);
            for j in self.candidates(node, &rows) {
                let sorted = self.sorted(&rows, j);
                let all_as_here = self.args(node)[j] == self.row(sorted[0] as usize)[j];
                if all_as_here && self.groups(&sorted, j).count() == 1 {
                    continue;
                }
                let gain = self.groups(&sorted, j).filter(|g| g.len() >= 2).map(|g| self.gain(t, node, g)).sum();
                if gain > best.0 {
                    best = (gain, Some((j, sorted)));
                }
            }
            let Some((j, sorted)) = best.1 else { break };
            rows.clear();
            let groups: Vec<Vec<u32>> = self.groups(&sorted, j).map(<[u32]>::to_vec).collect();
            for g in groups {
                if g.len() >= 2 && self.gain(t, node, &g) > 0.0 {
                    let child = self.child(t, pool, node, &g);
                    self.split(t, pool, child, g);
                } else {
                    rows.extend(g);
                }
            }
        }
        for r in rows {
            let (mut pairs, mut occurrences) = (0, 0.0);
            for (j, (&x, &a)) in self.row(r as usize).iter().zip(self.args(node)).enumerate() {
                if x != a {
                    pairs += 1;
                    occurrences += self.n.occurrences[j];
                }
            }
            let inst = self.n.weights.inst(pairs as f64, self.nodes[node].size, occurrences);
            self.cost += self.cheaper(inst);
            self.node_of[r as usize] = if self.n.derive.is_some_and(|d| d <= inst) { None } else { Some(node) };
        }
    }

    fn cheaper(&self, inst: f64) -> f64 {
        self.n.derive.map_or(inst, |d| d.min(inst))
    }

    /// Arguments with repeated values, those with few different values first.
    fn candidates(&mut self, node: usize, rows: &[u32]) -> Vec<usize> {
        let mut c = vec![];
        for j in 0..self.n.width {
            if self.is_fixed(node, j) {
                continue;
            }
            self.tables.distinct.reset();
            let mut different = 0;
            for &r in rows {
                different += self.tables.distinct.add(self.n.rows[r as usize * self.n.width + j]) as usize;
            }
            let as_here = different == 1 && self.row(rows[0] as usize)[j] == self.args(node)[j];
            if different < rows.len() && !as_here {
                c.push((different, j));
            }
        }
        c.sort_unstable();
        if c.len() > CANDIDATES {
            c[CANDIDATES - 1] = c[c.len() / 2];
            c.truncate(CANDIDATES);
        }
        c.into_iter().map(|x| x.1).collect()
    }

    fn sorted(&self, rows: &[u32], j: usize) -> Vec<u32> {
        let mut v = rows.to_vec();
        v.sort_unstable_by_key(|&r| (self.row(r as usize)[j], r));
        v
    }

    /// Maximal groups of rows with the same argument `j`.
    fn groups<'b>(&'b self, sorted: &'b [u32], j: usize) -> impl Iterator<Item = &'b [u32]> {
        sorted.chunk_by(move |&a, &b| self.row(a as usize)[j] == self.row(b as usize)[j])
    }

    /// The common value of argument `j` in all `rows`.
    fn common(&self, rows: &[u32], j: usize) -> Option<Tm> {
        let x = self.row(rows[0] as usize)[j];
        rows.iter().all(|&r| self.row(r as usize)[j] == x).then_some(x)
    }

    /// What a child of `node` for these rows saves: their common arguments
    /// are given once instead of each time.
    fn gain(&self, t: &Terms, node: usize, rows: &[u32]) -> f64 {
        let w = self.n.weights;
        let (mut pairs, mut growth, mut occurrences) = (0.0, 0.0, 0.0);
        for j in (0..self.n.width).filter(|&j| !self.is_fixed(node, j)) {
            match self.common(rows, j) {
                Some(x) if x != self.args(node)[j] => {
                    pairs += 1.0;
                    growth += self.n.occurrences[j] * (t.tree_size(x) as f64 - 1.0);
                    occurrences += self.n.occurrences[j];
                }
                _ => {}
            }
        }
        let price = self.cheaper(w.inst(pairs, self.nodes[node].size, occurrences));
        let saved = w.pair * pairs + w.tree * (w.lookup * pairs * occurrences - growth);
        saved * rows.len() as f64 - price
    }

    fn child(&mut self, t: &mut Proof, pool: &mut Pool, node: usize, rows: &[u32]) -> usize {
        let at = self.args.len();
        let width = self.n.width;
        let (mut pairs, mut occurrences, mut size) = (0, 0.0, self.nodes[node].size);
        for j in 0..width {
            let here = self.args(node)[j];
            let common = if self.is_fixed(node, j) { None } else { self.common(rows, j) };
            if let Some(x) = common {
                if x != here {
                    pairs += 1;
                    occurrences += self.n.occurrences[j];
                }
                size += self.n.occurrences[j] * (t.tree_size(x) as f64 - 1.0);
            }
            self.args.push(common.unwrap_or(here));
            self.fixed.push(common.is_some() || self.is_fixed(node, j));
        }
        pairs += self.rename_captured(t, pool, at);
        let inst = self.n.weights.inst(pairs as f64, self.nodes[node].size, occurrences);
        let derived = self.n.derive.is_some_and(|d| d <= inst);
        self.cost += self.cheaper(inst);
        self.nodes.push(Node { parent: node, derived, args: at, size });
        self.nodes.len() - 1
    }

    /// The arguments that are still open are variables. If such a variable
    /// occurs in a value that is now fixed, it gets another name. Returns
    /// the number of renamings.
    fn rename_captured(&mut self, t: &mut Proof, pool: &mut Pool, at: usize) -> usize {
        let args = &mut self.args[at..at + self.n.width];
        let fixed = &self.fixed[at..at + self.n.width];
        let split = |f: bool| args.iter().zip(fixed).filter(move |x| *x.1 == f).fold(0, |b, x| b | t.var_filter(*x.0));
        if split(true) & split(false) == 0 {
            return 0;
        }
        self.tables.walk.start();
        let mut free = vec![];
        for (&x, _) in args.iter().zip(fixed).filter(|x| *x.1) {
            self.tables.walk.free_vars(t, x, &mut free);
        }
        let mut used: FastSet<Tm> = free.into_iter().chain(self.n.fixed.iter().copied()).collect();
        let captured: Vec<usize> = (0..args.len()).filter(|&j| !fixed[j] && !used.insert(args[j])).collect();
        for &j in &captured {
            let y = t.type_of(args[j]);
            args[j] = pool.unused(t, y, &mut used);
        }
        captured.len()
    }
}
