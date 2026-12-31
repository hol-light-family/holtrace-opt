//! Which files some proofs should share.
//!
//! The files are a tree. Its root is the base, its leaves are the deltas of
//! the proofs, and each node between them is a file for a family of similar
//! proofs. A check of one proof reads the files from the base to its delta.
//!
//! A byte costs 1 for each file that has it, and `weight` for each check
//! that reads it: `1 + weight * n` in a file above `n` proofs. What some
//! proofs need is in one file above all of them, or in several files further
//! down, whatever costs least. What a line needs is never further down than
//! the line: at least the same proofs need that.
//!
//! To find the tree, start with the deltas below the base, and always join
//! the two branches that have most in common. In the end, take out the files
//! that save less than the price of a further file.

/// Some of the proofs, a bit for each.
pub type Set = Vec<u64>;

pub fn has(set: &Set, k: usize) -> bool {
    (set[k / 64] >> (k % 64)) & 1 != 0
}

pub fn count(set: &Set) -> usize {
    set.iter().map(|w| w.count_ones() as usize).sum()
}

/// The search looks at this many sets of proofs, those with most bytes.
const MOST_SETS: usize = 5000;
/// What a further file costs, as a part of what a proof needs.
const FILE: f64 = 0.01;

/// Each node comes after the one above it; the first one is the root.
pub struct Tree {
    pub nodes: Vec<Node>,
    weight: f64,
}

pub struct Node {
    pub proofs: Set,
    pub above: Option<usize>,
    pub below: Vec<usize>,
}

impl Tree {
    /// Only a base and deltas.
    pub fn flat(proofs: usize, weight: f64) -> Tree {
        let words = proofs.div_ceil(64);
        let one = |k: usize| (0..words).map(|w| if k / 64 == w { 1 << (k % 64) } else { 0 }).collect();
        let mut all = vec![0; words];
        (0..proofs).for_each(|k| all[k / 64] |= 1 << (k % 64));
        let mut nodes = vec![Node { proofs: all, above: None, below: (1..=proofs).collect() }];
        nodes.extend((0..proofs).map(|k| Node { proofs: one(k), above: Some(0), below: vec![] }));
        Tree { nodes, weight }
    }

    /// `needed` has the bytes that exactly the proofs of a set need.
    ///
    /// Cost: the cube of the number of proofs, times the number of sets.
    pub fn find(needed: impl IntoIterator<Item = (Set, u64)>, proofs: usize, weight: f64) -> Tree {
        let mut needed: Vec<(Set, u64)> = needed.into_iter().collect();
        let sum: f64 = needed.iter().map(|x| count(&x.0) as f64 * x.1 as f64).sum();
        let price = FILE * sum / proofs.max(1) as f64;
        needed.retain(|x| count(&x.0) > 1);
        needed.sort_by(|a, b| (b.1, &a.0).cmp(&(a.1, &b.0)));
        needed.truncate(MOST_SETS);
        let mut s = Search::new(Tree::flat(proofs, weight), needed);
        while s.tree.nodes[0].below.len() > 2 {
            s.join();
        }
        while let Some((loss, k)) =
            (1..s.tree.nodes.len()).filter(|&k| s.inner(k)).map(|k| (s.loss(k), k)).min_by(|a, b| a.0.total_cmp(&b.0))
        {
            if loss >= price {
                break;
            }
            s.remove(k);
        }
        s.tree.compact()
    }

    /// Is a file at node `k` the place for what these proofs need, if it is
    /// not further up?
    pub fn fits(&self, k: usize, users: &Set) -> bool {
        let x = &self.nodes[k];
        !x.below.is_empty() && self.file(k) < x.below.iter().map(|&j| self.cost(j, users)).sum()
    }

    /// The costs of a byte in one file.
    fn file(&self, k: usize) -> f64 {
        1.0 + self.weight * count(&self.nodes[k].proofs) as f64
    }

    /// The costs of a byte for these proofs at node `k` or further down.
    fn cost(&self, k: usize, users: &Set) -> f64 {
        let x = &self.nodes[k];
        if x.proofs.iter().zip(users).all(|(a, b)| a & b == 0) {
            return 0.0;
        }
        match x.below.is_empty() {
            true => self.file(k),
            false => self.file(k).min(x.below.iter().map(|&j| self.cost(j, users)).sum()),
        }
    }

    /// Drops nodes that are not below the root, and sorts the others: each
    /// branch in one piece.
    fn compact(mut self) -> Tree {
        let mut nodes: Vec<Node> = vec![];
        let mut todo = vec![(0, None)];
        while let Some((k, above)) = todo.pop() {
            let below = std::mem::take(&mut self.nodes[k].below);
            todo.extend(below.iter().rev().map(|&j| (j, Some(nodes.len()))));
            if let Some(a) = above {
                let k = nodes.len();
                nodes[a].below.push(k);
            }
            nodes.push(Node { proofs: std::mem::take(&mut self.nodes[k].proofs), above, below: vec![] });
        }
        Tree { nodes, weight: self.weight }
    }
}

/// A tree with the costs of a byte for each set of proofs: at a node or
/// further down, and only further down.
struct Search {
    tree: Tree,
    needed: Vec<(Set, u64)>,
    cost: Vec<Vec<f64>>,
    below: Vec<Vec<f64>>,
}

impl Search {
    fn new(tree: Tree, needed: Vec<(Set, u64)>) -> Search {
        let cost: Vec<Vec<f64>> = (0..tree.nodes.len()).map(|k| needed.iter().map(|x| tree.cost(k, &x.0)).collect()).collect();
        let sum = |i: usize| tree.nodes[0].below.iter().map(|&k| cost[k][i]).sum();
        let mut below = vec![vec![]; tree.nodes.len()];
        below[0] = (0..needed.len()).map(sum).collect();
        Search { tree, needed, cost, below }
    }

    fn inner(&self, k: usize) -> bool {
        self.tree.nodes[k].above.is_some() && !self.tree.nodes[k].below.is_empty()
    }

    /// Puts a node above the two branches below the root that have most in
    /// common: the cost of one copy in each of them, compared with one file
    /// above them. That the base may have these bytes now does not count.
    /// Further nodes can still make a family of all that need them.
    fn join(&mut self) {
        let tops = &self.tree.nodes[0].below;
        let mut best: Option<(f64, usize, usize)> = None;
        for (n, &b) in tops.iter().enumerate() {
            for &a in &tops[..n] {
                let file = self.tree.file(a) + self.tree.file(b) - 1.0;
                let twice = self.cost[a].iter().zip(&self.cost[b]).zip(&self.needed).filter(|((p, q), _)| **p > 0.0 && **q > 0.0);
                let common: f64 = twice.map(|((p, q), x)| (p + q - file).max(0.0) * x.1 as f64).sum();
                if best.is_none_or(|x| common > x.0) {
                    best = Some((common, a, b));
                }
            }
        }
        let Some((_, a, b)) = best else { return };
        let k = self.tree.nodes.len();
        let proofs = self.tree.nodes[a].proofs.iter().zip(&self.tree.nodes[b].proofs).map(|(x, y)| x | y).collect();
        self.tree.nodes.push(Node { proofs, above: Some(0), below: vec![a, b] });
        self.tree.nodes[0].below.retain(|&j| j != a && j != b);
        self.tree.nodes[0].below.push(k);
        [a, b].iter().for_each(|&j| self.tree.nodes[j].above = Some(k));
        let file = self.tree.file(k);
        self.below.push((0..self.needed.len()).map(|i| self.cost[a][i] + self.cost[b][i]).collect());
        self.cost.push(self.below[k].iter().map(|&s| s.min(file)).collect());
        for i in 0..self.needed.len() {
            self.below[0][i] += self.cost[k][i] - self.below[k][i];
        }
    }

    /// The costs of all bytes without node `k`, compared with now.
    fn loss(&self, k: usize) -> f64 {
        let mut more: Vec<f64> = self.below[k].iter().zip(&self.cost[k]).map(|(s, c)| s - c).collect();
        let mut at = self.tree.nodes[k].above;
        while let Some(j) = at {
            let file = self.tree.file(j);
            for (i, m) in more.iter_mut().enumerate() {
                let old = self.below[j][i];
                *m = (old + *m).min(file) - old.min(file);
            }
            at = self.tree.nodes[j].above;
        }
        more.iter().zip(&self.needed).map(|(m, x)| m * x.1 as f64).sum()
    }

    /// Puts what is below node `k` below the node above it.
    fn remove(&mut self, k: usize) {
        let below = std::mem::take(&mut self.tree.nodes[k].below);
        let Some(above) = self.tree.nodes[k].above.take() else { return };
        below.iter().for_each(|&j| self.tree.nodes[j].above = Some(above));
        let place = self.tree.nodes[above].below.iter().position(|&j| j == k).expect("a node below the one above it");
        self.tree.nodes[above].below.splice(place..=place, below);
        let mut more: Vec<f64> = self.below[k].iter().zip(&self.cost[k]).map(|(s, c)| s - c).collect();
        let mut at = Some(above);
        while let Some(j) = at {
            let file = self.tree.file(j);
            for (i, m) in more.iter_mut().enumerate() {
                self.below[j][i] += *m;
                if j > 0 {
                    let new = self.below[j][i].min(file);
                    *m = new - self.cost[j][i];
                    self.cost[j][i] = new;
                }
            }
            at = self.tree.nodes[j].above;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(proofs: &[usize]) -> Set {
        vec![proofs.iter().map(|k| 1 << k).sum()]
    }

    /// The proofs of each file, and those above.
    fn files(t: &Tree) -> Vec<(Set, Option<usize>)> {
        t.nodes.iter().filter(|x| !x.below.is_empty()).map(|x| (x.proofs.clone(), x.above)).collect()
    }

    #[test]
    fn similar_proofs_get_a_file() {
        // all share a little, 0 with 2 and 1 with 3 and 4 a lot
        let needed = |own| [(set(&[0, 1, 2, 3, 4]), 10), (set(&[0, 2]), 100), (set(&[1, 3, 4]), 100), (set(&[3, 4]), 5), (set(&[1]), own)];
        // but not if this is little compared with the rest
        assert_eq!(files(&Tree::find(needed(100_000), 5, 0.03)).len(), 1);
        let t = Tree::find(needed(1000), 5, 0.03);
        let mut found = files(&t);
        found.sort();
        assert_eq!(found, [(set(&[0, 2]), Some(0)), (set(&[1, 3, 4]), Some(0)), (set(&[0, 1, 2, 3, 4]), None)]);
        let node = |s: &[usize]| t.nodes.iter().position(|x| x.proofs == set(s)).unwrap();
        let (a, b) = (node(&[0, 2]), node(&[1, 3, 4]));
        assert!(t.fits(0, &set(&[0, 1, 2, 3, 4])) && t.fits(0, &set(&[0, 1])));
        assert!(!t.fits(0, &set(&[0, 2])) && t.fits(a, &set(&[0, 2])));
        assert!(t.fits(b, &set(&[3, 4])) && !t.fits(b, &set(&[4])) && !t.fits(b, &set(&[0, 2])));
        // without families, all that two need is in the base
        let t = Tree::flat(5, 0.03);
        assert!(t.fits(0, &set(&[3, 4])) && !t.fits(0, &set(&[4])) && !t.fits(4, &set(&[3])));
    }

    #[test]
    fn families_have_families() {
        // two libraries, and pairs of proofs with one of them
        let needed = [
            (set(&[0, 1, 2, 3]), 500),
            (set(&[4, 5, 6, 7]), 500),
            (set(&[0, 1]), 100),
            (set(&[2, 3]), 100),
            (set(&[4, 5]), 100),
            (set(&[0, 5]), 1),
        ];
        let t = Tree::find(needed, 8, 0.03);
        let found = files(&t);
        assert_eq!(found.len(), 6, "{found:?}");
        let above = |s: &[usize]| t.nodes[found.iter().find(|x| x.0 == set(s)).unwrap().1.unwrap()].proofs.clone();
        assert_eq!(above(&[0, 1]), set(&[0, 1, 2, 3]));
        assert_eq!(above(&[2, 3]), set(&[0, 1, 2, 3]));
        assert_eq!(above(&[4, 5]), set(&[4, 5, 6, 7]));
        assert_eq!(above(&[4, 5, 6, 7]), set(&[0, 1, 2, 3, 4, 5, 6, 7]));
        assert!(t.nodes.iter().enumerate().skip(1).all(|(k, x)| x.above.unwrap() < k));
    }

    #[test]
    fn a_high_weight_keeps_files_small() {
        // to read a byte 5 times costs more than to store it twice
        let t = Tree::flat(5, 1.0);
        assert!(!t.fits(0, &set(&[0, 1])) && t.fits(0, &set(&[0, 1, 2, 3])));
        let t = Tree::find([(set(&[0, 1]), 100)], 5, 1.0);
        assert!(files(&t).iter().any(|x| x.0 == set(&[0, 1])));
    }

    #[test]
    fn what_more_proofs_need_is_no_further_down() {
        let needed = (1..64u64).map(|m| (vec![m], m * 7919 % 101));
        for weight in [0.0, 0.03, 0.1, 0.3, 1.0] {
            let t = Tree::find(needed.clone(), 6, weight);
            for a in 1..64u64 {
                for b in (1..64).filter(|b| a & b == a) {
                    assert!((0..t.nodes.len()).all(|k| !t.fits(k, &vec![a]) || t.fits(k, &vec![b])));
                }
            }
        }
    }

    /// The costs that the search keeps are those of the tree.
    #[test]
    fn costs_are_up_to_date() {
        let needed: Vec<(Set, u64)> = (1..256u64).map(|m| (vec![m], m * 7919 % 101)).filter(|x| count(&x.0) > 1).collect();
        let mut s = Search::new(Tree::flat(8, 0.1), needed.clone());
        let total = |t: &Tree| needed.iter().map(|x| x.1 as f64 * t.cost(0, &x.0)).sum::<f64>();
        while s.tree.nodes[0].below.len() > 2 {
            s.join();
        }
        for k in [12, 10, 9] {
            let (before, loss) = (total(&s.tree), s.loss(k));
            s.remove(k);
            assert!((total(&s.tree) - before - loss).abs() < 1e-6);
            for (j, _) in s.tree.nodes.iter().enumerate().filter(|x| x.0 == 0 || x.1.above.is_some()).skip(1) {
                needed.iter().enumerate().for_each(|(i, x)| assert!((s.cost[j][i] - s.tree.cost(j, &x.0)).abs() < 1e-9));
            }
        }
    }
}
