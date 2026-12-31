//! The search for the names. See the head of [`super`].

use super::{Web, Webs};
use crate::passes::lemmas::cost;
use inspect::util::{both, in_batches, in_parallel, FastMap, FastSet};
use inspect::{Proof, Rule, Term, Thm, Tm, Ty};

/// The prices of [`cost`] in tenths of a byte.
const TERM: i64 = (10.0 * cost::TERM) as i64;
const PAIR: i64 = (10.0 * cost::PAIR) as i64;
/// Names to try for each web.
const TRIES: usize = 5;
/// Names to remember for each term with a web cut out.
const NAMES_PER_KEY: usize = 3;
/// Terms with more nodes are not compared as a whole.
const MAX_PATTERN: usize = 300;
/// Changes of several webs that concern more terms are not tried.
const MAX_TERMS: usize = 5000;
/// Terms of the same form to take names from.
const MODELS: usize = 4;

/// A term of the file with webs for its free variables. Equal ones exist
/// once, and parts come first.
type Node = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Shape {
    /// free
    Web(Web),
    /// a constant, a bound variable or a term without free variables
    Fixed(Tm),
    App(Node, Node),
    Abs(Node, Node),
}

pub struct Names<'a> {
    webs: &'a Webs,
    /// the present name of each web, at its representative
    pub of_web: Vec<Tm>,
    type_of: Vec<Ty>,
    open: Vec<Web>,
    shapes: Vec<Shape>,
    ids: FastMap<Shape, Node>,
    users: Users,
    /// identifies the term that a node is with the present names
    hashes: Vec<u64>,
    /// hashes for a name that is only tried, valid where `stamps` has `stamp`
    trial: Vec<u64>,
    stamps: Vec<u32>,
    stamp: u32,
    /// how many nodes are the same term now
    count: FastMap<u64, u32>,
    /// the webs of its type that each web meets somewhere
    meets: FastMap<Web, Vec<Web>>,
    /// webs that an INST connects, and in how many lines
    moves: FastMap<Web, Vec<(Web, u32)>>,
    pub terms_saved: i64,
    pub pairs_saved: i64,
    threads: usize,
}

/// The terms that contain a node directly.
#[derive(Default)]
struct Users {
    /// those of node n: `all[first[n]..first[n + 1]]`
    all: Vec<Node>,
    first: Vec<u32>,
}

impl Users {
    fn of(&self, n: Node) -> &[Node] {
        &self.all[self.first[n as usize] as usize..self.first[n as usize + 1] as usize]
    }

    /// All terms that contain `n`, and `n` itself, parts first. `stamps` has
    /// another number than `stamp` for each node.
    fn above(&self, n: Node, stamps: &mut [u32], stamp: u32) -> Vec<Node> {
        let mut found = vec![n];
        let mut k = 0;
        while k < found.len() {
            for &u in self.of(found[k]) {
                if std::mem::replace(&mut stamps[u as usize], stamp) != stamp {
                    found.push(u);
                }
            }
            k += 1;
        }
        found.sort_unstable();
        found
    }
}

fn mix(a: u64, b: u64) -> u64 {
    let mut z = (a ^ b.rotate_left(29)).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z ^= z >> 31;
    z = z.wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ z >> 29
}

/// The hash of a leaf; it is the same for a free and a bound variable.
fn leaf(t: Tm) -> u64 {
    mix(1, t as u64)
}

const HOLE: u64 = 0x5bd1_e995_7b7d_159d;

impl<'a> Names<'a> {
    pub fn new(p: &Proof, webs: &'a Webs, threads: usize) -> Self {
        let mut of_web = vec![0; webs.up.len()];
        let mut type_of = vec![0; webs.up.len()];
        let mut open: Vec<Web> = vec![];
        for &(x, w) in &webs.scope {
            let w = webs.root(w);
            // the name in the first inference with the web
            if of_web[w as usize] == 0 {
                of_web[w as usize] = x + 1;
                type_of[w as usize] = p.type_of(x);
                if !webs.kept.contains_key(&w) {
                    open.push(w);
                }
            }
        }
        of_web.iter_mut().for_each(|x| *x = x.saturating_sub(1));
        let mut s = Names {
            webs,
            of_web,
            type_of,
            open,
            shapes: vec![],
            ids: FastMap::default(),
            users: Users::default(),
            threads,
            hashes: vec![],
            trial: vec![],
            stamps: vec![],
            stamp: 1,
            count: FastMap::default(),
            meets: FastMap::default(),
            moves: FastMap::default(),
            terms_saved: 0,
            pairs_saved: 0,
        };
        // terms can be deep, so this thread with its large stack takes them
        ((), (s.meets, s.moves)) = both(threads, || s.read_terms(p), || (meetings(p, webs), moves(p, webs)));
        s
    }

    fn node(&mut self, s: Shape) -> Node {
        let next = self.shapes.len() as Node;
        let n = *self.ids.entry(s).or_insert(next);
        if n == next {
            self.shapes.push(s);
            let h = self.hash(s, |s, n| s.hashes[n as usize]);
            self.hashes.push(h);
            if matches!(s, Shape::App(..) | Shape::Abs(..)) {
                *self.count.entry(h).or_default() += 1;
            }
        }
        n
    }
    fn hash(&self, s: Shape, part: impl Fn(&Self, Node) -> u64) -> u64 {
        match s {
            Shape::Web(w) => leaf(self.of_web[w as usize]),
            Shape::Fixed(t) => leaf(t),
            Shape::App(a, b) => mix(mix(3, part(self, a)), part(self, b)),
            Shape::Abs(a, b) => mix(mix(4, part(self, a)), part(self, b)),
        }
    }

    /// Makes the nodes of all terms that the file writes.
    fn read_terms(&mut self, p: &Proof) {
        let mut memo: FastMap<(Tm, u64), (Thm, Node)> = FastMap::default();
        for i in 0..p.len() {
            match p.rule(i) {
                Rule::Inst => {
                    for (_, t) in p.pairs(i) {
                        self.read(p, i, t, &mut vec![], 0, &mut memo);
                    }
                }
                Rule::Beta => {
                    let Term::App { fun, arg: v } = p.term(p.arg(i, 0)) else { continue };
                    let Term::Abs { body, .. } = p.term(fun) else { continue };
                    let b = self.read(p, i, body, &mut vec![], 0, &mut memo);
                    let v = self.read(p, i, v, &mut vec![], 0, &mut memo);
                    let f = self.node(Shape::Abs(v, b));
                    self.node(Shape::App(f, v));
                }
                _ => {
                    for &t in p.term_args(i) {
                        self.read(p, i, t, &mut vec![], 0, &mut memo);
                    }
                }
            }
        }
        self.ids = FastMap::default();
        self.trial = vec![0; self.shapes.len()];
        self.stamps = vec![0; self.shapes.len()];
        let mut first = vec![0u32; self.shapes.len() + 1];
        let parts = |s: Shape| match s {
            Shape::App(a, b) | Shape::Abs(a, b) if a != b => [Some(a), Some(b)],
            Shape::App(a, _) | Shape::Abs(a, _) => [Some(a), None],
            _ => [None, None],
        };
        for &s in &self.shapes {
            parts(s).into_iter().flatten().for_each(|a| first[a as usize + 1] += 1);
        }
        for k in 1..first.len() {
            first[k] += first[k - 1];
        }
        let mut next = first.clone();
        let mut all = vec![0; *first.last().expect("not empty") as usize];
        for (n, &s) in self.shapes.iter().enumerate() {
            for a in parts(s).into_iter().flatten() {
                all[next[a as usize] as usize] = n as Node;
                next[a as usize] += 1;
            }
        }
        self.users = Users { all, first };
    }

    /// `bound`: the binders above `t`. `hidden` stands for those among them
    /// that are also free variables of the inference.
    fn read(&mut self, p: &Proof, i: Thm, t: Tm, bound: &mut Vec<Tm>, hidden: u64, memo: &mut FastMap<(Tm, u64), (Thm, Node)>) -> Node {
        if !p.has_vars(t) {
            return self.node(Shape::Fixed(t));
        }
        if let Term::Var { .. } = p.term(t) {
            return match self.webs.web(i, t).filter(|_| !bound.contains(&t)) {
                Some(w) => self.node(Shape::Web(self.webs.root(w))),
                None => self.node(Shape::Fixed(t)),
            };
        }
        if let Some(&(_, n)) = memo.get(&(t, hidden)).filter(|m| m.0 == i) {
            return n;
        }
        let n = match p.term(t) {
            Term::App { fun, arg } => {
                let a = self.read(p, i, fun, bound, hidden, memo);
                let b = self.read(p, i, arg, bound, hidden, memo);
                self.node(Shape::App(a, b))
            }
            Term::Abs { var, body } => {
                let new = self.webs.web(i, var).is_some() && !bound.contains(&var);
                bound.push(var);
                let b = self.read(p, i, body, bound, if new { mix(hidden, var as u64) } else { hidden }, memo);
                bound.pop();
                let a = self.node(Shape::Fixed(var));
                self.node(Shape::Abs(a, b))
            }
            _ => self.node(Shape::Fixed(t)),
        };
        memo.insert((t, hidden), (i, n));
        n
    }

    /// The terms that contain a web, parts first.
    fn terms_with(&mut self, w: Web, node_of: &FastMap<Web, Node>) -> Vec<Node> {
        let Some(&n) = node_of.get(&w) else { return vec![] };
        self.stamp += 2;
        self.users.above(n, &mut self.stamps, self.stamp - 1)
    }

    /// Walks through a term from the left and numbers its webs. Returns a
    /// hash that is the same for terms that differ only in names.
    fn pattern(&self, n: Node, webs: &mut Vec<Web>, steps: &mut usize) -> u64 {
        *steps += 1;
        if *steps > MAX_PATTERN {
            return 0;
        }
        match self.shapes[n as usize] {
            Shape::Web(w) => {
                let k = webs.iter().position(|&x| x == w).unwrap_or_else(|| {
                    webs.push(w);
                    webs.len() - 1
                });
                mix(mix(HOLE, self.type_of[w as usize] as u64), k as u64)
            }
            Shape::Fixed(t) => leaf(t),
            Shape::App(a, b) => mix(mix(3, self.pattern(a, webs, steps)), self.pattern(b, webs, steps)),
            Shape::Abs(a, b) => mix(mix(4, self.pattern(a, webs, steps)), self.pattern(b, webs, steps)),
        }
    }

    /// Looks for terms that differ only in names, large ones first, and gives
    /// all webs of one the names from the other in one step.
    pub fn align(&mut self) -> usize {
        let node_of = self.node_of();
        // the first terms with each pattern
        let mut models: FastMap<u64, Vec<Node>> = FastMap::default();
        let mut todo: Vec<(usize, Node, u64)> = vec![];
        let webs: Vec<(Web, Node)> = node_of.iter().map(|(&w, &n)| (w, n)).collect();
        let mut size: FastMap<Web, usize> = FastMap::default();
        let stamps = || (vec![0; self.shapes.len()], 0);
        let count = |_: &(), (stamps, stamp): &mut (Vec<u32>, u32), &(w, n): &(Web, Node)| {
            *stamp += 1;
            (w, self.users.above(n, stamps, *stamp).len())
        };
        in_batches(self.threads, 1 << 16, &webs, (), stamps, count, |_, _, found, _| size.extend(found));
        let nodes = self.shapes.len() as Node;
        let ranges = (0..nodes).step_by(1 << 16).map(|n| n..nodes.min(n + (1 << 16))).collect();
        let patterns = in_parallel(self.threads, ranges, |range: std::ops::Range<Node>| {
            let (mut found, mut webs) = (vec![], vec![]);
            for n in range.filter(|&n| matches!(self.shapes[n as usize], Shape::App(..) | Shape::Abs(..))) {
                webs.clear();
                let mut steps = 0;
                let h = self.pattern(n, &mut webs, &mut steps);
                if steps <= MAX_PATTERN && webs.len() > 1 {
                    found.push((steps, n, h));
                }
            }
            found
        });
        for (steps, n, h) in patterns.into_iter().flatten() {
            models.entry(h).or_default().push(n);
            todo.push((steps, n, h));
        }
        todo.retain(|x| models[&x.2].len() > 1);
        todo.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        let mut done: FastSet<Node> = FastSet::default();
        let mut changes = 0;
        for (_, n, h) in todo {
            // its parts have a partner if it has one
            let user_done = self.users.of(n).iter().any(|u| done.contains(u));
            done.insert(n);
            if user_done || self.count[&self.hashes[n as usize]] > 1 {
                continue;
            }
            let mut mine = vec![];
            self.pattern(n, &mut mine, &mut 0);
            let mut best: (i64, Vec<(Web, Tm)>) = (0, vec![]);
            let mut seen: Vec<Vec<Tm>> = vec![];
            for &m in models[&h].iter().filter(|&&m| m != n).take(MODELS) {
                let mut theirs = vec![];
                self.pattern(m, &mut theirs, &mut 0);
                let names: Vec<Tm> = theirs.iter().map(|&w| self.of_web[w as usize]).collect();
                if seen.contains(&names) {
                    continue;
                }
                let Some(change) = self.joint(&mine, &names) else { continue };
                seen.push(names);
                if change.iter().map(|c| size.get(&c.0).copied().unwrap_or(0)).sum::<usize>() > MAX_TERMS {
                    continue;
                }
                if let Some(gain) = self.gain(&change, &node_of) {
                    if gain > best.0 {
                        best = (gain, change);
                    }
                }
            }
            if best.0 > 0 {
                let all = self.terms_with_any(&best.1, &node_of);
                self.rename(&best.1, &all);
                changes += 1;
            }
        }
        changes
    }

    /// The change that gives `webs` these names. Webs in the way get names
    /// that become free.
    fn joint(&self, webs: &[Web], names: &[Tm]) -> Option<Vec<(Web, Tm)>> {
        let mut change: Vec<(Web, Tm)> =
            webs.iter().copied().zip(names.iter().copied()).filter(|c| self.of_web[c.0 as usize] != c.1).collect();
        let mut spare: Vec<(Ty, Tm)> =
            change.iter().map(|c| (self.type_of[c.0 as usize], self.of_web[c.0 as usize])).filter(|x| !names.contains(&x.1)).collect();
        for k in 0..change.len() {
            let (w, x) = change[k];
            let mut others = vec![];
            self.with_name(w, x, |v| others.push(v));
            others.sort_unstable();
            others.dedup();
            for v in others {
                if !change.iter().any(|c| c.0 == v) {
                    let at = spare.iter().position(|x| x.0 == self.type_of[v as usize])?;
                    change.push((v, spare.swap_remove(at).1));
                }
            }
        }
        self.is_allowed(&change).then_some(change)
    }

    /// Bytes that a change saves; undoes it.
    fn gain(&mut self, change: &[(Web, Tm)], node_of: &FastMap<Web, Node>) -> Option<i64> {
        let undo: Vec<(Web, Tm)> = change.iter().map(|&(v, _)| (v, self.of_web[v as usize])).collect();
        let all = self.terms_with_any(change, node_of);
        let gain = self.rename(change, &all);
        self.rename(&undo, &all);
        gain
    }

    fn node_of(&self) -> FastMap<Web, Node> {
        let webs = (0..self.shapes.len() as Node).filter_map(|n| match self.shapes[n as usize] {
            Shape::Web(w) => Some((w, n)),
            _ => None,
        });
        webs.collect()
    }

    /// Looks at each web once. Returns how many changes it made.
    pub fn improve(&mut self) -> usize {
        let node_of = self.node_of();
        let index = self.index(&node_of);
        let mut changes = 0;
        let mut holed = vec![];
        for k in 0..self.open.len() {
            let w = self.open[k];
            let nodes = self.terms_with(w, &node_of);
            let old = self.of_web[w as usize];
            let mut votes: FastMap<Tm, i64> = FastMap::default();
            self.holed(w, &nodes, &mut holed);
            for names in holed.iter().filter_map(|h| index.get(h)) {
                for &x in names.iter().filter(|&&x| x != 0 && x - 1 != old) {
                    *votes.entry(x - 1).or_default() += TERM;
                }
            }
            for &(v, n) in self.moves.get(&w).into_iter().flatten() {
                *votes.entry(self.of_web[v as usize]).or_default() += PAIR * n as i64;
            }
            votes.remove(&old);
            let mut votes: Vec<(i64, Tm)> = votes.into_iter().map(|(x, n)| (-n, x)).collect();
            votes.sort_unstable();
            votes.truncate(TRIES);
            if votes.is_empty() {
                continue;
            }
            self.count_terms(&nodes, false);
            let now = self.new_terms(old, &nodes).map_or(0, |n| n * TERM);
            let mut best: (i64, Vec<(Web, Tm)>) = (0, vec![]);
            let mut swaps = vec![];
            for (vote, new) in votes {
                let mut change = vec![(w, new)];
                self.with_name(w, new, |v| change.push((v, old)));
                if change.len() == 1 {
                    let Some(terms) = self.new_terms(new, &nodes) else { continue };
                    let gain = now - terms * TERM + self.pairs_gain(w, new);
                    if gain > best.0 {
                        best = (gain, change);
                    }
                } else {
                    // a web that has the name already takes the old one
                    change.sort_unstable();
                    change.dedup();
                    if change.len() <= 3 && -vote > best.0 && self.is_allowed(&change) {
                        swaps.push(change);
                    }
                }
            }
            self.count_terms(&nodes, true);
            for change in swaps {
                if let Some(gain) = self.gain(&change, &node_of).filter(|&g| g > best.0) {
                    best = (gain, change);
                }
            }
            if best.0 > 0 {
                let all = self.terms_with_any(&best.1, &node_of);
                self.rename(&best.1, &all);
                changes += 1;
            }
        }
        changes
    }

    /// Adds or removes nodes from the count of terms.
    fn count_terms(&mut self, nodes: &[Node], add: bool) {
        for &n in nodes.iter().filter(|&&n| !matches!(self.shapes[n as usize], Shape::Web(_))) {
            let h = self.hashes[n as usize];
            if add {
                *self.count.entry(h).or_default() += 1;
            } else {
                let c = self.count.get_mut(&h).expect("counted");
                *c -= 1;
                if *c == 0 {
                    self.count.remove(&h);
                }
            }
        }
    }

    /// How many terms the nodes about a web add to the count if it has the
    /// name `x`; nothing if a binder would catch `x`.
    fn new_terms(&mut self, x: Tm, nodes: &[Node]) -> Option<i64> {
        let mut new = 0;
        for &n in nodes {
            let s = self.shapes[n as usize];
            if let Shape::Abs(v, _) = s {
                if self.shapes[v as usize] == Shape::Fixed(x) {
                    return None;
                }
            }
            let h = match s {
                Shape::Web(_) => leaf(x),
                _ => self.hash(s, |s, n| if s.stamps[n as usize] == s.stamp { s.trial[n as usize] } else { s.hashes[n as usize] }),
            };
            self.trial[n as usize] = h;
            self.stamps[n as usize] = self.stamp;
            new += (n != nodes[0] && !self.count.contains_key(&h)) as i64;
        }
        self.stamp += 1;
        Some(new)
    }

    /// Bytes for INST pairs that `w` saves with the name `x`.
    fn pairs_gain(&self, w: Web, x: Tm) -> i64 {
        let old = self.of_web[w as usize];
        let moves = self.moves.get(&w).into_iter().flatten().map(|m| (self.of_web[m.0 as usize], m.1 as i64));
        moves.map(|(y, n)| n * ((y == x) as i64 - (y == old) as i64)).sum::<i64>() * PAIR
    }

    fn terms_with_any(&mut self, change: &[(Web, Tm)], node_of: &FastMap<Web, Node>) -> Vec<Node> {
        let mut all: Vec<Node> = change.iter().flat_map(|c| self.terms_with(c.0, node_of)).collect();
        all.sort_unstable();
        all.dedup();
        all
    }

    /// Webs with the name `x` that meet `w`.
    fn with_name(&self, w: Web, x: Tm, mut f: impl FnMut(Web)) {
        for &v in self.meets.get(&w).into_iter().flatten() {
            if self.of_web[v as usize] == x {
                f(v);
            }
        }
    }

    /// Would all names still be different where they have to be?
    fn is_allowed(&self, change: &[(Web, Tm)]) -> bool {
        change.iter().all(|&(w, x)| {
            let mut free = !self.webs.kept.contains_key(&w);
            self.with_name(w, x, |v| free &= change.iter().any(|c| c.0 == v && c.1 != x));
            free
        })
    }

    /// Changes names; `nodes` are the terms about these webs. Returns the
    /// gain, or nothing if a variable would be caught by a binder.
    fn rename(&mut self, change: &[(Web, Tm)], nodes: &[Node]) -> Option<i64> {
        let before = self.pairs(change);
        for &(w, x) in change {
            self.of_web[w as usize] = x;
        }
        let pairs = before - self.pairs(change);
        let mut terms = 0;
        let mut caught = false;
        let is_term = |s: Shape| matches!(s, Shape::App(..) | Shape::Abs(..));
        for &n in nodes.iter().filter(|&&n| is_term(self.shapes[n as usize])) {
            let c = self.count.get_mut(&self.hashes[n as usize]).expect("counted");
            *c -= 1;
            if *c == 0 {
                self.count.remove(&self.hashes[n as usize]);
                terms += 1;
            }
        }
        for &n in nodes {
            let s = self.shapes[n as usize];
            if let Shape::Abs(v, _) = s {
                if let Shape::Fixed(v) = self.shapes[v as usize] {
                    caught |= change.iter().any(|c| c.1 == v);
                }
            }
            let h = self.hash(s, |s, n| s.hashes[n as usize]);
            self.hashes[n as usize] = h;
            if is_term(s) {
                let c = self.count.entry(h).or_default();
                *c += 1;
                terms -= (*c == 1) as i64;
            }
        }
        self.terms_saved += terms;
        self.pairs_saved += pairs;
        (!caught).then_some(terms * TERM + pairs * PAIR)
    }

    /// INST pairs that these webs need. A pair between two of them counts
    /// twice, before and after a change alike.
    fn pairs(&self, change: &[(Web, Tm)]) -> i64 {
        let of = |w: Web| self.moves.get(&w).into_iter().flatten().filter(move |m| self.of_web[m.0 as usize] != self.of_web[w as usize]);
        change.iter().flat_map(|c| of(c.0)).map(|m| m.1 as i64).sum()
    }

    /// For each term with one web cut out, names that the web has in such
    /// terms. A name is stored plus 1.
    fn index(&mut self, node_of: &FastMap<Web, Node>) -> FastMap<u64, [Tm; NAMES_PER_KEY]> {
        let mut index: FastMap<u64, [Tm; NAMES_PER_KEY]> = FastMap::default();
        let mut webs: Vec<Web> = node_of.keys().copied().collect();
        webs.sort_unstable();
        let mut holed = vec![];
        for w in webs {
            let x = self.of_web[w as usize] + 1;
            let nodes = self.terms_with(w, node_of);
            self.holed(w, &nodes, &mut holed);
            for &h in &holed {
                let names = index.entry(h).or_default();
                if !names.contains(&x) {
                    if let Some(free) = names.iter_mut().find(|n| **n == 0) {
                        *free = x;
                    }
                }
            }
        }
        // one name does not help: all terms with this hole have it already
        index.retain(|_, names| names[1] != 0);
        index.shrink_to_fit();
        index
    }

    /// The hashes of the terms in `nodes` with a hole for `w`, which is the
    /// first of them.
    fn holed(&mut self, w: Web, nodes: &[Node], out: &mut Vec<u64>) {
        out.clear();
        for (k, &n) in nodes.iter().enumerate() {
            let h = if k == 0 {
                mix(HOLE, self.type_of[w as usize] as u64)
            } else {
                self.hash(
                    self.shapes[n as usize],
                    |s, a| if s.stamps[a as usize] == s.stamp { s.trial[a as usize] } else { s.hashes[a as usize] },
                )
            };
            self.trial[n as usize] = h;
            self.stamps[n as usize] = self.stamp;
            if k > 0 {
                out.push(h);
            }
        }
        self.stamp += 1;
    }
}

/// The webs of its type that each web meets somewhere.
fn meetings(p: &Proof, webs: &Webs) -> FastMap<Web, Vec<Web>> {
    let mut meets = FastMap::default();
    let mut meetings: Vec<Vec<Web>> = vec![];
    let mut meetings_of: FastMap<Web, Vec<u32>> = FastMap::default();
    let mut seen: FastSet<Vec<Web>> = FastSet::default();
    let mut all: Vec<(u32, Web)> = vec![];
    for i in 0..p.len() {
        all.clear();
        all.extend(webs.scope(i).iter().map(|&(x, w)| (p.type_of(x), webs.root(w))));
        all.sort_unstable();
        for g in all.chunk_by(|a, b| a.0 == b.0).filter(|g| g.len() > 1) {
            let g: Vec<Web> = g.iter().map(|x| x.1).collect();
            if !seen.contains(&g) {
                for &w in &g {
                    meetings_of.entry(w).or_default().push(meetings.len() as u32);
                }
                meetings.push(g.clone());
                seen.insert(g);
            }
        }
    }
    // A web meets mostly the same others in many of its sets, so one list of
    // them is much shorter.
    for (w, of) in meetings_of {
        let mut met: FastSet<Web> = FastSet::default();
        of.iter().for_each(|&g| met.extend(&meetings[g as usize]));
        met.remove(&w);
        meets.insert(w, met.into_iter().collect());
    }
    meets
}

/// The webs that an INST connects, and in how many lines.
fn moves(p: &Proof, webs: &Webs) -> FastMap<Web, Vec<(Web, u32)>> {
    let mut of_web = FastMap::<Web, Vec<_>>::default();
    let mut moves: FastMap<(Web, Web), u32> = FastMap::default();
    for i in (0..p.len()).filter(|&i| p.rule(i) == Rule::Inst) {
        let j = p.premises(i)[0];
        let pairs = p.pairs(i);
        for &v in webs.free(j) {
            let x = pairs.iter().find(|q| q.0 == v).map_or(v, |q| q.1);
            if let (Some(a), Some(b)) = (webs.web(j, v), webs.web(i, x)) {
                let (a, b) = (webs.root(a), webs.root(b));
                if a != b {
                    *moves.entry((a.min(b), a.max(b))).or_default() += 1;
                }
            }
        }
    }
    let mut moves: Vec<_> = moves.into_iter().collect();
    moves.sort_unstable();
    for ((a, b), n) in moves {
        of_web.entry(a).or_default().push((b, n));
        of_web.entry(b).or_default().push((a, n));
    }
    of_web
}
