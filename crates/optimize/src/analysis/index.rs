//! Finds theorems by their statements.
//!
//! [`Index`] answers "of which statements is this term an instance?" for
//! many statements at once, and [`Matcher`] says how: with which terms for
//! the free variables, and which types for the type variables.

use crate::rebuild::Rebuild;
use inspect::util::{FastMap, NONE};
use inspect::{Result, Term, Terms, Thm, Tm, Ty};

/// How a statement becomes another one: first the types, then the terms.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Instance {
    pub types: Vec<(Ty, Ty)>,
    /// variables with their old types, and nameless terms
    pub terms: Vec<(Tm, Tm)>,
}

impl Instance {
    /// Does it replace anything? `INST_TYPE` and `INST` are both optional.
    pub fn steps(&self) -> u32 {
        self.types.iter().any(|p| p.0 != p.1) as u32 + self.terms.iter().any(|p| p.0 != p.1) as u32
    }

    /// Applies it to a theorem. The result can differ from what was matched
    /// if two variables with the same name get the same type.
    pub fn apply(&self, r: &mut Rebuild, th: Thm) -> Result<Thm> {
        let th = r.inst_type(th, &self.types)?;
        let mut pairs = Vec::with_capacity(self.terms.len());
        for &(v, t) in &self.terms {
            pairs.push((r.p.subst_types_nameless(&self.types, v), r.p.named(t)));
        }
        r.inst(th, &pairs)
    }
}

/// Matches nameless terms against patterns, whose variables and type
/// variables stand for any terms and types. The first-order way: `f x` with
/// a variable `f` only matches an application.
///
/// Several threads can use one matcher.
#[derive(Default)]
pub struct Matcher {
    /// the number of binders that each term needs around it, at most 254
    binders: Vec<u8>,
}

impl Matcher {
    /// For all terms that there are now.
    pub fn new(k: &Terms) -> Self {
        let mut m = Matcher::default();
        m.learn(k);
        m
    }

    /// Looks at the terms that are new since the last time.
    pub fn learn(&mut self, k: &Terms) {
        for t in self.binders.len()..k.term_count() {
            // the parts of a term have smaller numbers
            let n = match k.term(t as Tm) {
                Term::Bound { index, .. } => index.min(253) as u8 + 1,
                Term::Lam { body, .. } => self.binders[body as usize].saturating_sub(1),
                Term::App { fun, arg } => self.binders[fun as usize].max(self.binders[arg as usize]),
                _ => 0,
            };
            self.binders.push(n);
        }
    }

    /// The matcher must know both terms. The pattern is walked as a tree, so
    /// it should be small.
    pub fn instance(&self, k: &Terms, pattern: Tm, t: Tm) -> Option<Instance> {
        let mut m = Matching { binders: &self.binders, found: Instance::default() };
        m.go(k, pattern, t).then_some(m.found)
    }
}

struct Matching<'a> {
    binders: &'a [u8],
    found: Instance,
}

impl Matching<'_> {
    fn go(&mut self, k: &Terms, pattern: Tm, t: Tm) -> bool {
        if !k.has_vars(pattern) && !k.has_type_vars(pattern) {
            return pattern == t;
        }
        match (k.term(pattern), k.term(t)) {
            (Term::Var { ty, .. }, _) => match self.found.terms.iter().find(|x| x.0 == pattern) {
                Some(x) => x.1 == t,
                None => {
                    self.found.terms.push((pattern, t));
                    // INST cannot put a bound variable below its binder
                    self.binders[t as usize] == 0 && k.type_match(ty, k.type_of(t), &mut self.found.types)
                }
            },
            (Term::Const { name, ty }, Term::Const { name: n, ty: y }) => name == n && k.type_match(ty, y, &mut self.found.types),
            (Term::App { fun, arg }, Term::App { fun: f, arg: x }) => self.go(k, fun, f) && self.go(k, arg, x),
            (Term::Lam { ty, body }, Term::Lam { ty: y, body: b }) => k.type_match(ty, y, &mut self.found.types) && self.go(k, body, b),
            // the binder has compared the types
            (Term::Bound { index, .. }, Term::Bound { index: i, .. }) => index == i,
            _ => false,
        }
    }
}

/// A discrimination tree: the patterns are read as words, outermost symbol
/// first, and patterns with a common beginning share a path. All variables
/// are the same symbol, and types are ignored, so what it finds must still be
/// matched. A path ends where only one word is left.
pub struct Index {
    nodes: Vec<Node>,
    /// children that are not in the node itself, by node and symbol
    more: FastMap<(u32, u32), u32>,
    leaves: Vec<Leaf>,
}

/// Steps for many searches.
///
/// In proofs from mathematical libraries very many statements match, and if
/// all searches do what they may, a large proof takes hours. So all together
/// get `average` steps for each. Searches that run at the same time get the
/// same number, so that the number of threads does not matter.
pub struct Budget {
    average: usize,
    /// steps that the searches so far have left over
    saved: usize,
}

impl Budget {
    pub fn new(average: usize) -> Self {
        Budget { average, saved: average.saturating_mul(FREE) }
    }
    /// The steps for each of `n` searches, but at most `most`.
    pub fn each(&mut self, n: usize, most: usize) -> usize {
        self.saved = self.saved.saturating_add(self.average.saturating_mul(n));
        most.min(self.saved / n.max(1))
    }
    pub fn spend(&mut self, steps: usize) {
        self.saved = self.saved.saturating_sub(steps);
    }
}

/// So many searches need not care for the average, so that small proofs feel
/// no limit.
const FREE: usize = 100_000;
/// what it costs to look at a theorem that is found, in steps
const LOOK: usize = 10;

/// Most nodes have one child, and a look into the node is much cheaper than
/// one into a large hash table.
#[derive(Clone, Copy)]
struct Node {
    /// NONE for inner nodes
    leaf: u32,
    /// the child for a variable, or NONE
    variable: u32,
    /// another child and its symbol, or NONE
    symbol: u32,
    child: u32,
    has_more: bool,
}

const EMPTY: Node = Node { leaf: NONE, variable: NONE, symbol: NONE, child: NONE, has_more: false };

/// Patterns that differ only in variables and types.
#[derive(Clone, Copy)]
struct Leaf {
    /// the oldest one
    pattern: Tm,
    thms: [Thm; LEAF],
}

/// More theorems with the same word are not worth looking at.
const LEAF: usize = 4;

const VARIABLE: u32 = 6;

fn symbol(k: &Terms, t: Tm) -> u32 {
    match k.term(t) {
        Term::App { .. } => 0,
        Term::Lam { .. } | Term::Abs { .. } => 2,
        Term::Var { .. } => VARIABLE,
        Term::Const { name, .. } => 4 * name + 1,
        Term::Bound { index, .. } => 4 * index + 3,
    }
}

/// Reads one symbol of the word: replaces the term on top by its parts.
fn step(k: &Terms, todo: &mut Vec<Tm>) {
    match todo.pop().map(|t| k.term(t)) {
        Some(Term::App { fun, arg }) => todo.extend([arg, fun]),
        Some(Term::Lam { body, .. }) => todo.push(body),
        _ => {}
    }
}

impl Default for Index {
    fn default() -> Self {
        Index { nodes: vec![EMPTY], more: FastMap::default(), leaves: vec![] }
    }
}

impl Index {
    fn child(&self, node: u32, symbol: u32) -> Option<u32> {
        let n = &self.nodes[node as usize];
        if symbol == VARIABLE {
            (n.variable != NONE).then_some(n.variable)
        } else if n.symbol == symbol {
            Some(n.child)
        } else if n.has_more {
            self.more.get(&(node, symbol)).copied()
        } else {
            None
        }
    }

    /// A new node, with a leaf or NONE, below another one.
    fn add_child(&mut self, node: u32, symbol: u32, leaf: u32) -> u32 {
        let new = self.nodes.len() as u32;
        self.nodes.push(Node { leaf, ..EMPTY });
        let n = &mut self.nodes[node as usize];
        if symbol == VARIABLE {
            n.variable = new;
        } else if n.symbol == NONE {
            (n.symbol, n.child) = (symbol, new);
        } else {
            n.has_more = true;
            self.more.insert((node, symbol), new);
        }
        new
    }

    /// Adds a theorem with a nameless statement.
    pub fn insert(&mut self, k: &Terms, pattern: Tm, th: Thm) {
        let mut todo = vec![pattern];
        let (mut node, mut depth) = (0, 0);
        while self.nodes[node as usize].leaf == NONE {
            let Some(&t) = todo.last() else { unreachable!("a word ends at a leaf") };
            let symbol = symbol(k, t);
            match self.child(node, symbol) {
                Some(next) => node = next,
                None => {
                    self.add_leaf(node, symbol, pattern, th);
                    return;
                }
            }
            step(k, &mut todo);
            depth += 1;
        }
        // read on together with the pattern that is here already
        let leaf = self.nodes[node as usize].leaf;
        let old = self.leaves[leaf as usize];
        let mut other = vec![old.pattern];
        (0..depth).for_each(|_| step(k, &mut other));
        self.nodes[node as usize].leaf = NONE;
        loop {
            let (Some(&a), Some(&b)) = (other.last(), todo.last()) else {
                // no word is the beginning of another one, so both are at the end
                self.nodes[node as usize].leaf = leaf;
                if let Some(free) = self.leaves[leaf as usize].thms.iter_mut().find(|t| **t == NONE) {
                    *free = th;
                }
                return;
            };
            let (a, b) = (symbol(k, a), symbol(k, b));
            if a != b {
                self.add_child(node, a, leaf);
                self.add_leaf(node, b, pattern, th);
                return;
            }
            node = self.add_child(node, a, NONE);
            step(k, &mut other);
            step(k, &mut todo);
        }
    }

    fn add_leaf(&mut self, node: u32, symbol: u32, pattern: Tm, th: Thm) {
        self.add_child(node, symbol, self.leaves.len() as u32);
        let mut thms = [NONE; LEAF];
        thms[0] = th;
        self.leaves.push(Leaf { pattern, thms });
    }

    /// Calls `found` with theorems of which the nameless term `t` may be an
    /// instance, special ones first, until it returns true or `budget` nodes
    /// are visited. Returns the steps that this took.
    pub fn search(&self, k: &Terms, t: Tm, budget: usize, found: &mut dyn FnMut(Thm) -> bool) -> usize {
        let mut s = Search { index: self, k, budget, looks: 0, found };
        s.go(0, &mut vec![t]);
        budget - s.budget + LOOK * s.looks
    }
}

struct Search<'a> {
    index: &'a Index,
    k: &'a Terms,
    budget: usize,
    /// calls of `found`
    looks: usize,
    found: &'a mut dyn FnMut(Thm) -> bool,
}

impl Search<'_> {
    /// True if the search is over. `todo` is the same again if not.
    fn go(&mut self, node: u32, todo: &mut Vec<Tm>) -> bool {
        if self.budget == 0 {
            return true;
        }
        self.budget -= 1;
        let leaf = self.index.nodes[node as usize].leaf;
        if leaf != NONE {
            let thms = self.index.leaves[leaf as usize].thms;
            return thms.into_iter().take_while(|&t| t != NONE).any(|t| {
                self.looks += 1;
                (self.found)(t)
            });
        }
        let Some(&t) = todo.last() else { return false };
        let s = symbol(self.k, t);
        if s != VARIABLE {
            if let Some(next) = self.index.child(node, s) {
                let rest = todo.len() - 1;
                step(self.k, todo);
                if self.go(next, todo) {
                    return true;
                }
                todo.truncate(rest);
                todo.push(t);
            }
        }
        if let Some(next) = self.index.child(node, VARIABLE) {
            todo.pop();
            if self.go(next, todo) {
                return true;
            }
            todo.push(t);
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::random_proof;
    use inspect::Proof;

    fn word(k: &Terms, t: Tm) -> Vec<u32> {
        let (mut word, mut todo) = (vec![], vec![t]);
        while let Some(&t) = todo.last() {
            word.push(symbol(k, t));
            step(k, &mut todo);
        }
        word
    }

    /// The index finds what trying all patterns finds, unless a leaf is full.
    #[test]
    fn finds_every_instance() {
        let mut matches = 0;
        for seed in 0..60 {
            let (mut p, _) = random_proof(seed, 150);
            let mut patterns: Vec<Tm> = (0..p.len()).map(|i| p.sequent(i).1).collect();
            patterns.sort();
            patterns.dedup();
            let mut index = Index::default();
            for (i, &c) in patterns.iter().enumerate() {
                index.insert(&p, c, i as Thm);
            }
            let words: Vec<_> = patterns.iter().map(|&c| word(&p, c)).collect();
            let m = Matcher::new(&p);
            for &t in &patterns {
                let mut found = vec![];
                index.search(&p, t, usize::MAX, &mut |i| {
                    found.push(i as usize);
                    false
                });
                for (i, &c) in patterns.iter().enumerate() {
                    if m.instance(&p, c, t).is_some() {
                        matches += 1;
                        let older = words[..i].iter().filter(|&w| *w == words[i]).count();
                        assert!(found.contains(&i) || older >= LEAF, "seed {seed}");
                    }
                }
            }
        }
        assert!(matches > 5000, "{matches}");
    }

    fn vars(p: &mut Proof) -> (Ty, Tm, Tm) {
        let (a, x, y) = (p.name("A"), p.name("x"), p.name("y"));
        let a = p.type_var(a);
        (a, p.var(x, a), p.var(y, a))
    }

    #[test]
    fn instances_apply() {
        // |- x = x at type A, for |- p = p at type bool
        let mut p = Proof::new();
        let (_, x, _) = vars(&mut p);
        let n = p.name("p");
        let q = p.var(n, p.bool_ty);
        let general = p.refl(x).unwrap();
        let special = p.refl(q).unwrap();
        let (c, d) = (p.sequent(general).1, p.sequent(special).1);
        let i = Matcher::new(&p).instance(&p, c, d).unwrap();
        assert_eq!(i.steps(), 2);
        let mut r = Rebuild::new(&mut p);
        let th = i.apply(&mut r, general).unwrap();
        assert_eq!(p.concl(th), p.concl(special));
        assert!(Matcher::new(&p).instance(&p, d, c).is_none());
    }

    #[test]
    fn bound_variables_do_not_escape() {
        // \x. y does not match \x. x
        let mut p = Proof::new();
        let (_, x, y) = vars(&mut p);
        let (constant, identity) = (p.abs(x, y), p.abs(x, x));
        let (c, i) = (p.alpha(constant), p.alpha(identity));
        assert!(Matcher::new(&p).instance(&p, c, i).is_none());
        assert!(Matcher::new(&p).instance(&p, c, c).is_some());
    }
}
