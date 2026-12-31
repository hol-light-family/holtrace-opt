//! A discrimination tree: finds the indexed statements of which a given
//! statement is an instance.
//!
//! A statement is read in prefix order as a word of symbols; the index is
//! the tree of these words. A metavariable is an edge that skips a whole
//! subterm: at its first occurrence it takes any closed subterm of its type,
//! later only an equal one. A query follows the edge of its own symbol and
//! all metavariable edges, with backtracking. That can take exponential time
//! in theory, so each query has a budget of steps.
//!
//! Most statements share only the beginning of their word with others. A node
//! that a single statement has reached therefore has no children, but keeps
//! that statement as its *tail*. It gets children when a second one arrives.
//! In large proofs this saves most of the nodes.
//!
//! Statements belong to groups, each with a tree of its own, and have a mask:
//! a query gets only those whose mask has no bit that its own mask lacks.

use super::tools::{Arena, Loose, Slice};
use inspect::util::{FastMap, NONE};
use inspect::{Term, Terms, Tm, Ty};

#[derive(Clone, Copy, PartialEq)]
enum Edge {
    /// first occurrence of a metavariable of this type
    New(Ty),
    /// another occurrence of the n-th metavariable
    Again(u32),
}

#[derive(Clone, Copy)]
struct Node {
    /// The first child. Most nodes have no other.
    symbol: u64,
    /// if `is_tail`: the only statement here, in `Index::tails`
    child: u32,
    is_tail: bool,
    /// more children in `Index::children`?
    more: bool,
    /// metavariable edges and entries, NONE: no list
    edges: u32,
    entries: u32,
}

const EMPTY: Node = Node { symbol: 0, child: NONE, is_tail: false, more: false, edges: NONE, entries: NONE };

/// A statement and how far its word has been read.
#[derive(Clone, Copy)]
struct Tail {
    entry: u32,
    mask: u64,
    /// the subterms that follow, last one first
    todo: Slice,
    /// how many of its variables have occurred
    seen: u32,
}

#[derive(Default)]
pub struct Index {
    nodes: Vec<Node>,
    tails: Vec<Tail>,
    todo: Arena,
    /// variables of all statements, in order of first occurrence
    vars: Arena,
    vars_of: Vec<Slice>,
    /// the root for each group, NONE: no statements
    roots: Vec<u32>,
    /// child for (node, symbol), except first children
    children: FastMap<(u32, u64), u32>,
    edges: Vec<Vec<(Edge, u32)>>,
    /// lists of (mask, statement)
    entries: Vec<Vec<(u64, u32)>>,
}

/// A query and its working memory.
#[derive(Default)]
pub struct Query {
    todo: Vec<Tm>,
    /// (subterm of a tail, subterm of the query) still to compare
    pairs: Vec<(Tm, Tm)>,
    bindings: Vec<Tm>,
    mask: u64,
    pub steps: u64,
    budget: u64,
}

impl Query {
    /// Asks for the statements that `statement` is an instance of.
    pub fn start(&mut self, statement: Tm, mask: u64, budget: u64) {
        self.todo.clear();
        self.todo.push(statement);
        self.bindings.clear();
        (self.mask, self.steps, self.budget) = (mask, 0, budget);
    }
}

/// Entries that are compared by their mask in one step.
const MASKS: u64 = 16;

/// The symbol at the root of a term. For applications and abstractions the
/// parts follow in the word; the other terms are symbols themselves.
fn symbol(t: &Terms, x: Tm) -> u64 {
    match t.term(x) {
        Term::App { .. } => 1,
        Term::Lam { ty, .. } => 2 | (ty as u64) << 2,
        _ => 3 | (x as u64) << 2,
    }
}

fn push_parts(t: &Terms, x: Tm, todo: &mut Vec<Tm>) {
    match t.term(x) {
        Term::App { fun, arg } => todo.extend([arg, fun]),
        Term::Lam { body, .. } => todo.push(body),
        _ => {}
    }
}

impl Index {
    fn new_node(&mut self) -> u32 {
        self.nodes.push(EMPTY);
        self.nodes.len() as u32 - 1
    }

    fn child(&self, node: u32, symbol: u64) -> Option<u32> {
        let n = &self.nodes[node as usize];
        if n.child != NONE && n.symbol == symbol {
            Some(n.child)
        } else if n.more {
            self.children.get(&(node, symbol)).copied()
        } else {
            None
        }
    }

    fn child_or_new(&mut self, node: u32, symbol: u64) -> u32 {
        if let Some(c) = self.child(node, symbol) {
            return c;
        }
        let c = self.new_node();
        let n = &mut self.nodes[node as usize];
        if n.child == NONE {
            (n.symbol, n.child) = (symbol, c);
        } else {
            n.more = true;
            self.children.insert((node, symbol), c);
        }
        c
    }

    /// Adds a statement; its number is that of the statements before it. All
    /// its variables count as metavariables.
    pub fn insert(&mut self, t: &Terms, group: usize, statement: Tm, mask: u64) {
        if self.roots.len() <= group {
            self.roots.resize(group + 1, NONE);
        }
        if self.roots[group] == NONE {
            self.roots[group] = self.new_node();
        }
        let entry = self.vars_of.len() as u32;
        self.vars_of.push(self.vars.add(&variables(t, statement)));
        let mut node = self.roots[group];
        let mut todo = vec![statement];
        let mut seen = 0;
        loop {
            let n = self.nodes[node as usize];
            if n.child == NONE && n.edges == NONE && n.entries == NONE && !todo.is_empty() {
                return self.set_tail(node, Tail { entry, mask, todo: Slice::default(), seen }, &todo);
            }
            if n.is_tail {
                self.push_down(t, node);
            }
            match self.step(t, node, entry, &mut todo, &mut seen) {
                Some(next) => node = next,
                None => return self.end(node, mask, entry),
            }
        }
    }

    /// The variables of a statement in order of first occurrence.
    pub fn vars(&self, entry: u32) -> &[Tm] {
        self.vars.get(self.vars_of[entry as usize])
    }

    fn set_tail(&mut self, node: u32, tail: Tail, todo: &[Tm]) {
        let n = &mut self.nodes[node as usize];
        (n.is_tail, n.child) = (true, self.tails.len() as u32);
        self.tails.push(Tail { todo: self.todo.add(todo), ..tail });
    }

    /// Moves the tail of a node to a new child.
    fn push_down(&mut self, t: &Terms, node: u32) {
        let n = &mut self.nodes[node as usize];
        let at = std::mem::replace(&mut n.child, NONE) as usize;
        n.is_tail = false;
        let mut tail = self.tails[at];
        let mut todo = self.todo.get(tail.todo).to_vec();
        let next = self.step(t, node, tail.entry, &mut todo, &mut tail.seen).expect("a tail has at least one symbol");
        if todo.is_empty() {
            self.end(next, tail.mask, tail.entry);
        } else {
            self.set_tail(next, tail, &todo);
        }
    }

    /// Reads one symbol. None: the word has ended.
    fn step(&mut self, t: &Terms, node: u32, entry: u32, todo: &mut Vec<Tm>, seen: &mut u32) -> Option<u32> {
        let x = todo.pop()?;
        Some(if t.is_var(x) {
            let edge = match self.place(entry, x) {
                j if j < *seen => Edge::Again(j),
                _ => {
                    *seen += 1;
                    Edge::New(t.type_of(x))
                }
            };
            self.edge(node, edge)
        } else {
            push_parts(t, x, todo);
            self.child_or_new(node, symbol(t, x))
        })
    }

    /// Which variable of the statement `x` is.
    fn place(&self, entry: u32, x: Tm) -> u32 {
        self.vars(entry).iter().position(|&v| v == x).expect("all variables are listed") as u32
    }

    fn end(&mut self, node: u32, mask: u64, entry: u32) {
        let at = &mut self.nodes[node as usize].entries;
        if *at == NONE {
            *at = self.entries.len() as u32;
            self.entries.push(vec![]);
        }
        self.entries[*at as usize].push((mask, entry));
    }

    fn edge(&mut self, node: u32, edge: Edge) -> u32 {
        if self.nodes[node as usize].edges == NONE {
            self.nodes[node as usize].edges = self.edges.len() as u32;
            self.edges.push(vec![]);
        }
        let at = self.nodes[node as usize].edges as usize;
        if let Some(e) = self.edges[at].iter().find(|e| e.0 == edge) {
            return e.1;
        }
        let c = self.new_node();
        self.edges[at].push((edge, c));
        c
    }

    /// Calls `found(entry, bindings)` for the statements of the group that the
    /// query is an instance of, until it returns true. `bindings` are the
    /// values of the entry's variables in order of first occurrence. False if
    /// the budget was used up.
    pub fn search(&self, t: &Terms, loose: &Loose, group: usize, q: &mut Query, found: &mut dyn FnMut(u32, &[Tm]) -> bool) -> bool {
        if let Some(&root) = self.roots.get(group).filter(|&&r| r != NONE) {
            self.visit(t, loose, root, q, found);
        }
        q.steps <= q.budget
    }

    /// True: stop.
    fn visit(&self, t: &Terms, loose: &Loose, node: u32, q: &mut Query, found: &mut dyn FnMut(u32, &[Tm]) -> bool) -> bool {
        q.steps += 1;
        if q.steps > q.budget {
            return true;
        }
        let n = &self.nodes[node as usize];
        if n.is_tail {
            return self.compare(t, loose, &self.tails[n.child as usize], q, found);
        }
        let Some(x) = q.todo.pop() else {
            if n.entries == NONE {
                return false;
            }
            return self.entries[n.entries as usize].chunks(MASKS as usize).any(|some| {
                q.steps += 1;
                q.steps > q.budget || some.iter().any(|&(mask, e)| mask & !q.mask == 0 && found(e, &q.bindings))
            });
        };
        let mut stop = false;
        if let Some(c) = self.child(node, symbol(t, x)) {
            let depth = q.todo.len();
            push_parts(t, x, &mut q.todo);
            stop = self.visit(t, loose, c, q, found);
            q.todo.truncate(depth);
        }
        if !stop && n.edges != NONE && loose.is_closed(t, x) {
            for &(edge, c) in &self.edges[n.edges as usize] {
                stop = match edge {
                    Edge::New(ty) if ty == t.type_of(x) => {
                        q.bindings.push(x);
                        let r = self.visit(t, loose, c, q, found);
                        q.bindings.pop();
                        r
                    }
                    Edge::Again(k) if q.bindings[k as usize] == x => self.visit(t, loose, c, q, found),
                    _ => false,
                };
                if stop {
                    break;
                }
            }
        }
        q.todo.push(x);
        stop
    }

    /// Compares the rest of the query with the only statement that is left.
    /// True: stop.
    fn compare(&self, t: &Terms, loose: &Loose, tail: &Tail, q: &mut Query, found: &mut dyn FnMut(u32, &[Tm]) -> bool) -> bool {
        let bound = q.bindings.len();
        q.pairs.clear();
        q.pairs.extend(self.todo.get(tail.todo).iter().copied().zip(q.todo.iter().copied()));
        let mut same = true;
        while let Some((y, x)) = q.pairs.pop() {
            same = if t.is_var(y) {
                match q.bindings.get(self.place(tail.entry, y) as usize) {
                    Some(&b) => b == x,
                    None => {
                        q.bindings.push(x);
                        t.type_of(x) == t.type_of(y) && loose.is_closed(t, x)
                    }
                }
            } else {
                match (t.term(y), t.term(x)) {
                    (Term::App { fun: f, arg: a }, Term::App { fun, arg }) => {
                        q.pairs.extend([(a, arg), (f, fun)]);
                        true
                    }
                    (Term::Lam { ty: v, body: b }, Term::Lam { ty, body }) => {
                        q.pairs.push((b, body));
                        v == ty
                    }
                    _ => x == y,
                }
            };
            if !same {
                break;
            }
            q.steps += 1;
            if q.steps > q.budget {
                return true;
            }
        }
        let stop = same && {
            q.steps += 1;
            q.steps > q.budget || tail.mask & !q.mask == 0 && found(tail.entry, &q.bindings)
        };
        q.bindings.truncate(bound);
        stop
    }
}

fn variables(t: &Terms, statement: Tm) -> Vec<Tm> {
    let mut vars = vec![];
    let mut todo = vec![statement];
    while let Some(x) = todo.pop() {
        if t.is_var(x) {
            if !vars.contains(&x) {
                vars.push(x);
            }
        } else if t.has_vars(x) {
            push_parts(t, x, &mut todo);
        }
    }
    vars
}
