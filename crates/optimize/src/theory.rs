//! What a trace says: its axioms, definitions and named theorems.
//!
//! Two traces say the same if and only if their [`Theory`] values are equal.
//! This is the check that decides whether an output may be written. It
//! trusts the kernel and this file, but no pass, no numbering and not the
//! writer, because the output is read again for it. The other side of the
//! comparison is the pruned input, so it also trusts `trace::prune`. Only
//! `--verify` reads the input as it is.
//!
//! [`theory`] has all axioms and definitions of the trace. [`meaning`] has
//! all axioms, but only the definitions that these and the named theorems
//! mention, directly or through other definitions. The rest only helps in
//! proofs: a theorem means the same with other helpers. The order of these
//! definitions does not matter for the theorems either, but some checkers
//! list them in their order. [`meaning_in_any_order`] sorts them.

use crate::outline::{definitions, Outline, Selection};
use inspect::util::{Bits, FastMap};
use inspect::{Proof, Rule, Term, Thm, Tm, Ty, Type};
use std::cmp::Ordering;

/// Exact statements, in order. Terms and types are nodes that refer to
/// earlier nodes by number. The numbers come from the order of the first
/// visit, so equal statements give equal nodes.
#[derive(PartialEq, Eq, Debug, Default)]
pub struct Theory {
    nodes: Vec<Node>,
    /// axioms, definitions and type definitions in the order of the trace
    definitions: Vec<Definition>,
    /// sorted by name
    theorems: Vec<Theorem>,
}

#[derive(PartialEq, Eq, Debug)]
enum Node {
    TypeVar(String),
    Type(String, Vec<u32>),
    Var(String, u32),
    Const(String, u32),
    App(u32, u32),
    Abs(u32, u32),
    Bound(u32, u32),
    Lam(u32, u32),
}

#[derive(PartialEq, Eq, Debug)]
enum Definition {
    Axiom(u32),
    /// `c = t`
    Constant(u32),
    /// the names, and P w from the theorem |- P w or only P
    Type(String, u32),
}

#[derive(PartialEq, Eq, Debug)]
struct Theorem {
    name: String,
    /// up to alpha-equivalence, as the kernel compares them
    hyps: Vec<u32>,
    concl: u32,
}

/// The theory of a proof with these named theorems.
pub fn theory(p: &Proof, named: &[(Thm, String)]) -> Theory {
    theory_with(p, &definitions(p), named)
}

/// The theory with these axioms and definitions, in this order.
pub fn theory_with(p: &Proof, definitions: &[Thm], named: &[(Thm, String)]) -> Theory {
    let mut b = Builder::new(p);
    b.definitions(definitions, true);
    b.theorems(named);
    b.t
}

/// The same without definitions that only proofs use, and without the
/// elements that show that new types are not empty.
pub fn meaning(p: &Proof, named: &[(Thm, String)]) -> Theory {
    meaning_from(p, named, axioms(p).collect())
}

/// The same with sorted axioms and definitions.
pub fn meaning_in_any_order(p: &Proof, named: &[(Thm, String)]) -> Theory {
    let mut all = mentioned(p, named, axioms(p).collect());
    // axioms, and then constants and types by name
    let name = |i: Thm| match p.rule(i) {
        Rule::Define => p.name_str(p.arg(i, 1)),
        Rule::TypeDef => p.typedef_names(i),
        _ => "",
    };
    all.sort_by(|&a, &b| match name(a).cmp(name(b)) {
        Ordering::Equal => compare(p, p.concl(a), p.concl(b)),
        different => different,
    });
    let mut b = Builder::new(p);
    b.definitions(&all, false);
    b.theorems(named);
    b.t
}

/// Compares what `p` says about these theorems with `said`, the [`meaning`] of
/// one of several traces that were put together in `p`. Returns a difference.
///
/// `p` may have axioms of the other traces, and definitions that only proofs
/// use. But the proofs of these theorems may only need axioms in `said`. They
/// can do without some of them, if another trace proves the same with less.
pub fn difference_for(p: &Proof, named: &[(Thm, String)], said: &Theory) -> Option<String> {
    let allowed = said.axioms();
    let (own, others): (Vec<Thm>, Vec<Thm>) = axioms(p).partition(|&i| allowed.contains(&statement(p, i)));
    let needed = Selection::new(p, &Outline::default(), named.iter().map(|x| x.0)).lines;
    if let Some(&i) = others.iter().find(|&&i| needed.get(i)) {
        return Some(format!("a proof needs the axiom {}", p.show(p.concl(i), 60)));
    }
    meaning_from(p, named, own).difference(said)
}

/// An axiom of `p` that none of these traces has.
pub fn further_axiom(p: &Proof, said: &[Theory]) -> Option<String> {
    let allowed: Vec<Theory> = said.iter().flat_map(Theory::axioms).collect();
    axioms(p).find(|&i| !allowed.contains(&statement(p, i))).map(|i| p.show(p.concl(i), 60))
}

fn axioms(p: &Proof) -> impl Iterator<Item = Thm> + '_ {
    (0..p.len()).filter(|&i| p.rule(i) == Rule::Axiom)
}

fn meaning_from(p: &Proof, named: &[(Thm, String)], axioms: Vec<Thm>) -> Theory {
    let mut b = Builder::new(p);
    b.definitions(&mentioned(p, named, axioms), false);
    b.theorems(named);
    b.t
}

/// These axioms, and the definitions that they and these theorems mention,
/// directly or through other definitions, in the order of the proof.
pub fn mentioned(p: &Proof, named: &[(Thm, String)], axioms: Vec<Thm>) -> Vec<Thm> {
    let mut m = Mentions {
        p,
        found: Bits::new(p.len() as usize),
        todo: vec![],
        terms: Bits::new(p.term_count()),
        types: Bits::new(p.type_count()),
    };
    axioms.into_iter().for_each(|i| m.definition(i));
    for (i, _) in named {
        p.hyps(p.hyps_id(*i)).iter().for_each(|&h| m.term(h));
        m.term(p.concl(*i));
    }
    while let Some(i) = m.todo.pop() {
        p.term_args(i).iter().for_each(|&t| m.term(t));
        p.type_args(i).iter().for_each(|&y| m.ty(y));
    }
    m.found.iter().collect()
}

struct Mentions<'a> {
    p: &'a Proof,
    found: Bits,
    todo: Vec<Thm>,
    terms: Bits,
    types: Bits,
}

impl Mentions<'_> {
    fn definition(&mut self, i: Thm) {
        if self.found.add(i) {
            self.todo.push(i);
        }
    }
    fn ty(&mut self, y: Ty) {
        if !self.types.add(y) {
            return;
        }
        if let Type::App(n, args) = self.p.ty(y) {
            self.p.type_definition_of(n).into_iter().for_each(|d| self.definition(d));
            args.iter().for_each(|&a| self.ty(a));
        }
    }
    fn term(&mut self, t: Tm) {
        if !self.terms.add(t) {
            return;
        }
        self.ty(self.p.type_of(t));
        match self.p.term(t) {
            Term::Const { name, .. } => self.p.definition_of(name).into_iter().for_each(|d| self.definition(d)),
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                self.term(a);
                self.term(b);
            }
            Term::Lam { body, .. } => self.term(body),
            Term::Var { .. } | Term::Bound { .. } => {}
        }
    }
}

/// The statement of one theorem.
pub fn statement(p: &Proof, i: Thm) -> Theory {
    let mut b = Builder::new(p);
    b.theorem(i, "");
    b.t
}

impl Theory {
    /// The axioms, each as [`statement`] gives it for the axiom as a theorem.
    fn axioms(&self) -> Vec<Theory> {
        let axiom = |d: &Definition| if let &Definition::Axiom(n) = d { Some(self.alone(n)) } else { None };
        self.definitions.iter().filter_map(axiom).collect()
    }
    /// The term at this node as a statement, with numbers of its own.
    fn alone(&self, n: u32) -> Theory {
        let (mut t, mut done) = (Theory::default(), FastMap::default());
        let concl = self.copy(n, &mut t, &mut done);
        t.theorems.push(Theorem { name: String::new(), hyps: vec![], concl });
        t
    }
    /// Visits the nodes in the same order as [`Builder`].
    fn copy(&self, n: u32, to: &mut Theory, done: &mut FastMap<u32, u32>) -> u32 {
        if let Some(&k) = done.get(&n) {
            return k;
        }
        let mut below = |k: &u32| self.copy(*k, to, done);
        let node = match &self.nodes[n as usize] {
            Node::TypeVar(s) => Node::TypeVar(s.clone()),
            Node::Type(s, args) => Node::Type(s.clone(), args.iter().map(&mut below).collect()),
            Node::Var(s, y) => Node::Var(s.clone(), below(y)),
            Node::Const(s, y) => Node::Const(s.clone(), below(y)),
            Node::App(f, x) => Node::App(below(f), below(x)),
            Node::Abs(v, b) => Node::Abs(below(v), below(b)),
            Node::Bound(i, y) => Node::Bound(*i, below(y)),
            Node::Lam(y, b) => Node::Lam(below(y), below(b)),
        };
        to.nodes.push(node);
        done.insert(n, to.nodes.len() as u32 - 1);
        to.nodes.len() as u32 - 1
    }
    /// Says where two theories differ first.
    pub fn difference(&self, other: &Theory) -> Option<String> {
        if self == other {
            return None;
        }
        let count = |t: &Theory| (t.definitions.len(), t.theorems.len());
        if count(self) != count(other) {
            return Some(format!("{:?} definitions and theorems against {:?}", count(self), count(other)));
        }
        let names = self.theorems.iter().zip(&other.theorems);
        let differs = names.clone().find(|(a, b)| a != b).map(|(a, _)| format!("theorem {}", a.name));
        Some(differs.unwrap_or("a definition or statement differs".into()))
    }
}

struct Builder<'a> {
    p: &'a Proof,
    t: Theory,
    types: FastMap<Ty, u32>,
    terms: FastMap<Tm, u32>,
}

impl<'a> Builder<'a> {
    fn new(p: &'a Proof) -> Self {
        Builder { p, t: Theory::default(), types: FastMap::default(), terms: FastMap::default() }
    }
    fn definitions(&mut self, definitions: &[Thm], with_elements: bool) {
        let p = self.p;
        for &i in definitions {
            let d = match p.rule(i) {
                Rule::Axiom => Definition::Axiom(self.term(p.concl(i))),
                Rule::Define => Definition::Constant(self.term(p.concl(i))),
                Rule::TypeDef if with_elements => Definition::Type(p.typedef_names(i).into(), self.term(p.concl(p.premises(i)[0]))),
                Rule::TypeDef => Definition::Type(p.typedef_names(i).into(), self.term(p.arg(i, 1))),
                _ => unreachable!("not a definition"),
            };
            self.t.definitions.push(d);
        }
    }
    fn theorems(&mut self, named: &[(Thm, String)]) {
        let mut named: Vec<_> = named.iter().collect();
        named.sort_by(|a, b| a.1.cmp(&b.1));
        for (i, name) in named {
            self.theorem(*i, name);
        }
    }
    fn theorem(&mut self, i: Thm, name: &str) {
        let p = self.p;
        let mut hyps = p.hyps(p.hyps_id(i)).to_vec();
        hyps.sort_by(|&a, &b| compare(p, a, b));
        let hyps = hyps.into_iter().map(|h| self.term(h)).collect();
        let concl = self.term(p.concl(i));
        self.t.theorems.push(Theorem { name: name.into(), hyps, concl });
    }
    fn node(&mut self, n: Node) -> u32 {
        self.t.nodes.push(n);
        self.t.nodes.len() as u32 - 1
    }
    fn ty(&mut self, y: Ty) -> u32 {
        if let Some(&n) = self.types.get(&y) {
            return n;
        }
        let n = match self.p.ty(y) {
            Type::Var(n) => Node::TypeVar(self.p.name_str(n).into()),
            Type::App(n, args) => {
                let args = args.iter().map(|&a| self.ty(a)).collect();
                Node::Type(self.p.name_str(n).into(), args)
            }
        };
        let n = self.node(n);
        self.types.insert(y, n);
        n
    }
    fn term(&mut self, t: Tm) -> u32 {
        if let Some(&n) = self.terms.get(&t) {
            return n;
        }
        let n = match self.p.term(t) {
            Term::Var { name, ty } => Node::Var(self.p.name_str(name).into(), self.ty(ty)),
            Term::Const { name, ty } => Node::Const(self.p.name_str(name).into(), self.ty(ty)),
            Term::App { fun, arg } => Node::App(self.term(fun), self.term(arg)),
            Term::Abs { var, body } => Node::Abs(self.term(var), self.term(body)),
            Term::Bound { index, ty } => Node::Bound(index, self.ty(ty)),
            Term::Lam { ty, body } => Node::Lam(self.ty(ty), self.term(body)),
        };
        let n = self.node(n);
        self.terms.insert(t, n);
        n
    }
}

/// An order on terms that does not depend on their ids.
fn compare(p: &Proof, a: Tm, b: Tm) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let atom = |name, ty| (p.name_str(name).to_owned(), p.show_type(ty));
    match (p.term(a), p.term(b)) {
        (Term::Var { name: m, ty: s }, Term::Var { name: n, ty: t }) | (Term::Const { name: m, ty: s }, Term::Const { name: n, ty: t }) => {
            atom(m, s).cmp(&atom(n, t))
        }
        (Term::App { fun: f, arg: x }, Term::App { fun: g, arg: y }) => compare(p, f, g).then_with(|| compare(p, x, y)),
        (Term::Bound { index: i, ty: s }, Term::Bound { index: j, ty: t }) => i.cmp(&j).then_with(|| p.show_type(s).cmp(&p.show_type(t))),
        (Term::Lam { ty: s, body: b }, Term::Lam { ty: t, body: c }) => p.show_type(s).cmp(&p.show_type(t)).then_with(|| compare(p, b, c)),
        (x, y) => kind(x).cmp(&kind(y)),
    }
}

fn kind(t: Term) -> u8 {
    match t {
        Term::Var { .. } => 0,
        Term::Const { .. } => 1,
        Term::App { .. } => 2,
        Term::Abs { .. } => 3,
        Term::Bound { .. } => 4,
        Term::Lam { .. } => 5,
    }
}
