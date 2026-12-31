//! The inferences of a proof in the order in which they are written, with
//! their terms in the order in which they first occur.
//!
//! To find a good order, [`layout`](super::layout) goes through a proof many
//! times. In a large proof, what one inference mentions is all over the
//! memory, and each look is a cache miss. Here it is close together, and
//! terms that are in no line are left out: the statements of most theorems.

use super::write::{walk, Numbers, Source};
use crate::outline::Outline;
use inspect::util::{FastMap, NONE};
use inspect::{Proof, Rule, Term, Thm, Tm, Ty};

pub struct Lines<'a> {
    p: &'a Proof,
    /// the inferences by their numbers in the proof
    pub order: &'a [Thm],
    rules: Vec<Rule>,
    /// arguments of line i: `args[ends[i]..ends[i + 1]]`
    args: Vec<u32>,
    ends: Vec<usize>,
    nodes: Vec<Node>,
    /// the terms by their numbers in the proof
    pub terms: Vec<Tm>,
    /// for each definition its line
    definitions: FastMap<Thm, Thm>,
    named: Vec<(Thm, String)>,
    walk: u64,
}

#[derive(Clone, Copy)]
struct Node {
    kind: Kind,
    ty: Ty,
    /// parts, or the name
    a: u32,
    b: u32,
}

#[derive(Clone, Copy)]
enum Kind {
    Var,
    Const,
    App,
    Abs,
}

impl<'a> Lines<'a> {
    /// `order` has premises before their use, and all named theorems.
    pub fn new(p: &'a Proof, o: &Outline, order: &'a [Thm]) -> Self {
        let mut l = Lines {
            p,
            order,
            rules: Vec::with_capacity(order.len()),
            args: vec![],
            ends: Vec::with_capacity(order.len() + 1),
            nodes: vec![],
            terms: vec![],
            definitions: FastMap::default(),
            named: vec![],
            walk: 0,
        };
        l.ends.push(0);
        let mut places = Places { terms: vec![NONE; p.term_count()], lines: vec![NONE; p.len() as usize] };
        for (k, &i) in order.iter().enumerate() {
            l.line(&mut places, o, i);
            places.lines[i as usize] = k as Thm;
        }
        l.named = o.named.iter().map(|(i, s)| (places.lines[*i as usize], s.clone())).collect();
        l
    }

    fn line(&mut self, places: &mut Places, o: &Outline, i: Thm) {
        let p = self.p;
        let (rule, args) = (p.rule(i), p.args(i));
        // so the terms come in the order in which `Emitter` writes them
        rule.terms(args).iter().for_each(|&t| self.term(places, t));
        let start = self.args.len();
        self.args.extend_from_slice(args);
        let line = &mut self.args[start..];
        let premise = |i: Thm| places.lines[i as usize];
        let term = |t: Tm| places.terms[t as usize];
        match (rule, &mut line[..]) {
            (Rule::Abs, [v, th]) => (*v, *th) = (term(*v), premise(*th)),
            (Rule::TypeDef, [_, t, th, _]) => (*t, *th) = (term(*t), premise(o.premises(p, i)[0])),
            (Rule::Define, [t, _]) => *t = term(*t),
            (Rule::Refl | Rule::Assume | Rule::Beta | Rule::Axiom, args) => args.iter_mut().for_each(|t| *t = term(*t)),
            (Rule::EqMp | Rule::Trans | Rule::Comb | Rule::Deduct | Rule::TypeDefRep, args) => {
                args.iter_mut().for_each(|th| *th = premise(*th))
            }
            (Rule::Inst, [th, rest @ ..]) => {
                *th = premise(*th);
                rest.iter_mut().for_each(|t| *t = term(*t));
            }
            (Rule::InstType, [th, ..]) => *th = premise(*th),
            (Rule::Given, [_, rest @ ..]) => rest.iter_mut().for_each(|t| *t = term(*t)),
            _ => unreachable!("the kernel has checked the number of arguments"),
        }
        self.ends.push(self.args.len());
        self.rules.push(rule);
        if rule.is_definition() {
            self.definitions.insert(i, self.rules.len() as Thm - 1);
        }
        self.walk += walk(p, i);
    }

    fn term(&mut self, places: &mut Places, t: Tm) {
        if places.terms[t as usize] != NONE {
            return;
        }
        let (kind, a, b) = match self.p.term(t) {
            Term::Var { name, .. } => (Kind::Var, name, 0),
            Term::Const { name, .. } => (Kind::Const, name, 0),
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                self.term(places, a);
                self.term(places, b);
                let kind = if matches!(self.p.term(t), Term::App { .. }) { Kind::App } else { Kind::Abs };
                (kind, places.terms[a as usize], places.terms[b as usize])
            }
            Term::Bound { .. } | Term::Lam { .. } => unreachable!("the kernel only takes named terms"),
        };
        places.terms[t as usize] = self.terms.len() as Tm;
        self.terms.push(t);
        self.nodes.push(Node { kind, ty: self.p.type_of(t), a, b });
    }

    /// The same numbers for the records of the proof.
    pub fn numbers(&self, here: Numbers) -> Numbers {
        let mut all = Numbers {
            terms: vec![NONE; self.p.term_count()],
            first: if here.first.is_empty() { vec![] } else { vec![NONE; self.p.term_count()] },
            thms: vec![NONE; self.p.len() as usize],
            typedefs: here.typedefs.iter().map(|(&i, &n)| (self.order[i as usize], n)).collect(),
            types: here.types,
            ..here
        };
        for (k, &t) in self.terms.iter().enumerate() {
            all.terms[t as usize] = here.terms[k];
            if let Some(&n) = here.first.get(k) {
                all.first[t as usize] = n;
            }
        }
        for (k, &i) in self.order.iter().enumerate() {
            all.thms[i as usize] = here.thms[k];
        }
        all
    }

    /// See [`Size::walk`](super::write::Size::walk), for all lines together.
    pub fn total_walk(&self) -> u64 {
        self.walk
    }
}

/// The lines and terms here for those of the proof, or NONE.
struct Places {
    terms: Vec<Tm>,
    lines: Vec<Thm>,
}

impl Source for &Lines<'_> {
    #[inline]
    fn proof(&self) -> &Proof {
        self.p
    }
    fn line_count(&self) -> usize {
        self.rules.len()
    }
    fn term_count(&self) -> usize {
        self.nodes.len()
    }
    #[inline]
    fn term(&self, t: Tm) -> Term {
        let Node { kind, ty, a, b } = self.nodes[t as usize];
        match kind {
            Kind::Var => Term::Var { name: a, ty },
            Kind::Const => Term::Const { name: a, ty },
            Kind::App => Term::App { fun: a, arg: b },
            Kind::Abs => Term::Abs { var: a, body: b },
        }
    }
    #[inline]
    fn type_of(&self, t: Tm) -> Ty {
        self.nodes[t as usize].ty
    }
    #[inline]
    fn rule(&self, i: Thm) -> Rule {
        self.rules[i as usize]
    }
    #[inline]
    fn args(&self, i: Thm) -> &[u32] {
        &self.args[self.ends[i as usize]..self.ends[i as usize + 1]]
    }
    #[inline]
    fn premises(&self, i: Thm) -> &[Thm] {
        self.rule(i).premises(self.args(i))
    }
    fn definition(&self, i: Thm) -> Option<Thm> {
        self.definitions.get(&i).copied()
    }
    fn original(&self, i: Thm) -> Thm {
        self.order[i as usize]
    }
    fn original_term(&self, t: Tm) -> Tm {
        self.terms[t as usize]
    }
    fn named(&self) -> &[(Thm, String)] {
        &self.named
    }
    /// Asked once for each way to write the lines, so it is only counted once,
    /// see [`Lines::total_walk`].
    fn walk(&self, _: Thm) -> u64 {
        0
    }
}
