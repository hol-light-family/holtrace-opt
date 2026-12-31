//! All known ways to derive each sequent, as a graph with "and" and "or".

use crate::merge;
use crate::outline::{Copier, Outline};
use inspect::util::{FastMap, NONE};
use inspect::{Hyps, Proof, Result, Rule, Term, Thm, Tm, Ty, Type};

/// A sequent. Definitions and axioms have a node each, which nothing else
/// can prove, because they stay in any case.
pub type Node = u32;
pub type StepId = u32;

pub struct Sequent {
    /// a theorem that states it
    pub thm: Thm,
    pub hyps: Hyps,
    /// nameless
    pub concl: Tm,
    /// the node of the last definition that it mentions, or NONE. For a
    /// definition: the definition before it.
    pub after: Node,
    /// the newest of its derivations; `Step::next` leads to the others
    pub steps: StepId,
}

/// One inference that derives a node from other nodes.
#[derive(Clone, Copy)]
pub struct Step {
    /// None: the premise has the same conclusion and fewer hypotheses
    pub rule: Option<Rule>,
    /// an inference by this rule that has the terms or types of the step;
    /// NONE if the premises say everything
    pub thm: Thm,
    /// for an instance that nobody has proved yet: its terms, see
    /// [`Graph::terms_of`]. Else NONE.
    pub terms: u32,
    /// NONE where there is no premise
    pub premises: [Node; 2],
    pub next: StepId,
}

impl Step {
    pub fn premises(&self) -> impl Iterator<Item = Node> {
        self.premises.into_iter().take_while(|&a| a != NONE)
    }
    pub fn cost(&self) -> u32 {
        self.rule.is_some() as u32
    }
}

pub struct Graph {
    pub nodes: Vec<Sequent>,
    pub steps: Vec<Step>,
    /// the node of every theorem
    pub node_of: Vec<Node>,
    /// what has to be proved
    pub roots: Vec<Node>,
    by_sequent: FastMap<(Hyps, Tm), Node>,
    last_definition: Node,
    age: Age,
    /// the pairs of new instances
    pairs: Vec<Vec<(Tm, Tm)>>,
}

impl Graph {
    /// The graph of a compact proof: the first `p.len()` theorems. The
    /// second value is the step with which the proof derives each node.
    pub fn new(p: &mut Proof, o: &Outline) -> (Graph, Vec<StepId>) {
        let mut g = Graph {
            nodes: vec![],
            steps: vec![],
            node_of: vec![],
            roots: vec![],
            by_sequent: FastMap::default(),
            last_definition: NONE,
            age: Age::default(),
            pairs: vec![],
        };
        let mut chosen = vec![];
        for i in 0..p.len() {
            let premises: Vec<Thm> = o.premises(p, i).to_vec();
            g.add_thm(p, i, &premises);
            if chosen.len() < g.nodes.len() {
                chosen.push(g.steps.len() as StepId - 1);
            }
        }
        g.roots =
            (0..p.len()).filter(|&i| p.rule(i).is_definition()).chain(o.named.iter().map(|x| x.0)).map(|i| g.node_of[i as usize]).collect();
        (g, chosen)
    }

    /// Adds the inferences of another proof. Those that need definitions
    /// which `p` does not have are left out.
    pub fn add_source(&mut self, p: &mut Proof, other: &Proof, o: &Outline) -> Result<()> {
        let mut c = Copier::into(other, std::mem::take(p));
        for i in 0..other.len() {
            if other.premises(i).iter().any(|&j| c.thms[j as usize] == NONE) {
                continue;
            }
            if other.rule(i).is_definition() {
                if let Ok(Some(j)) = merge::same_definition(&mut c, other, i) {
                    c.thms[i as usize] = j;
                }
                continue;
            }
            // a term with an unknown constant is an error
            if let Ok(j) = c.thm(i, o) {
                let premises = c.to.premises(j).to_vec();
                self.add_thm(&mut c.to, j, &premises);
            }
        }
        *p = c.to;
        Ok(())
    }

    /// Adds the newest theorem of `p` as a way to derive its sequent.
    fn add_thm(&mut self, p: &mut Proof, i: Thm, premises: &[Thm]) {
        debug_assert_eq!(self.node_of.len(), i as usize);
        let node = self.node_for(p, i);
        self.node_of.push(node);
        let mut from = [NONE; 2];
        for (x, &j) in from.iter_mut().zip(premises) {
            *x = self.node_of[j as usize];
        }
        self.add_step(p, node, Some(p.rule(i)), i, from);
    }

    fn node_for(&mut self, p: &mut Proof, i: Thm) -> Node {
        let new = self.nodes.len() as Node;
        let sequent = p.sequent(i);
        let definition = p.rule(i).is_definition();
        let node = *self.by_sequent.entry(sequent).or_insert(new);
        if node < new && !definition {
            return node;
        }
        let (hyps, concl) = sequent;
        let after = if definition { std::mem::replace(&mut self.last_definition, new) } else { self.last_mentioned(p, hyps, concl) };
        self.nodes.push(Sequent { thm: i, hyps, concl, after, steps: NONE });
        new
    }

    fn last_mentioned(&mut self, p: &Proof, hyps: Hyps, concl: Tm) -> Node {
        let last = p.hyps(hyps).iter().chain([&concl]).map(|&t| self.age.term(p, t)).max().unwrap_or(0);
        last.checked_sub(1).map_or(NONE, |i| self.node_of[i as usize])
    }

    /// The node of `|- t = t` for a named term.
    pub fn refl(&mut self, p: &mut Proof, t: Tm) -> Result<Node> {
        let i = p.refl(t)?;
        self.add_thm(p, i, &[]);
        Ok(self.node_of[i as usize])
    }

    /// Runs an inference and adds it to `node`, if that is what it proves.
    pub fn try_step(&mut self, p: &mut Proof, node: Node, rule: Rule, args: &[u32], premise: Node) -> Result<bool> {
        let i = p.infer(rule, args)?;
        self.node_of.push(node);
        let (h, c) = p.sequent(i);
        let s = &self.nodes[node as usize];
        let good = c == s.concl && p.hyps_subset(h, s.hyps);
        Ok(good && self.add_step(p, node, Some(rule), i, [premise, NONE]))
    }

    /// False if the step is there already or proves a node from itself. The
    /// caller knows that it proves the node.
    pub fn add_step(&mut self, p: &Proof, node: Node, rule: Option<Rule>, thm: Thm, premises: [Node; 2]) -> bool {
        // with equal premises, INST and the like reach the same sequent in
        // different ways only if some pairs have no effect
        if premises.contains(&node) || self.has_step(node, rule, premises) {
            return false;
        }
        let s = &self.nodes[node as usize];
        if s.steps != NONE && p.rule(s.thm).is_definition() {
            return false;
        }
        self.push(node, Step { rule, thm, terms: NONE, premises, next: NONE });
        true
    }

    /// Adds a step that the node does not have yet.
    pub fn push(&mut self, node: Node, step: Step) {
        let s = &mut self.nodes[node as usize];
        self.steps.push(Step { next: s.steps, ..step });
        s.steps = self.steps.len() as StepId - 1;
    }

    /// Adds a step that proves `node` by INST from another one. The pairs are
    /// variables and nameless terms.
    pub fn push_instance(&mut self, node: Node, from: Node, pairs: Vec<(Tm, Tm)>) {
        let terms = self.pairs.len() as u32;
        self.pairs.push(pairs);
        self.push(node, Step { rule: Some(Rule::Inst), thm: NONE, terms, premises: [from, NONE], next: NONE });
    }

    pub fn terms_of(&self, step: &Step) -> Option<&[(Tm, Tm)]> {
        self.pairs.get(step.terms as usize).map(|p| &p[..])
    }

    pub fn has_step(&self, node: Node, rule: Option<Rule>, premises: [Node; 2]) -> bool {
        self.steps_of(node).any(|(_, s)| s.rule == rule && s.premises == premises)
    }

    /// Puts the steps of each node next to each other, which makes walks over
    /// all of them faster. Returns their new numbers.
    pub fn sort_steps(&mut self) -> Vec<StepId> {
        let mut new = vec![NONE; self.steps.len()];
        let mut sorted = Vec::with_capacity(self.steps.len());
        for n in &mut self.nodes {
            let mut i = std::mem::replace(&mut n.steps, sorted.len() as StepId);
            while i != NONE {
                let s = self.steps[i as usize];
                new[i as usize] = sorted.len() as StepId;
                i = s.next;
                let next = if i == NONE { NONE } else { sorted.len() as StepId + 1 };
                sorted.push(Step { next, ..s });
            }
        }
        self.steps = sorted;
        new
    }

    pub fn steps_of(&self, node: Node) -> impl Iterator<Item = (StepId, &Step)> {
        let get = |i: StepId| (i != NONE).then(|| (i, &self.steps[i as usize]));
        std::iter::successors(get(self.nodes[node as usize].steps), move |s| get(s.1.next))
    }

    pub fn has_choice(&self, node: Node) -> bool {
        self.steps_of(node).nth(1).is_some()
    }

    /// A sequent with fewer hypotheses serves as well.
    pub fn add_weaker(&mut self, p: &Proof) {
        /// comparing all pairs of more sequents than this takes too long
        const MOST: usize = 200;
        let mut order: Vec<(Tm, Node)> = (0..).zip(&self.nodes).map(|(n, s)| (s.concl, n)).collect();
        order.sort_unstable();
        for same in order.chunk_by(|a, b| a.0 == b.0).filter(|s| s.len() <= MOST) {
            for &(_, a) in same {
                for &(_, b) in same {
                    let (s, t) = (&self.nodes[a as usize], &self.nodes[b as usize]);
                    // the same sequent twice: one of them is a definition
                    let twice = s.hyps == t.hyps && a != b && p.rule(s.thm).is_definition();
                    if twice || s.hyps != t.hyps && p.hyps_subset(s.hyps, t.hyps) {
                        self.add_step(p, b, None, NONE, [a, NONE]);
                    }
                }
            }
        }
    }
}

/// Finds the last definition that a term or type mentions: 0 for none, else
/// the number of the inference plus 1.
#[derive(Default)]
struct Age {
    /// NONE: not known yet
    terms: Vec<u32>,
    types: Vec<u32>,
}

impl Age {
    fn ty(&mut self, p: &Proof, y: Ty) -> u32 {
        if let Some(&n) = self.types.get(y as usize).filter(|&&n| n != NONE) {
            return n;
        }
        let n = match p.ty(y) {
            Type::Var(_) => 0,
            Type::App(name, args) => {
                let own = p.type_definition_of(name).map_or(0, |i| i + 1);
                args.iter().map(|&a| self.ty(p, a)).fold(own, u32::max)
            }
        };
        if self.types.len() < p.type_count() {
            self.types.resize(p.type_count(), NONE);
        }
        self.types[y as usize] = n;
        n
    }

    fn term(&mut self, p: &Proof, t: Tm) -> u32 {
        if let Some(&n) = self.terms.get(t as usize).filter(|&&n| n != NONE) {
            return n;
        }
        let n = match p.term(t) {
            Term::Const { name, ty } => self.ty(p, ty).max(p.definition_of(name).map_or(0, |i| i + 1)),
            Term::Var { ty, .. } | Term::Bound { ty, .. } => self.ty(p, ty),
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => self.term(p, a).max(self.term(p, b)),
            Term::Lam { ty, body } => self.ty(p, ty).max(self.term(p, body)),
        };
        if self.terms.len() < p.term_count() {
            self.terms.resize(p.term_count() + p.term_count() / 8, NONE);
        }
        self.terms[t as usize] = n;
        n
    }
}
