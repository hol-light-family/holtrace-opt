//! Descriptions of theorems that are not proved yet.
//!
//! A *form* says how a theorem can be derived: from a *core*, by `INST`,
//! `INST_TYPE` and cuts around it. Forms are cheap to make and to take
//! apart, so the pass can try out where an elimination is best done before
//! it proves anything. Equal forms have the same number.

use super::instance::Step;
use crate::analysis::Logic;
use inspect::util::{chain, FastHasher, IdTable, NONE};
use inspect::{Proof, Term, Thm, Tm, Ty};
use std::hash::{Hash, Hasher};

pub type Form = u32;

/// What an elimination takes from the conclusion of a theorem.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    /// `p` of `p /\ q`
    Left,
    /// `q` of `p /\ q`
    Right,
    /// `q` of `p ==> q`; the result has the hypothesis `p`
    Consequence,
    /// `p ==> F` of `~p`
    Refutation,
    /// `b` of `!x. b`, for all x: a variable that occurs nowhere else
    Body,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    // ---- cores ----
    /// this original theorem
    Original(Thm),
    /// `p |- p`
    Assume(Tm),
    /// Part of a theorem, by the lemma for its connective. The last field is
    /// the variable for [`Part::Body`], otherwise NONE.
    Part(Part, Form, Tm),
    /// `EQ_MP` with each equation in turn; "true" means with its `SYM`.
    Convert(Form, Vec<(Form, bool)>),
    // ---- steps around a core ----
    Inst(Form, Vec<(Tm, Tm)>),
    InstType(Form, Vec<(Ty, Ty)>),
    /// the first theorem without the hypothesis that the second proves
    Cut(Form, Form),
}

#[derive(Default)]
pub struct Forms {
    nodes: Vec<Node>,
    ids: IdTable,
    cores: Vec<Form>,
    /// an original theorem with the same statement, if there is one
    originals: Vec<Thm>,
    /// named conclusions, NONE if not asked for yet
    concls: Vec<Tm>,
}

impl Forms {
    pub fn add(&mut self, node: Node) -> Form {
        let mut h = FastHasher::default();
        node.hash(&mut h);
        let hash = chain(h.finish(), 0);
        if let Some(f) = self.ids.find(hash, |f| self.nodes[f as usize] == node) {
            return f;
        }
        let f = self.nodes.len() as Form;
        self.ids.insert(hash, f);
        self.cores.push(node.inner().map_or(f, |g| self.cores[g as usize]));
        self.originals.push(if let Node::Original(i) = node { i } else { NONE });
        self.concls.push(NONE);
        self.nodes.push(node);
        f
    }

    /// `INST`; pairs `(v, v)` are left out.
    pub fn inst(&mut self, f: Form, mut pairs: Vec<(Tm, Tm)>) -> Form {
        pairs.retain(|x| x.0 != x.1);
        if pairs.is_empty() {
            return f;
        }
        self.add(Node::Inst(f, pairs))
    }

    /// `INST_TYPE`; pairs `(a, a)` are left out.
    pub fn inst_type(&mut self, f: Form, mut pairs: Vec<(Ty, Ty)>) -> Form {
        pairs.retain(|x| x.0 != x.1);
        if pairs.is_empty() {
            return f;
        }
        self.add(Node::InstType(f, pairs))
    }

    /// Notes that the original theorem `i` says the same as `f`.
    pub fn set_original(&mut self, f: Form, i: Thm) {
        let old = &mut self.originals[f as usize];
        if *old == NONE {
            *old = i;
        }
    }
    pub fn original(&self, f: Form) -> Option<Thm> {
        let i = self.originals[f as usize];
        (i != NONE).then_some(i)
    }

    pub fn node(&self, f: Form) -> &Node {
        &self.nodes[f as usize]
    }
    pub fn core(&self, f: Form) -> Form {
        self.cores[f as usize]
    }
    /// The form without its outermost step; None for a core.
    pub fn inner(&self, f: Form) -> Option<Form> {
        self.node(f).inner()
    }

    /// What `f` is an instance of, and the steps that lead to `f`.
    pub fn instances(&self, mut f: Form) -> (Form, Vec<Step>) {
        let mut steps = vec![];
        loop {
            let (g, step) = match self.node(f) {
                Node::Inst(g, pairs) => (*g, Step::Terms(pairs.clone())),
                Node::InstType(g, pairs) => (*g, Step::Types(pairs.clone())),
                _ => break,
            };
            steps.push(step);
            f = g;
        }
        steps.reverse();
        (f, steps)
    }

    /// The inferences for the outermost step. Instances in a row become one.
    pub fn step_cost(&self, f: Form) -> u32 {
        let is_instance = |f: Form| matches!(self.node(f), Node::Inst(..) | Node::InstType(..));
        match self.node(f) {
            Node::Cut(..) => 2,
            &Node::Inst(g, _) | &Node::InstType(g, _) => u32::from(!is_instance(g)),
            _ => 0,
        }
    }

    /// The steps of `f` around another core or form.
    pub fn around(&mut self, new: Form, f: Form) -> Form {
        let node = match self.node(f) {
            Node::Inst(g, pairs) => (*g, Node::Inst(NONE, pairs.clone())),
            Node::InstType(g, pairs) => (*g, Node::InstType(NONE, pairs.clone())),
            Node::Cut(g, lemma) => (*g, Node::Cut(NONE, *lemma)),
            _ => return new,
        };
        let new = self.around(new, node.0);
        self.add(match node.1 {
            Node::Inst(_, pairs) => Node::Inst(new, pairs),
            Node::InstType(_, pairs) => Node::InstType(new, pairs),
            Node::Cut(_, lemma) => Node::Cut(new, lemma),
            _ => unreachable!("only steps get here"),
        })
    }

    /// The conclusion as a named term. None if the form makes no sense.
    pub fn concl(&mut self, p: &mut Proof, logic: &Logic, f: Form) -> Option<Tm> {
        if self.concls[f as usize] == NONE {
            let node = match self.original(f) {
                Some(i) => Node::Original(i),
                None => self.node(f).clone(),
            };
            self.concls[f as usize] = match node {
                Node::Original(i) => p.concl(i),
                Node::Assume(t) => t,
                Node::Part(part, g, x) => {
                    let c = self.concl(p, logic, g)?;
                    part.of(p, logic, c, x)?
                }
                Node::Convert(g, equations) => match equations.last() {
                    Some(&(eq, flipped)) => {
                        let c = self.concl(p, logic, eq)?;
                        let (l, r) = p.dest_eq(c)?;
                        if flipped {
                            l
                        } else {
                            r
                        }
                    }
                    None => self.concl(p, logic, g)?,
                },
                Node::Inst(g, pairs) => {
                    let c = self.concl(p, logic, g)?;
                    p.subst(&pairs, c)
                }
                Node::InstType(g, pairs) => {
                    let c = self.concl(p, logic, g)?;
                    p.subst_types(&pairs, c)
                }
                Node::Cut(g, _) => self.concl(p, logic, g)?,
            };
        }
        Some(self.concls[f as usize])
    }

    /// A term over the variables of the core of `f`, as the steps change it.
    pub fn outside(&self, p: &mut Proof, f: Form, t: Tm) -> Tm {
        match self.node(f) {
            Node::Inst(g, pairs) => {
                let t = self.outside(p, *g, t);
                p.subst(pairs, t)
            }
            Node::InstType(g, pairs) => {
                let t = self.outside(p, *g, t);
                p.subst_types(pairs, t)
            }
            Node::Cut(g, _) => self.outside(p, *g, t),
            _ => t,
        }
    }

    /// Can a variable with the name of `v` be free in the theorem, at any
    /// type? The answer can be "yes" without need. The types do not matter
    /// because `INST_TYPE` can make them equal.
    pub fn mentions(&self, p: &mut Proof, f: Form, v: Tm) -> bool {
        if let Some(i) = self.original(f) {
            let (hyps, concl) = p.sequent(i);
            return p.is_name_free(v, concl) || p.hyps(hyps).iter().any(|&h| p.is_name_free(v, h));
        }
        match self.node(f) {
            Node::Original(_) => unreachable!("handled above"),
            &Node::Assume(t) => is_name_free(p, v, t),
            &Node::Part(_, g, x) => self.mentions(p, g, v) || x != NONE && is_name_free(p, v, x),
            Node::Convert(g, equations) => self.mentions(p, *g, v) || equations.iter().any(|x| self.mentions(p, x.0, v)),
            Node::Inst(g, pairs) => self.mentions(p, *g, v) || pairs.iter().any(|x| is_name_free(p, v, x.1)),
            Node::InstType(g, _) => self.mentions(p, *g, v),
            &Node::Cut(g, lemma) => self.mentions(p, g, v) || self.mentions(p, lemma, v),
        }
    }

    /// The same for the hypotheses only.
    pub fn assumes(&self, p: &mut Proof, f: Form, v: Tm) -> bool {
        match self.original(f) {
            Some(i) => p.hyps(p.hyps_id(i)).iter().any(|&h| p.is_name_free(v, h)),
            None => self.mentions(p, f, v),
        }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }
}

/// Is a variable with the name of `v` free in the named term `t`?
pub fn is_name_free(p: &mut Proof, v: Tm, t: Tm) -> bool {
    let t = p.alpha(t);
    p.is_name_free(v, t)
}

impl Node {
    fn inner(&self) -> Option<Form> {
        match *self {
            Node::Inst(g, _) | Node::InstType(g, _) | Node::Cut(g, _) => Some(g),
            _ => None,
        }
    }
}

impl Part {
    /// Is it cheaper to take the part from the finished theorem, by the
    /// lemma for the connective, than from inside of its last steps?
    ///
    /// Inside there may be an introduction that cancels, but then these
    /// steps, `outside` inferences, are repeated for each of the `uses`
    /// users. With the lemma they are done once, and the introduction stays.
    /// That matters for big conjunctions: the clauses of a definition can
    /// have hundreds of steps in common.
    ///
    /// An estimate: users that take the same part share it, and some need
    /// the whole theorem anyway. To count both exactly takes a second run,
    /// and gains 0.01%.
    pub fn lemma_is_cheaper(self, outside: u32, uses: u32, introduced: bool) -> bool {
        let lemma = match self {
            Part::Left | Part::Right => 3,
            Part::Consequence | Part::Refutation => 2,
            Part::Body => 6,
        };
        let introduction = if introduced { 5 } else { 0 };
        let (outside, uses) = (u64::from(outside), u64::from(uses));
        uses * outside > uses * lemma + outside + introduction
    }

    /// Does the formula have this part?
    pub fn shows(self, p: &Proof, l: &Logic, t: Tm) -> bool {
        match self {
            Part::Left | Part::Right => p.dest_binary(t, l.and).is_some(),
            Part::Consequence => p.dest_binary(t, l.implies).is_some(),
            Part::Refutation => p.dest_unary(t, l.not).is_some(),
            Part::Body => self.bound_var(p, l, t).is_some(),
        }
    }

    /// The variable x of `!x. b`, and b.
    fn bound_var(self, p: &Proof, l: &Logic, t: Tm) -> Option<(Tm, Tm)> {
        match p.term(p.dest_unary(t, l.forall)?) {
            Term::Abs { var, body } => Some((var, body)),
            _ => None,
        }
    }

    /// The part; `x` is the variable for [`Part::Body`].
    pub fn of(self, p: &mut Proof, l: &Logic, t: Tm, x: Tm) -> Option<Tm> {
        match self {
            Part::Left => Some(p.dest_binary(t, l.and)?.0),
            Part::Right => Some(p.dest_binary(t, l.and)?.1),
            Part::Consequence => Some(p.dest_binary(t, l.implies)?.1),
            Part::Refutation => {
                let t = p.dest_unary(t, l.not)?;
                l.refutes(p, t)
            }
            Part::Body => {
                let (v, b) = self.bound_var(p, l, t)?;
                Some(if v == x { b } else { p.subst(&[(v, x)], b) })
            }
        }
    }
}
