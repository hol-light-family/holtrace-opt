//! The ways to write a theorem as an expression, given what is known of it.
//!
//! A way is a list of [`Piece`]s that says exactly what the replayer will do:
//! which symbol comes first, which theorems are evaluated in which order and
//! with which goals, and which terms are read. Every way proves the theorem
//! with its exact statement. For an inference that is easy to see. For the
//! use of a theorem as a rule, [`Source::instance`] computes the statement
//! and compares.

use super::graph::{Graph, Step};
use crate::format::{Family, Op, Symbol};
use crate::goal::{Goal, Mode, Side};
use crate::lemma::{dest_binary, Lemma, Plan, Values};
use crate::net::Use;
use crate::order;
use crate::rules::Table;
use inspect::{Proof, Rule, Thm, Tm, Ty, NO_HYPS};
use std::rc::Rc;

/// A part of an expression.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Piece {
    Symbol(Symbol),
    /// The proof of a theorem, evaluated with this goal. Its hypotheses are
    /// in scope if those of the whole theorem are.
    Proof(Thm, Goal),
    /// the same for a theorem whose only hypothesis was just put in scope
    Inside(Thm, Goal),
    /// the same for a theorem with a hypothesis that the replayer does not
    /// know yet, so that it is not in scope
    Outside(Thm, Goal),
    /// the theorem that is used as a rule, for a goal that knows this side
    Lemma(Use, Option<Side>),
    /// `u` for a hypothesis of this theorem, which stays; with its term if
    /// the goal does not tell it
    Stays(Option<Tm>),
    Term(Tm),
    /// a term that is likely to be an assumption in scope
    Assumption(Tm),
    Type(Ty),
    /// puts an assumption in scope
    Open(Tm),
    /// ends the innermost scope
    Close,
}

/// All ways to write one theorem, for the same goal.
#[derive(Default)]
pub struct Ways {
    pieces: Vec<Piece>,
    ends: Vec<usize>,
    /// the theorem and others that are steps on the way to it: their
    /// premises are written here
    pub inner: Vec<Thm>,

    // the rest is the same for all goals, and takes the most time
    theorem: Option<Thm>,
    /// MP with several premises, if this is a way
    mp_all: Vec<Piece>,
    instances: Vec<Instance>,
}

impl Ways {
    fn add(&mut self, way: &[Piece]) {
        self.pieces.extend_from_slice(way);
        self.ends.push(self.pieces.len());
    }
    pub fn iter(&self) -> impl Iterator<Item = &[Piece]> {
        let starts = std::iter::once(0).chain(self.ends.iter().copied());
        starts.zip(&self.ends).map(|(a, &b)| &self.pieces[a..b])
    }
}

/// A chain of MP and PROVE_HYP steps that ends in a theorem.
struct Chain {
    /// where it begins
    base: Thm,
    /// the other premises, in the order of the steps
    premises: Vec<ChainPremise>,
    /// if the last step is EQ_MP, its second premise
    last: Option<Thm>,
    /// all theorems of the chain
    inner: Vec<Thm>,
}

#[derive(Clone, Copy)]
struct ChainPremise {
    thm: Thm,
    /// it replaces a hypothesis; else it proves an antecedent
    is_cut: bool,
}

/// A theorem as an instance of another one, with proofs for its premises.
struct Instance {
    lemma: Rc<Lemma>,
    family: Family,
    values: Values,
    /// None for a hypothesis that stays
    premises: Vec<Option<Thm>>,
}

/// Theorems with more hypotheses are used with their hypotheses as they are:
/// writing and checking a use takes time for each of them.
const MAX_HYPS: usize = 40;

fn symbol(op: Op) -> Piece {
    Piece::Symbol(Symbol::new(op, 0))
}

/// A proof and what the translator knows about it.
pub struct Source {
    pub p: Proof,
    pub graph: Graph,
    /// theorems as rules, as in the replayer
    pub table: Table,
}

impl Source {
    pub fn new(p: Proof, named: &[Thm]) -> Source {
        let graph = Graph::new(&p, named);
        let mut table = Table::default();
        table.implies = graph.mp.map(|mp| mp.implies);
        Source { p, graph, table }
    }

    fn step(&self, i: Thm) -> Step {
        self.graph.step[i as usize]
    }

    /// The sides of an equation. The rules that call this conclude one.
    fn sides(&self, i: Thm) -> (Tm, Tm) {
        self.p.dest_eq(self.p.concl(i)).unwrap_or_else(|| unreachable!("theorem {i} is no equation"))
    }

    /// Has theorem `i` no hypotheses?
    pub fn is_closed(&self, i: Thm) -> bool {
        self.p.hyps_id(i) == NO_HYPS
    }

    pub fn is_equation(&self, i: Thm) -> bool {
        self.p.dest_eq(self.p.concl(i)).is_some()
    }

    /// The goal that knows this part of theorem `i`.
    pub fn goal(&self, i: Thm, mode: Mode) -> Goal {
        let c = self.p.concl(i);
        match (mode, self.p.dest_eq(c)) {
            (Mode::Whole, _) => Goal::Whole(c),
            (Mode::Left, Some((l, _))) => Goal::Left(l),
            (Mode::Right, Some((_, r))) => Goal::Right(r),
            _ => Goal::Any,
        }
    }

    /// Does theorem `i` have this goal, with the same bound names? A goal
    /// that does not tell them is only made for a theorem that has it.
    pub fn fits(&self, i: Thm, goal: Goal) -> bool {
        let c = self.p.concl(i);
        match goal {
            Goal::Any | Goal::Form(_) => true,
            Goal::Left(t) => self.p.dest_eq(c).is_some_and(|e| e.0 == t),
            Goal::Right(t) => self.p.dest_eq(c).is_some_and(|e| e.1 == t),
            Goal::Whole(t) => c == t,
        }
    }

    /// The goal l = r for theorem `i`, which proves this up to bound names.
    fn equation(&mut self, i: Thm, l: Tm, r: Tm) -> Goal {
        let c = self.p.concl(i);
        Goal::Whole(if self.p.dest_eq(c) == Some((l, r)) { c } else { self.p.eq(l, r) })
    }

    /// REFL, ASSUME and BETA_CONV if the goal is all that they need.
    pub fn leaf(&self, i: Thm, mode: Mode) -> Option<Op> {
        match (self.p.rule(i), mode) {
            (Rule::Refl, Mode::Left | Mode::Right | Mode::Whole) => Some(Op::Refl),
            (Rule::Assume, Mode::Whole) => Some(Op::Assume),
            (Rule::Beta, Mode::Left | Mode::Whole) => Some(Op::Beta),
            (_, Mode::Left | Mode::Whole) if self.step(i) == Step::Beta => Some(Op::Beta),
            _ => None,
        }
    }

    /// All ways to write theorem `i` if this much is known of it. There are
    /// none for axioms and definitions. Ask for all goals of a theorem in a
    /// row: `out` keeps what they have in common.
    pub fn ways(&mut self, i: Thm, mode: Mode, out: &mut Ways) {
        if out.theorem != Some(i) {
            self.find_rules(i, out);
        }
        out.pieces.clear();
        out.ends.clear();
        let goal = self.goal(i, mode);
        match self.step(i) {
            Step::Plain => self.inference(i, goal, out),
            step => self.derived_rule(i, step, goal, out),
        }
        if !out.mp_all.is_empty() {
            out.pieces.extend_from_slice(&out.mp_all);
            out.ends.push(out.pieces.len());
        }
        let instances = std::mem::take(&mut out.instances);
        for x in &instances {
            self.instance_ways(x, goal, out);
        }
        out.instances = instances;
    }

    /// The symbols for one inference.
    fn inference(&mut self, i: Thm, goal: Goal, out: &mut Ways) {
        use Goal::*;
        use Piece::{Assumption, Close, Open, Outside, Proof, Term, Type};
        if let Some(op) = self.leaf(i, goal.mode()) {
            return out.add(&[symbol(op)]);
        }
        let a = self.graph.premises(&self.p, i);
        let mode = goal.mode();
        match self.p.rule(i) {
            Rule::Refl => out.add(&[symbol(Op::Refl), Term(self.p.arg(i, 0))]),
            Rule::Assume => out.add(&[symbol(Op::Assume), Assumption(self.p.arg(i, 0))]),
            Rule::Beta => out.add(&[symbol(Op::Beta), Term(self.p.arg(i, 0))]),
            Rule::Comb => out.add(&[symbol(Op::Comb), Proof(a[0], self.goal(a[0], mode)), Proof(a[1], self.goal(a[1], mode))]),
            Rule::Abs => {
                let body = Proof(a[0], self.goal(a[0], mode));
                match goal {
                    Any | Form(_) => out.add(&[symbol(Op::Abs), Term(self.p.arg(i, 0)), body]),
                    _ => out.add(&[symbol(Op::Abs), body]),
                }
            }
            Rule::Trans => self.trans(a[0], a[1], goal, out),
            Rule::EqMp => {
                let (l, th) = (self.sides(a[0]).0, self.p.concl(a[1]));
                match goal {
                    Whole(t) => {
                        out.add(&[symbol(Op::EqMp), Proof(a[0], Right(t)), Proof(a[1], Whole(l))]);
                        let eq = self.equation(a[0], th, t);
                        out.add(&[symbol(Op::EqMpBack), Proof(a[1], Any), Proof(a[0], eq)]);
                    }
                    _ => {
                        out.add(&[symbol(Op::EqMp), Proof(a[1], Any), Proof(a[0], Left(th))]);
                        out.add(&[symbol(Op::EqMpBack), Proof(a[0], Any), Proof(a[1], Whole(l))]);
                    }
                }
            }
            Rule::Deduct => {
                let (l, r) = self.sides(i);
                let z = symbol(Op::Deduct);
                match goal {
                    Whole(_) => {
                        let (first, second) = (self.under(r, a[0], Whole(l)), self.under(l, a[1], Whole(r)));
                        out.add(&[z, Open(r), first, Close, Open(l), second, Close]);
                    }
                    Left(_) => {
                        let second = self.under(l, a[1], Any);
                        out.add(&[z, Outside(a[0], Whole(l)), Open(l), second, Close]);
                    }
                    _ => {
                        let second = self.under(l, a[1], Any);
                        out.add(&[z, Outside(a[0], Any), Open(l), second, Close]);
                    }
                }
            }
            Rule::Inst => {
                let pairs = self.p.pairs(i);
                let mut way = vec![Piece::Symbol(Symbol::new(Op::Inst, pairs.len() as u32)), self.instantiated(i, a[0])];
                way.extend(pairs.iter().flat_map(|&(v, t)| [Term(v), Term(t)]));
                out.add(&way);
            }
            Rule::InstType => {
                let pairs = self.p.pairs(i);
                let mut way = vec![Piece::Symbol(Symbol::new(Op::InstType, pairs.len() as u32)), self.instantiated(i, a[0])];
                way.extend(pairs.iter().flat_map(|&(v, y)| [Type(v), Type(y)]));
                out.add(&way);
            }
            // these have lines of their own
            Rule::Axiom | Rule::Define | Rule::TypeDef | Rule::TypeDefRep | Rule::Given => {}
        }
    }

    /// The proof of `x` when `t` was just put in scope.
    fn under(&mut self, t: Tm, x: Thm, goal: Goal) -> Piece {
        let t = self.p.alpha(t);
        match self.p.hyps(self.p.hyps_id(x)) {
            &[h] if h == t => Piece::Inside(x, goal),
            _ => Piece::Proof(x, goal),
        }
    }

    /// The premise `x` of the instance `i`. What `i` assumes can be in scope,
    /// but not what this is an instance of.
    fn instantiated(&self, i: Thm, x: Thm) -> Piece {
        match self.p.hyps_id(x) == self.p.hyps_id(i) {
            true => Piece::Proof(x, Goal::Any),
            false => Piece::Outside(x, Goal::Any),
        }
    }

    /// TRANS of theorems `a` and `b`.
    fn trans(&mut self, a: Thm, b: Thm, goal: Goal, out: &mut Ways) {
        use Goal::*;
        use Piece::Proof;
        let ((_, m), (n, _)) = (self.sides(a), self.sides(b));
        match goal {
            Whole(t) => {
                let Some((l, r)) = self.p.dest_eq(t) else { unreachable!("TRANS proves an equation") };
                let (first, second) = (self.equation(a, l, n), self.equation(b, m, r));
                out.add(&[symbol(Op::Trans), Proof(a, Left(l)), Proof(b, second)]);
                out.add(&[symbol(Op::TransBack), Proof(b, Right(r)), Proof(a, first)]);
            }
            Left(_) => out.add(&[symbol(Op::Trans), Proof(a, goal), Proof(b, Left(m))]),
            Right(_) => out.add(&[symbol(Op::Trans), Proof(b, goal), Proof(a, Right(n))]),
            Any | Form(_) => {
                out.add(&[symbol(Op::Trans), Proof(a, Any), Proof(b, Left(m))]);
                out.add(&[symbol(Op::TransBack), Proof(b, Any), Proof(a, Right(n))]);
            }
        }
    }

    /// The symbols for the derived rules.
    fn derived_rule(&mut self, i: Thm, step: Step, goal: Goal, out: &mut Ways) {
        use Goal::*;
        use Piece::{Close, Open, Outside, Proof, Term};
        let a = self.graph.premises(&self.p, i);
        match step {
            Step::Plain => {}
            Step::Beta => match self.leaf(i, goal.mode()) {
                Some(op) => out.add(&[symbol(op)]),
                None => out.add(&[symbol(Op::Beta), Term(self.sides(i).0)]),
            },
            Step::Sym => {
                let premise = match goal {
                    Left(l) => Right(l),
                    Right(r) => Left(r),
                    Whole(_) => {
                        let (l, r) = self.sides(i);
                        self.equation(a[0], r, l)
                    }
                    Any | Form(_) => Any,
                };
                out.add(&[symbol(Op::Sym), Proof(a[0], premise)]);
            }
            Step::Trans => self.trans(a[0], a[1], goal, out),
            Step::Conv => {
                let (l, r) = self.sides(a[1]);
                match goal {
                    Right(_) => out.add(&[symbol(Op::Conv), Proof(a[2], goal), Proof(a[1], Right(r)), Proof(a[0], Left(l))]),
                    Left(b) => out.add(&[symbol(Op::Conv), Proof(a[0], Right(b)), Proof(a[1], Left(l)), Proof(a[2], Left(r))]),
                    Whole(_) => {
                        let (b, s) = self.sides(i);
                        let last = self.equation(a[2], r, s);
                        out.add(&[symbol(Op::Conv), Proof(a[0], Right(b)), Proof(a[1], Left(l)), Proof(a[2], last)]);
                    }
                    Any | Form(_) => out.add(&[symbol(Op::Conv), Proof(a[0], Any), Proof(a[1], Left(l)), Proof(a[2], Left(r))]),
                }
            }
            Step::Cut => {
                let c = self.p.concl(a[0]);
                let second = self.under(c, a[1], goal);
                out.add(&[symbol(Op::Cut), Proof(a[0], Any), Open(c), second, Close]);
                let h = self.p.alpha(c);
                if let Some(n) = order::position(&self.p, self.p.hyps_id(a[1]), h) {
                    let number = Piece::Symbol(Symbol::new(Op::Assumption, n as u32));
                    out.add(&[symbol(Op::CutBack), Outside(a[1], goal), number, Proof(a[0], Goal::statement(&self.p, h))]);
                }
            }
            Step::Mp => {
                let imp = self.p.concl(a[0]);
                let Some((l, _)) = dest_binary(&self.p, self.table.implies, imp) else { unreachable!("MP has an implication") };
                if matches!(goal, Whole(_)) && l == self.p.concl(a[1]) {
                    out.add(&[symbol(Op::MpGoal), Proof(a[1], Any), Proof(a[0], Whole(imp))]);
                }
                out.add(&[symbol(Op::Mp), Proof(a[1], Any), Proof(a[0], Any)]);
            }
        }
    }

    // ---- theorems as rules ----

    /// The chain of steps that ends in theorem `i`. It stops at theorems
    /// with other uses, or goes `through` them.
    fn chain(&self, i: Thm, through: bool) -> Chain {
        let mut c = Chain { base: i, premises: vec![], last: None, inner: vec![] };
        let goes_on = |x: Thm| through || self.graph.uses[x as usize] == 1;
        if self.step(i) == Step::Plain && self.p.rule(i) == Rule::EqMp {
            let a = self.graph.premises(&self.p, i);
            (c.base, c.last) = (a[0], Some(a[1]));
            c.inner.push(a[0]);
        }
        while c.base == i || goes_on(c.base) {
            let a = self.graph.premises(&self.p, c.base);
            let (thm, next, is_cut) = match self.step(c.base) {
                Step::Cut => (a[0], a[1], true),
                Step::Mp => (a[1], a[0], false),
                _ => break,
            };
            c.premises.push(ChainPremise { thm, is_cut });
            c.base = next;
            c.inner.push(next);
        }
        c.premises.reverse();
        c
    }

    /// The theorems from which `i` follows if they are used as rules.
    fn find_rules(&mut self, i: Thm, out: &mut Ways) {
        out.theorem = Some(i);
        out.inner.clear();
        out.inner.push(i);
        out.mp_all.clear();
        out.instances.clear();
        let step = self.step(i);
        let is_plain = |s: &Source, x: Thm, rule: Rule| s.step(x) == Step::Plain && s.p.rule(x) == rule;
        if !(matches!(step, Step::Cut | Step::Mp) || is_plain(self, i, Rule::Inst) || is_plain(self, i, Rule::EqMp)) {
            return;
        }

        let chain = self.chain(i, false);
        let base = chain.base;
        if step == Step::Mp && chain.premises.iter().all(|x| !x.is_cut) {
            out.mp_all = self.mp_all(&chain);
        }
        let is_instance = is_plain(self, base, Rule::Inst);
        let is_free = base == i || self.graph.uses[base as usize] == 1;
        if is_instance && is_free {
            self.instances(i, &chain, out);
        }
        // a theorem with other uses can still be a step
        out.inner.extend_from_slice(&chain.inner);
        if !is_free && (is_instance || matches!(self.step(base), Step::Cut | Step::Mp)) {
            let chain = self.chain(i, true);
            if is_plain(self, chain.base, Rule::Inst) {
                self.instances(i, &chain, out);
                out.inner.extend_from_slice(&chain.inner);
            }
        }
    }

    /// MP with several premises.
    fn mp_all(&self, chain: &Chain) -> Vec<Piece> {
        let number = chain.premises.len() as u32;
        let mut way = vec![Piece::Symbol(Symbol::new(Op::MpAll, number)), Piece::Proof(chain.base, Goal::Any)];
        let mut t = self.p.concl(chain.base);
        for x in &chain.premises {
            let Some((a, b)) = dest_binary(&self.p, self.table.implies, t) else { unreachable!("MP has an implication") };
            way.push(Piece::Proof(x.thm, Goal::Whole(a)));
            t = b;
        }
        way
    }

    /// The end of a chain as an instance of the theorem behind its base.
    fn instances(&mut self, i: Thm, chain: &Chain, out: &mut Ways) {
        for hyps in [true, false] {
            out.instances.extend(self.instance(i, chain, hyps));
        }
    }

    /// The ways to write an instance.
    fn instance_ways(&mut self, x: &Instance, goal: Goal, out: &mut Ways) {
        for terms_first in [false, true] {
            let family = Family { terms_first, ..x.family };
            let number = x.premises.len() as u32;
            let Some(plan) = x.lemma.plan(&mut self.p, self.table.implies, family, number, goal.mode()) else { return };
            if terms_first && plan.terms_before.is_empty() {
                return;
            }
            let u = Use { family, premises: number, lemma: x.lemma.thm };
            if let Some(way) = self.instance_way(x, u, &plan, goal) {
                out.add(&way);
            }
        }
    }

    /// Theorem `i` as an instance of the theorem L behind an INST. With
    /// `hyps`, the hypotheses of L are premises. None if a use as a rule
    /// would prove something else, so this computes its statement.
    fn instance(&mut self, i: Thm, chain: &Chain, hyps: bool) -> Option<Instance> {
        let thm = self.graph.premises(&self.p, chain.base)[0];
        let lemma = self.table.lemma(&mut self.p, thm);
        if hyps && !(1..=MAX_HYPS).contains(&lemma.hyps.len()) || !hyps && chain.premises.iter().any(|x| x.is_cut) {
            return None;
        }
        let pairs = self.p.pairs(chain.base);

        // the statements of the premises, nameless
        let mut statements = vec![];
        if hyps {
            let nameless: Vec<(Tm, Tm)> = pairs.iter().map(|&(v, t)| (v, self.p.alpha(t))).collect();
            for &h in &lemma.hyps {
                statements.push(self.p.subst_nameless(&nameless, h));
            }
        }
        let first_antecedent = statements.len();
        let mut concl = self.p.concl(chain.base);
        for _ in chain.premises.iter().filter(|x| !x.is_cut) {
            let (a, b) = dest_binary(&self.p, self.table.implies, concl)?;
            statements.push(self.p.alpha(a));
            concl = b;
        }

        // which theorem proves which premise
        let mut premises = vec![None; statements.len()];
        let mut antecedent = first_antecedent;
        for x in &chain.premises {
            let c = self.p.alpha(self.p.concl(x.thm));
            let at = if x.is_cut {
                (0..first_antecedent).find(|&j| premises[j].is_none() && statements[j] == c)?
            } else {
                antecedent += 1;
                antecedent - 1
            };
            if statements[at] != c {
                return None;
            }
            premises[at] = Some(x.thm);
        }

        // hypotheses that become equal have the same proof
        for j in 0..first_antecedent {
            if premises[j].is_none() {
                premises[j] = (0..first_antecedent).filter(|&k| statements[k] == statements[j]).find_map(|k| premises[k]);
            }
        }

        // `u` for a hypothesis means that it stays, which is the same as
        // proving it by ASSUME
        for x in &mut premises[..first_antecedent] {
            *x = x.filter(|&th| self.p.rule(th) != Rule::Assume);
        }

        // the hypotheses that the replayer gets
        let mut left = self.p.hyps_of(&statements[first_antecedent..]);
        left = self.p.hyps_union(left, self.p.hyps_id(chain.base));
        for (&c, th) in statements.iter().zip(&premises) {
            if let Some(th) = *th {
                left = self.p.hyps_remove(left, c);
                left = self.p.hyps_union(left, self.p.hyps_id(th));
            }
        }
        if let Some(th) = chain.last {
            let (l, r) = self.p.dest_eq(concl)?;
            if !self.p.alpha_eq(l, self.p.concl(th)) {
                return None;
            }
            left = self.p.hyps_union(left, self.p.hyps_id(th));
            premises.push(Some(th));
            concl = r;
        }
        if left != self.p.hyps_id(i) || concl != self.p.concl(i) {
            return None;
        }

        let values = lemma.vars.iter().map(|&v| pairs.iter().find(|x| x.0 == v).map_or(v, |x| x.1)).collect();
        let family = Family { hyps, equation: chain.last.is_some(), terms_first: false };
        Some(Instance { lemma, family, values, premises })
    }

    /// One way to write an instance. None if the replayer would find values
    /// with other bound names than those that are needed.
    fn instance_way(&mut self, x: &Instance, u: Use, plan: &Plan, goal: Goal) -> Option<Vec<Piece>> {
        let l = &x.lemma;
        let mut way = vec![Piece::Symbol(Symbol::new(u.family.op(), u.premises)), Piece::Lemma(u, goal.key(&self.p).map(|x| x.0))];
        way.extend(plan.terms_before.iter().map(|&v| Piece::Term(x.values[v as usize])));
        let mut found = l.no_values();
        for q in &plan.premises {
            let goal = q.goal(&mut self.p, l, &x.values);
            let known = match goal {
                Goal::Whole(t) | Goal::Form(t) => Some(t),
                _ => None,
            };
            let statement = match x.premises[q.index] {
                Some(th) => {
                    way.push(Piece::Proof(th, goal));
                    self.p.concl(th)
                }
                None => {
                    let t = match known {
                        Some(t) => t,
                        None => self.hypothesis(l, q.index, &x.values),
                    };
                    way.push(Piece::Stays(known.is_none().then_some(t)));
                    t
                }
            };
            q.matcher.run(&self.p, statement, &mut found).ok()?;
            if q.matcher.finds.iter().any(|&v| found[v as usize] != x.values[v as usize]) {
                return None;
            }
        }
        way.extend(plan.terms_after.iter().map(|&v| Piece::Term(x.values[v as usize])));
        Some(way)
    }

    /// A hypothesis of a lemma for these values, with some names for the
    /// variables that it binds.
    fn hypothesis(&mut self, l: &Lemma, n: usize, values: &[Tm]) -> Tm {
        let h = self.p.named(l.hyps[n]);
        self.p.subst(&l.substitution(values), h)
    }
}
