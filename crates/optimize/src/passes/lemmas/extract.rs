//! Chooses the lemmas: which instances of which classes the new proof has
//! lines for, and how each is proved.
//!
//! The classes are visited from the last to the first, starting with the
//! named theorems. When a class is visited, all users have said which
//! instances they need (*forms*), because premises have earlier classes.
//! For a class with needed instances there are three ways:
//! - derive each instance by the rule. Its premises are then needed at the
//!   instances that follow. INST lines never survive by themselves: an
//!   instance is asked for where it is needed.
//! - derive the least general generalisation of the instances once, and get
//!   them from it by INST, arranged as an [`InstanceTree`].
//! - get them from the class that covers this one ([`Covers`]).
//!
//! The cheapest by the [`Weights`] is taken. The price of a derivation
//! depends on what its premises cost, which is known only after they are
//! visited; so the whole pass is repeated with the prices found, and the
//! plan with the lowest estimate wins.
//! Most forms need the same instances of their premises in every round; those
//! are looked up in the last plan.
//!
//! Growth. Instantiations are composed on the way down. Terms that are small
//! as graphs can become exponentially large as trees that way: v1 := @x. P,
//! then v2 := a term with v1 three times, and so on. HOL Light walks trees,
//! for example to compare a hypothesis with a conclusion that has other bound
//! names. So the statement of a form may only be a few times as large as the
//! largest one that its class has in the old proof. If it is larger, the
//! values that add most to it become variables, and a line of its own
//! instantiates them.
//!
//! Cost: for each round linear in the number of forms times the size of
//! their values, plus the instance trees. Statements are never built, only
//! their sizes are computed ([`Occurrences`]). The number of forms is at most
//! that of the inferences in the input, times a small factor.

use super::classes::*;
use super::cost::*;
use super::cover::*;
use super::generalise::*;
use super::occurrences::Occurrences;
use super::plan::*;
use super::prices::*;
use super::rules::Rules;
use super::tools::*;
use super::tree::*;
use crate::trace::write::statement_size;
use inspect::util::{chain, FastMap, FastSet, NONE};
use inspect::{Proof, Result, Rule, Term, Thm, Tm};
use std::rc::Rc;

/// Rounds to get below the limit for walks, each with a higher price.
const MORE_ROUNDS: usize = 5;
const DEARER: f64 = 5.0;
/// Values are split off only if the walk of that INST costs less than this.
/// The statement can be huge without them, too.
const SPLIT_WALK: f64 = 1000.0;

/// How much larger the statement of a form may be than those of its class in
/// the old proof, and tree nodes that are fine in any class.
const GROWTH: f64 = 4.0;
const SMALL_STATEMENT: f64 = 1e4;

/// A class of at most this many instances keeps the variable names of one
/// of them; with more, names from the pool are shorter.
const KEEP_NAMES: usize = 12;
/// A concrete theorem with this many other instances gets a copy over pool
/// variables first.
const RENAME_ABOVE: usize = 6;

pub struct Extraction<'a> {
    pub(super) p: &'a mut Proof,
    pub(super) r: &'a mut Rules,
    pub(super) classes: &'a mut Classes,
    pub(super) covers: &'a Covers,
    pub(super) w: Weights,
    /// for variants: where the representative's values are among ours
    pub(super) slots: FastMap<ClassId, Vec<u32>>,
    /// which metavariables each premise depends on
    pub(super) needs: Vec<[SlotSet; 2]>,
    pub(super) price: Prices,
    pub(super) pool: Pool,
    pub(super) tables: Tables,
    pub(super) generaliser: Generaliser,
    pub(super) plan: Plan,
    /// the plan of the round before
    pub(super) last: Rc<Plan>,
    /// terms the plan already has in the trace
    pub(super) terms: Walk,
    /// for counting the terms of one lemma
    pub(super) new_terms: Walk,
    pub(super) cost: f64,
    /// tree nodes that the INST lines of the plan walk
    pub(super) walk: f64,
    pub(super) occurrences: Occurrences,
    /// for each class: the size of its largest statement in the old proof
    pub(super) largest: Vec<f64>,
    pub(super) typedefs: Vec<Thm>,
}

impl<'a> Extraction<'a> {
    pub fn new(p: &'a mut Proof, r: &'a mut Rules, classes: &'a mut Classes, covers: &'a Covers, uses: &[u32], w: Weights) -> Self {
        let n = classes.count() as usize;
        let price = Prices { derive: vec![0.0; n], inst: vec![0.0; n], more: vec![0.0; n], alone: vec![0.0; n], distinct: vec![NEVER; n] };
        let mut x = Extraction {
            slots: FastMap::default(),
            needs: vec![[SlotSet::default(); 2]; n],
            price,
            pool: Pool::default(),
            tables: Tables::default(),
            new_terms: Walk::default(),
            generaliser: Generaliser::default(),
            plan: Plan::new(0),
            last: Rc::new(Plan::new(0)),
            terms: Walk::default(),
            cost: 0.0,
            walk: 0.0,
            occurrences: Occurrences::default(),
            largest: vec![0.0; n],
            typedefs: (0..p.len()).filter(|&i| p.rule(i) == Rule::TypeDef).collect(),
            p,
            r,
            classes,
            covers,
            w,
        };
        x.find_slots();
        x.first_prices(uses);
        x.largest_statements();
        x
    }

    /// Makes up to `rounds` plans and returns the best. If INST lines walk
    /// more than `walk_limit` nodes in all of them, a node becomes more
    /// expensive, and there are more rounds.
    pub fn best_plan(&mut self, named: &[Thm], rounds: usize, walk_limit: f64, late: impl Fn() -> bool) -> Plan {
        let mut best: Option<(bool, f64, Rc<Plan>)> = None;
        for i in 0..rounds + MORE_ROUNDS {
            let fits = best.as_ref().is_some_and(|b| b.0);
            if best.is_some() && (late() || fits && i >= rounds) {
                break;
            }
            let plan = Rc::new(self.round(named));
            self.last = plan.clone();
            let new = if self.walk <= walk_limit { (true, self.cost, plan) } else { (false, self.walk, plan) };
            let better = best.as_ref().is_none_or(|b| new.0 && !b.0 || new.0 == b.0 && new.1 < b.1);
            if !new.0 {
                self.w.tree *= DEARER;
            }
            if better {
                best = Some(new);
            }
        }
        self.last = Rc::new(Plan::new(0));
        let best = best.expect("there is at least one round").2;
        Rc::into_inner(best).expect("nobody else has it")
    }

    fn round(&mut self, named: &[Thm]) -> Plan {
        self.plan = Plan::new(self.classes.count());
        self.terms.start();
        self.cost = 0.0;
        self.walk = 0.0;
        for &i in named {
            self.need_theorem(i);
        }
        for i in self.typedefs.clone() {
            self.need_theorem(self.p.premises(i)[0]);
        }
        for c in (1..self.classes.count()).rev() {
            let forms = self.plan.pending(c);
            if forms.is_empty() {
                continue;
            }
            if self.classes.is_schematic(c) {
                self.schematic(c, forms);
            } else {
                self.concrete(c, forms);
            }
        }
        std::mem::replace(&mut self.plan, Plan::new(0))
    }

    /// Finds the largest statement of each class. One that covers others has
    /// to give their theorems, too.
    fn largest_statements(&mut self) {
        for i in 0..self.classes.theorems() {
            let size = &mut self.largest[self.classes.of(i) as usize];
            *size = size.max(statement_size(self.p, i) as f64);
        }
        // a class that covers another one comes before it
        for c in (1..self.classes.count()).rev() {
            if let Some(k) = self.covers.get(c) {
                self.largest[k.by as usize] = self.largest[k.by as usize].max(self.largest[c as usize]);
            }
        }
    }

    // ---- asking for theorems ----

    /// For every variant: our metavariable for each of the representative.
    fn find_slots(&mut self) {
        for c in 1..self.classes.count() {
            let Some(k) = self.covers.get(c).filter(|k| k.variant) else { continue };
            if !self.classes.ensure_general(self.p, self.r, c) {
                continue;
            }
            let ours = match self.classes.is_schematic(c) {
                true => self.classes.vars(c),
                false => self.classes.values(self.classes.class(c).example),
            };
            let slot = |x: &Tm| ours.iter().position(|v| v == x).map(|i| i as u32);
            let slots: Option<Vec<u32>> = self.covers.values(k).iter().map(slot).collect();
            self.slots.insert(c, slots.expect("a variant has the same variables"));
        }
    }

    /// The form for class `c` at these values. A concrete class without a
    /// general theorem has none.
    fn need(&mut self, c: ClassId, values: &[Tm]) -> FormId {
        if let Some(k) = self.covers.get(c).filter(|k| k.variant) {
            let v: Vec<Tm> = match self.slots.get(&c) {
                Some(slots) => slots.iter().map(|&i| values[i as usize]).collect(),
                None => self.covers.values(k).to_vec(),
            };
            return self.need(k.by, &v);
        }
        self.plan.form_for(c, values)
    }

    fn need_theorem(&mut self, i: Thm) -> FormId {
        let c = self.classes.of(i);
        let values = self.classes.values(i).to_vec();
        self.need(c, &values)
    }

    pub(super) fn tree(&self, x: Tm) -> f64 {
        self.p.tree_size(x) as f64
    }

    // ---- proving a form ----

    /// Proves `f` by the rule of its class. What the premises need is often
    /// known from the last plan.
    fn derive(&mut self, f: FormId) {
        let c = self.plan.form(f).class;
        let (k, below) = (*self.classes.class(c), self.classes.premises(c));
        self.cost += self.w.line(k.rule);
        let values = self.plan.values(f).to_vec();
        let mut binder = NONE;
        let known = match k.rule {
            Rule::Assume | Rule::Refl | Rule::Beta | Rule::InstType => None,
            _ => self.last.find(c, &values).and_then(|g| match self.last.form(g).how {
                How::Rule { premises, binder } => Some((premises, binder)),
                _ => None,
            }),
        };
        let premises = match k.rule {
            _ if known.is_some() => {
                let (premises, v) = known.expect("just checked");
                binder = v;
                premises.map(|g| if g == NONE { NONE } else { self.plan.form_for(self.last.form(g).class, self.last.values(g)) })
            }
            Rule::Assume | Rule::Refl => {
                self.charge_term(values[0]);
                [NONE; 2]
            }
            Rule::Beta => {
                self.cost += 2.0 * self.w.term;
                [NONE; 2]
            }
            Rule::InstType => {
                let vars = self.pool_vars(below[0]);
                [self.need(below[0], &vars), NONE]
            }
            Rule::Abs => {
                let v;
                (binder, v) = self.abs_premise(c, &values);
                [self.need(below[0], &v), NONE]
            }
            _ => {
                self.r.subst.start_with(self.p, self.classes.vars(c), &values);
                let v = [0, 1].map(|i| self.classes.patterns(c, i).iter().map(|&x| self.r.subst.apply(self.p, x)).collect::<Vec<_>>());
                [self.need(below[0], &v[0]), self.need(below[1], &v[1])]
            }
        };
        self.plan.form_mut(f).how = How::Rule { premises, binder };
    }

    /// The variable for ABS and the values that the premise then needs. The
    /// variable must not be free in the values.
    fn abs_premise(&mut self, c: ClassId, values: &[Tm]) -> (Tm, Vec<Tm>) {
        let mut v = self.p.arg(self.classes.class(c).example, 0);
        while values.iter().any(|&x| self.p.is_free(v, x)) {
            let Term::Var { name, ty } = self.p.term(v) else { unreachable!("ABS binds a variable") };
            let name = format!("{}'", self.p.name_str(name));
            let name = self.p.name(&name);
            v = self.p.var(name, ty);
        }
        self.r.subst.start_with(self.p, self.classes.vars(c), values);
        let mut out = vec![];
        for &x in self.classes.patterns(c, 0) {
            let x = self.r.subst.apply(self.p, x);
            out.push(if self.r.loose.closed(self.p, x) { x } else { self.p.open(x, v) });
        }
        (v, out)
    }

    /// Variables from the pool for the metavariables of a class, numbered
    /// for each type separately.
    fn pool_vars(&mut self, c: ClassId) -> Vec<Tm> {
        let mut used: FastMap<inspect::Ty, usize> = FastMap::default();
        let vars = self.classes.vars(c).to_vec();
        vars.iter()
            .map(|&v| {
                let ty = self.p.type_of(v);
                let n = used.entry(ty).or_default();
                *n += 1;
                self.pool.var(self.p, *n - 1, ty)
            })
            .collect()
    }

    /// Proves `f` from the class that covers its own.
    fn use_cover(&mut self, f: FormId, k: Cover) {
        let c = self.plan.form(f).class;
        let mut values = self.covers.values(k).to_vec();
        if self.classes.is_schematic(c) {
            self.r.subst.start_with(self.p, self.classes.vars(c), self.plan.values(f));
            for x in &mut values {
                *x = self.r.subst.apply(self.p, *x);
            }
        }
        let g = self.need(k.by, &values);
        self.plan.form_mut(f).how = How::Same(g);
    }

    /// Proves `f` by INST of `of`: `from` lists variables, `to` their values.
    /// `tree` is the size of the statement of `of`.
    fn instantiate(&mut self, f: FormId, of: FormId, from: &[Tm], to: &[Tm], tree: f64, occurrences: &[f64]) {
        if !self.plan.is_pending(f) {
            return;
        }
        assert_ne!(f, of, "a form cannot be an instance of itself");
        let mark = self.plan.pairs.mark();
        let (mut pairs, mut sum) = (0, 0.0);
        for (j, (&v, &x)) in from.iter().zip(to).enumerate().filter(|(_, (v, x))| v != x) {
            self.plan.pairs.push(v);
            self.plan.pairs.push(x);
            self.charge_term(x);
            pairs += 1;
            sum += occurrences.get(j).copied().unwrap_or(0.0);
        }
        self.cost += self.w.inst(pairs as f64, tree, sum);
        self.walk += tree;
        self.plan.form_mut(f).how = How::Inst { of, pairs: self.plan.pairs.since(mark) };
    }

    fn charge_term(&mut self, x: Tm) {
        self.cost += self.w.term * self.terms.count(self.p, x) as f64;
    }

    // ---- concrete classes ----

    /// The theorem itself is proved as before; other instances come from it.
    fn concrete(&mut self, c: ClassId, forms: Vec<FormId>) {
        let k = *self.classes.class(c);
        let own = self.need_theorem(k.example);
        if self.plan.is_pending(own) {
            match self.covers.instance(c) {
                Some(cover) if self.price_cover(cover) < self.price.alone[c as usize] => self.use_cover(own, cover),
                _ => self.derive_concrete(own, &k),
            }
        }
        let rest: Vec<FormId> = forms.into_iter().filter(|&f| f != own).collect();
        if rest.is_empty() {
            return;
        }
        let rows: Vec<Tm> = rest.iter().flat_map(|&f| self.plan.values(f)).copied().collect();
        let (mut root, mut names) = (own, self.plan.values(own).to_vec());
        if rest.len() >= RENAME_ABOVE {
            let vars = self.pool_vars(c);
            root = self.need(c, &vars);
            let size = self.occurrences.size(self.p, self.classes, c, &names);
            self.instantiate(root, own, &names, &vars, size, &[]);
            names = vars;
        }
        let (size, occurrences) = self.occurrences.count(self.p, self.classes, c, &names, &names);
        let w = self.w;
        let needed = Needed {
            width: names.len(),
            rows: &rows,
            root: &names,
            fixed: &[],
            occurrences: &occurrences,
            size,
            derive: None,
            weights: &w,
        };
        let tree = InstanceTree::build(self.p, &mut self.pool, &mut self.tables, needed);
        self.price.inst[c as usize] = tree.cost / rest.len() as f64;
        self.carry_out(&tree, root, &rest, &occurrences, |x, node| x.need(c, tree.args(node)), Self::derive);
    }

    /// The price of proving a concrete theorem from the class that covers it:
    /// one more instance, with the values that nobody has written out yet.
    fn price_cover(&mut self, k: Cover) -> f64 {
        self.new_terms.start();
        let terms: usize = self.covers.values(k).iter().map(|&x| self.new_terms.count_new(self.p, x, Some(&self.terms))).sum();
        self.price.more[self.covers.representative(k.by) as usize] + self.w.term * terms as f64
    }

    fn derive_concrete(&mut self, f: FormId, k: &Class) {
        let i = k.example;
        self.cost += self.w.line(k.rule);
        if k.rule == Rule::Inst {
            let th = self.p.premises(i)[0];
            let hyps = self.p.hyps(self.p.hyps_id(th));
            self.walk += self.tree(self.p.concl(th)) + hyps.iter().map(|&h| self.tree(h)).sum::<f64>();
            self.cost += self.w.inst(0.0, 0.0, 0.0) - self.w.line(k.rule) + self.w.pair * (self.p.term_args(i).len() / 2) as f64;
        }
        for t in self.p.term_args(i).to_vec() {
            let t = self.p.alpha(t);
            if !k.rule.is_fixed() {
                self.charge_term(t);
            }
        }
        let (n, prem) = premises(self.p, i);
        let mut forms = [NONE; 2];
        if k.rule != Rule::TypeDefRep {
            for j in 0..n {
                forms[j] = self.need_theorem(prem[j]);
            }
        }
        self.plan.form_mut(f).how = How::Rule { premises: forms, binder: NONE };
    }

    /// Turns an instance tree into forms.
    fn carry_out(
        &mut self,
        tree: &InstanceTree,
        root: FormId,
        rows: &[FormId],
        occurrences: &[f64],
        form: impl Fn(&mut Self, usize) -> FormId,
        derive: impl Fn(&mut Self, FormId),
    ) {
        let mut ids = vec![root];
        for (i, node) in tree.nodes.iter().enumerate().skip(1) {
            let f = form(self, i);
            ids.push(f);
            if !self.plan.is_pending(f) {
                continue;
            }
            if node.derived {
                derive(self, f);
            } else {
                let parent = node.parent;
                self.instantiate(f, ids[parent], tree.args(parent), tree.args(i), tree.nodes[parent].size, occurrences);
            }
        }
        for (i, &f) in rows.iter().enumerate() {
            if !self.plan.is_pending(f) {
                continue;
            }
            match tree.node_of[i] {
                None => derive(self, f),
                Some(n) => self.instantiate(f, ids[n], tree.args(n), tree.row(i), tree.nodes[n].size, occurrences),
            }
        }
    }

    // ---- schematic classes ----

    fn schematic(&mut self, c: ClassId, mut forms: Vec<FormId>) {
        let rule = self.classes.class(c).rule;
        let i = c as usize;
        match rule {
            Rule::Assume | Rule::Refl => {
                let before = self.cost;
                forms.iter().for_each(|&f| self.derive(f));
                let each = (self.cost - before) / forms.len() as f64;
                (self.price.derive[i], self.price.more[i]) = (each, each);
                return;
            }
            Rule::Beta => {
                // the kernel's rule wants `(\v. b) v`: v a variable that is
                // not free elsewhere
                forms.retain(|&f| {
                    let values = self.plan.values(f);
                    let direct = self.p.is_var(values[0]) && values[1..].iter().all(|&x| !self.p.is_free(values[0], x));
                    if direct {
                        self.derive(f);
                    }
                    !direct
                });
                if !forms.is_empty() {
                    self.generic(c, forms, None, Self::derive);
                }
                return;
            }
            Rule::InstType => return self.type_instance(c, forms),
            _ => {}
        }
        if self.split_grown(c, &forms) {
            // with those that have variables now
            forms = self.plan.pending(c);
        }
        if forms.is_empty() {
            return;
        }
        let mut price = self.price_derivation(c, &forms);
        let cover = self.covers.instance(c).filter(|k| self.price.more[self.covers.representative(k.by) as usize] < price);
        if let Some(k) = cover {
            price = self.price.more[self.covers.representative(k.by) as usize];
        }
        self.price.derive[i] = price;
        let derive = |x: &mut Self, f: FormId| match cover {
            Some(k) => x.use_cover(f, k),
            None => x.derive(f),
        };
        if forms.len() == 1 {
            derive(self, forms[0]);
            self.price.more[i] = price.min(self.price.inst[i]);
        } else if price <= self.w.inst(1.0, 0.0, 0.0) {
            forms.iter().for_each(|&f| derive(self, f));
            self.price.more[i] = price;
        } else {
            self.generic(c, forms, Some(price), derive);
        }
    }

    /// The average price of deriving one of the forms by the rule. Forms
    /// that need the same instance of a premise share it.
    fn price_derivation(&mut self, c: ClassId, forms: &[FormId]) -> f64 {
        let k = *self.classes.class(c);
        let mut price = self.w.line(k.rule);
        for (premise, needs) in self.classes.premises(c).into_iter().zip(self.needs[c as usize]) {
            let more = self.price.more[self.covers.representative(premise) as usize];
            if premise == 0 || more <= 0.0 || needs.is_empty() && forms.len() == 1 {
                continue;
            }
            let different = if needs.len() == self.classes.vars(c).len() {
                forms.len()
            } else {
                let mut seen: FastSet<u64> = FastSet::default();
                for &f in forms {
                    let values = self.plan.values(f);
                    seen.insert(needs.iter().fold(7, |h, j| chain(h, values[j] as u64)));
                }
                seen.len()
            };
            price += more * different as f64 / forms.len() as f64;
        }
        price.min(self.price.distinct[c as usize])
    }

    /// Splits the forms whose statements have grown, see above. Is there one?
    fn split_grown(&mut self, c: ClassId, forms: &[FormId]) -> bool {
        let limit = SMALL_STATEMENT.max(GROWTH * self.largest[c as usize]);
        let mut any = false;
        for &f in forms {
            let size = self.occurrences.size(self.p, self.classes, c, self.plan.values(f));
            any |= size > limit && self.split(f, size, limit);
        }
        any
    }

    /// Gets `f` by INST from a form with variables for some of its values, so
    /// that the statement shrinks from `size` to at most `limit`.
    fn split(&mut self, f: FormId, mut size: f64, limit: f64) -> bool {
        let c = self.plan.form(f).class;
        let values = self.plan.values(f).to_vec();
        // what each value adds to the statement
        let counts = self.occurrences.general(self.p, self.classes, c).1;
        let mut added: Vec<(f64, Tm)> = vec![];
        for (&x, n) in values.iter().zip(counts) {
            let more = n * (self.p.tree_size(x) as f64 - 1.0);
            match added.iter_mut().find(|a| a.1 == x) {
                Some(a) => a.0 += more,
                None => added.push((more, x)),
            }
        }
        added.sort_by(|a, b| b.0.total_cmp(&a.0));
        let mut out: Vec<Tm> = vec![];
        for (more, x) in added {
            if size <= limit {
                break;
            }
            size -= more;
            out.push(x);
        }
        if size > limit || self.w.tree * size > SPLIT_WALK {
            return false;
        }
        let mut free = vec![];
        values.iter().filter(|x| !out.contains(x)).for_each(|&x| self.p.free_vars(x, &mut free));
        let mut used: FastSet<Tm> = free.into_iter().collect();
        let mut vars = vec![];
        for &x in &out {
            let ty = self.p.type_of(x);
            vars.push(self.pool.unused(self.p, ty, &mut used));
        }
        let small: Vec<Tm> = values.iter().map(|x| out.iter().position(|y| y == x).map_or(*x, |i| vars[i])).collect();
        let g = self.need(c, &small);
        self.instantiate(f, g, &vars, &out, size, &[]);
        true
    }

    /// INST_TYPE is done once, on variables, and followed by INST.
    fn type_instance(&mut self, c: ClassId, mut forms: Vec<FormId>) {
        let (k, below) = (*self.classes.class(c), self.classes.premises(c));
        let th = self.p.pairs(k.example);
        let names: Vec<Tm> = self.pool_vars_by_position(below[0]).into_iter().map(|v| self.p.subst_types_nameless(&th, v)).collect();
        let root = self.need(c, &names);
        if self.plan.is_pending(root) {
            self.derive_type_instance(root, below[0]);
        }
        forms.retain(|&f| f != root);
        if forms.is_empty() {
            return;
        }
        let rows: Vec<Tm> = forms.iter().flat_map(|&f| self.plan.values(f)).copied().collect();
        let (size, occurrences) = self.occurrences.count(self.p, self.classes, c, &names, &names);
        let w = self.w;
        let needed = Needed {
            width: names.len(),
            rows: &rows,
            root: &names,
            fixed: &[],
            occurrences: &occurrences,
            size,
            derive: None,
            weights: &w,
        };
        let tree = InstanceTree::build(self.p, &mut self.pool, &mut self.tables, needed);
        let each = tree.cost / forms.len() as f64;
        (self.price.more[c as usize], self.price.inst[c as usize]) = (each, each);
        self.carry_out(&tree, root, &forms, &occurrences, |x, node| x.need(c, tree.args(node)), Self::derive);
    }

    /// Different variables even if INST_TYPE makes their types equal.
    fn pool_vars_by_position(&mut self, c: ClassId) -> Vec<Tm> {
        let vars = self.classes.vars(c).to_vec();
        vars.iter()
            .enumerate()
            .map(|(i, &v)| {
                let ty = self.p.type_of(v);
                self.pool.var(self.p, i, ty)
            })
            .collect()
    }

    fn derive_type_instance(&mut self, f: FormId, premise: ClassId) {
        self.cost += self.w.line(Rule::InstType);
        let vars = self.pool_vars_by_position(premise);
        let g = self.need(premise, &vars);
        self.plan.form_mut(f).how = How::Rule { premises: [g, NONE], binder: NONE };
    }

    /// Proves the forms from their common generalisation where that pays.
    /// `price`: of one derivation; None if instances cannot be derived
    /// directly.
    fn generic(&mut self, c: ClassId, forms: Vec<FormId>, price: Option<f64>, derive: impl Fn(&mut Self, FormId)) {
        let n = forms.len();
        let i = c as usize;
        let all_derived = |x: &mut Self, inst: Option<f64>| {
            forms.iter().for_each(|&f| derive(x, f));
            x.price.more[i] = price.unwrap_or(NEVER);
            if let Some(s) = inst {
                x.price.inst[i] = s;
            }
        };
        // every instance is at least as large as the general statement
        let least = self.w.inst(1.0, self.occurrences.general(self.p, self.classes, c).0, 0.0);
        if price.is_some_and(|d| d <= least) {
            return all_derived(self, Some(least));
        }
        let limit = price.map_or(usize::MAX, |d| (2.0 * n as f64 * d / self.w.term + 200.0).min(1e9) as usize);
        let Some((g, rows)) = self.generalise(c, &forms, limit) else {
            assert!(price.is_some(), "instances of BETA have a generalisation");
            return all_derived(self, None);
        };
        let width = g.types.len();
        let (names, fixed) = self.choose_names(&g, &rows, n);
        let general_values = self.instance_of(&g, &names);
        let (size, occurrences) = self.occurrences.count(self.p, self.classes, c, &general_values, &names);
        if price.is_some_and(|d| d <= self.w.inst(1.0, size, 0.0)) {
            return all_derived(self, Some(self.w.inst(width as f64, size, 0.0)));
        }
        let w = self.w;
        let needed =
            Needed { width, rows: &rows, root: &names, fixed: &fixed, occurrences: &occurrences, size, derive: price, weights: &w };
        let tree = InstanceTree::build(self.p, &mut self.pool, &mut self.tables, needed);
        let each = tree.cost / n as f64;
        if let Some(d) = price {
            self.new_terms.start();
            let terms: usize = general_values.iter().map(|&x| self.new_terms.count_new(self.p, x, Some(&self.terms))).sum();
            if tree.cost + d + self.w.term * self.w.general_terms * terms as f64 >= n as f64 * d {
                return all_derived(self, Some(each));
            }
        }
        let form = |x: &mut Self, args: &[Tm]| {
            let values = x.instance_of(&g, args);
            x.need(c, &values)
        };
        let root = form(self, &names);
        if self.plan.is_pending(root) {
            derive(self, root);
        }
        self.carry_out(&tree, root, &forms, &occurrences, |x, node| form(x, tree.args(node)), &derive);
        self.price.more[i] = price.unwrap_or(NEVER).min(each);
        self.price.inst[i] = each;
    }

    /// The common generalisation of the values of all forms, and for each
    /// form the values that give it back. None: too large.
    fn generalise(&mut self, c: ClassId, forms: &[FormId], limit: usize) -> Option<(Generic, Vec<Tm>)> {
        let (m, is_beta) = (self.r.metas, self.classes.class(c).rule == Rule::Beta);
        let rows: Vec<&[Tm]> = forms.iter().map(|&f| self.plan.values(f)).collect();
        let mut g = self.generaliser.run(self.p, m, &mut self.r.loose, &rows, limit).ok()?;
        drop(rows);
        self.free_large_values(c, &mut g, is_beta as usize);
        self.free_opaque_parts(&mut g, forms, is_beta as usize);
        if is_beta {
            // the argument must be a variable of its own
            let taken = m.index(self.p, g.patterns[0]).is_none() || g.patterns[1..].iter().any(|&x| self.p.is_free(g.patterns[0], x));
            if taken {
                self.new_meta(&mut g, 0);
            }
        }
        let mut values = Vec::with_capacity(forms.len() * g.types.len());
        for &f in forms {
            let mut v = self.generaliser.values(self.p, m, &mut self.r.loose, &g, self.plan.values(f))?;
            for (j, x) in v.iter_mut().enumerate().filter(|x| *x.1 == NONE) {
                *x = self.pool.var(self.p, j, g.types[j]);
            }
            values.extend(v);
        }
        Some((g, values))
    }

    /// A value that all instances share can stay in the lemma. If it is
    /// large, every INST walks it, and one more pair is cheaper.
    fn free_large_values(&mut self, c: ClassId, g: &mut Generic, from: usize) {
        let w = self.w;
        let large = |x: &Self, v: Tm, times: f64| w.tree * times * x.tree(v) > w.pair;
        if !g.patterns.iter().any(|&v| large(self, v, 1.0)) {
            return;
        }
        let counts = self.occurrences.general(self.p, self.classes, c).1.to_vec();
        for (j, &times) in counts.iter().enumerate().take(g.patterns.len()).skip(from) {
            let v = g.patterns[j];
            if !self.p.is_var(v) && large(self, v, times) {
                self.new_meta(g, j);
            }
        }
    }

    /// The generalisation can be too special. If all instances have some
    /// value of the form `f x y z`, it gives the lemma variables for x, y and
    /// z, and each INST three pairs; but the derivation has a variable there,
    /// so one pair with the whole value does as well. Puts one variable for
    /// each part of a pattern whose variables occur nowhere else, if the
    /// pairs saved cost more than the values that have to be written.
    ///
    /// Cost: linear in the size of the patterns, times the number of parts
    /// replaced, and in the instances.
    fn free_opaque_parts(&mut self, g: &mut Generic, forms: &[FormId], from: usize) {
        const NODES: usize = 400;
        const ROWS: usize = 64;
        let m = self.r.metas;
        // the subterms with variables, larger terms before their parts
        let mut nodes: Vec<Tm> = vec![];
        let mut stack: Vec<Tm> = g.patterns[from..].to_vec();
        let mut seen: FastSet<Tm> = FastSet::default();
        while let Some(x) = stack.pop() {
            if !self.p.has_vars(x) || !seen.insert(x) {
                continue;
            }
            match self.p.term(x) {
                Term::App { fun, arg } => stack.extend([fun, arg]),
                Term::Lam { body, .. } => stack.push(body),
                _ => continue,
            }
            if self.r.loose.closed(self.p, x) {
                nodes.push(x);
            }
            if seen.len() > NODES {
                return;
            }
        }
        if nodes.is_empty() {
            return;
        }
        nodes.sort_unstable_by(|a, b| b.cmp(a));
        let step = forms.len().div_ceil(ROWS);
        let scale = forms.len() as f64 / forms.len().div_ceil(step) as f64;
        let mut rows: Option<Vec<Vec<Tm>>> = None;
        let mut cut: Vec<Tm> = vec![];
        let mut below = Below::new(self.p, &g.patterns, &cut);
        for x in nodes {
            let own = below.own(x);
            if own < 2 {
                continue;
            }
            let mut inside = vec![];
            self.new_terms.start();
            self.new_terms.free_vars(self.p, x, &mut inside);
            if inside.iter().any(|&v| m.index(self.p, v).is_none()) {
                continue;
            }
            if rows.is_none() {
                let mut all = vec![];
                for &f in forms.iter().step_by(step) {
                    let Some(v) = self.generaliser.values(self.p, m, &mut self.r.loose, g, self.plan.values(f)) else { return };
                    all.push(v);
                }
                rows = Some(all);
            }
            let rows = rows.as_ref().expect("just computed");
            let inside: Vec<usize> = inside.iter().filter_map(|&v| m.index(self.p, v)).collect();
            self.new_terms.start();
            let (mut wholes, mut pairs) = (0, 0);
            let mut different: FastSet<Tm> = FastSet::default();
            for row in rows {
                self.r.subst.start();
                for &i in &inside {
                    let v = m.var(self.p, i as u32, g.types[i]);
                    self.r.subst.add(self.p, v, row[i]);
                    // the values of the variables have to be written anyway
                    self.new_terms.count_new(self.p, row[i], Some(&self.terms));
                }
                let whole = self.r.subst.apply(self.p, x);
                if different.insert(whole) {
                    wholes += self.new_terms.count_new(self.p, whole, Some(&self.terms));
                }
                pairs += own - 1;
            }
            // instances with equal values can share the INST for them
            let shared = different.len() as f64 / rows.len() as f64;
            if self.w.pair * pairs as f64 * scale * (0.5 + 0.5 * shared) > self.w.term * wholes as f64 * (1.0 + shared * (scale - 1.0)) {
                cut.push(x);
                below = Below::new(self.p, &g.patterns, &cut);
            }
        }
        if cut.is_empty() || g.types.len() + cut.len() >= MAX_METAS as usize {
            return;
        }
        self.r.subst.start();
        for &x in &cut {
            let ty = self.p.type_of(x);
            let v = m.var(self.p, g.types.len() as u32, ty);
            g.types.push(ty);
            self.r.subst.replace(self.p, x, v);
        }
        for x in &mut g.patterns {
            *x = self.r.subst.apply(self.p, *x);
        }
        // number the variables that are left from 0
        let mut left = vec![];
        self.new_terms.start();
        g.patterns.iter().for_each(|&x| self.new_terms.free_vars(self.p, x, &mut left));
        let left: Vec<usize> = left.iter().filter_map(|&v| m.index(self.p, v)).collect();
        self.r.subst.start();
        for (new, &old) in left.iter().enumerate() {
            let ty = g.types[old];
            let (v, x) = (m.var(self.p, old as u32, ty), m.var(self.p, new as u32, ty));
            self.r.subst.add(self.p, v, x);
        }
        g.types = left.iter().map(|&i| g.types[i]).collect();
        for x in &mut g.patterns {
            *x = self.r.subst.apply(self.p, *x);
        }
    }

    fn new_meta(&mut self, g: &mut Generic, j: usize) {
        let ty = self.p.type_of(g.patterns[j]);
        g.patterns[j] = self.r.metas.var(self.p, g.types.len() as u32, ty);
        g.types.push(ty);
    }

    /// The patterns with `args` for their metavariables.
    fn instance_of(&mut self, g: &Generic, args: &[Tm]) -> Vec<Tm> {
        self.r.subst.start();
        for (j, (&ty, &x)) in g.types.iter().zip(args).enumerate() {
            let v = self.r.metas.var(self.p, j as u32, ty);
            self.r.subst.add(self.p, v, x);
        }
        g.patterns.iter().map(|&x| self.r.subst.apply(self.p, x)).collect()
    }

    /// Variables for the metavariables of a generalisation, and the other
    /// variables of the lemma. If the variables of one instance fit, they
    /// are taken, which saves its INST.
    fn choose_names(&mut self, g: &Generic, rows: &[Tm], n: usize) -> (Vec<Tm>, Vec<Tm>) {
        let width = g.types.len();
        let mut fixed = vec![];
        for &x in &g.patterns {
            self.p.free_vars(x, &mut fixed);
        }
        fixed.retain(|&v| self.r.metas.index(self.p, v).is_none());
        sort_set(&mut fixed);
        let mut used: FastSet<Tm> = fixed.iter().copied().collect();
        let mut names = vec![NONE; width];
        let mut best = (0, &rows[..0]);
        for row in rows.chunks(width.max(1)).take(64) {
            let usable = row.iter().filter(|&&x| self.p.is_var(x) && !used.contains(&x)).count();
            if usable > best.0 {
                best = (usable, row);
            }
        }
        if best.0 > 0 && (n <= KEEP_NAMES || best.0 == width) {
            for (name, &x) in names.iter_mut().zip(best.1) {
                if self.p.is_var(x) && used.insert(x) {
                    *name = x;
                }
            }
        }
        for (name, &ty) in names.iter_mut().zip(&g.types).filter(|x| *x.0 == NONE) {
            *name = self.pool.unused(self.p, ty, &mut used);
        }
        (names, fixed)
    }
}

/// For each subterm of some patterns the number of variables that occur only
/// inside it.
///
/// A variable occurs only inside `x` if every path from a pattern to it goes
/// through `x`. So take for each subterm the smallest larger one that all
/// paths to it go through (its dominator in the graph of subterms). They form
/// a tree, and the variables wanted are those below `x` in it.
struct Below {
    own: FastMap<Tm, usize>,
}

impl Below {
    /// The parts of the terms in `cut` do not count.
    fn new(p: &Proof, patterns: &[Tm], cut: &[Tm]) -> Self {
        let parts = |x: Tm| {
            let [a, b] = match p.term(x) {
                _ if cut.contains(&x) => [NONE; 2],
                Term::App { fun, arg } => [fun, arg],
                Term::Lam { body, .. } => [body, NONE],
                _ => [NONE; 2],
            };
            [a, b].into_iter().filter(|&x| x != NONE && p.has_vars(x))
        };
        let mut terms: Vec<Tm> = patterns.iter().copied().filter(|&x| p.has_vars(x)).collect();
        // a place for each term; place 0 stands above all patterns
        let mut place: FastMap<Tm, usize> = terms.iter().map(|&x| (x, 0)).collect();
        let mut stack = terms.clone();
        while let Some(x) = stack.pop() {
            for y in parts(x) {
                if place.insert(y, 0).is_none() {
                    terms.push(y);
                    stack.push(y);
                }
            }
        }
        // a term has a larger number than its parts, as terms are made
        // from the leaves
        terms.sort_unstable_by(|a, b| b.cmp(a));
        terms.dedup();
        terms.iter().enumerate().for_each(|(i, x)| _ = place.insert(*x, i + 1));
        const UNKNOWN: usize = usize::MAX;
        let mut above = vec![UNKNOWN; terms.len() + 1];
        above[0] = 0;
        patterns.iter().filter_map(|x| place.get(x)).for_each(|&i| above[i] = 0);
        for (i, &x) in terms.iter().enumerate() {
            for y in parts(x) {
                let j = place[&y];
                // the place above has a smaller number
                let (mut a, mut b) = (i + 1, above[j]);
                while b != UNKNOWN && a != b {
                    if a > b {
                        a = above[a];
                    } else {
                        b = above[b];
                    }
                }
                above[j] = a;
            }
        }
        let mut own = vec![0; terms.len() + 1];
        for (i, &x) in terms.iter().enumerate().rev() {
            own[i + 1] += p.is_var(x) as usize;
            own[above[i + 1]] += own[i + 1];
        }
        Below { own: terms.into_iter().enumerate().map(|(i, x)| (x, own[i + 1])).collect() }
    }

    /// 0 if `x` is not there.
    fn own(&self, x: Tm) -> usize {
        self.own.get(&x).copied().unwrap_or(0)
    }
}

/// Carries out a plan: new proofs of the given theorems and of the premises
/// of all type definitions, and the order of the lines.
pub struct NewProof {
    pub named: Vec<Thm>,
    pub typedef_premises: Vec<(Thm, Thm)>,
    pub order: Vec<Thm>,
}

impl Extraction<'_> {
    pub fn carry_out_plan(&mut self, mut plan: Plan, named: &[Thm]) -> Result<NewProof> {
        // the forms of the results exist already; asking finds them
        std::mem::swap(&mut self.plan, &mut plan);
        let forms: Vec<FormId> = named.iter().map(|&i| self.need_theorem(i)).collect();
        let typedefs: Vec<(Thm, FormId)> =
            self.typedefs.clone().into_iter().map(|i| (i, self.need_theorem(self.p.premises(i)[0]))).collect();
        let mut b = Builder::new(self.p, self.r, self.classes, &self.plan);
        let mut typedef_premises = vec![];
        for (i, f) in typedefs {
            typedef_premises.push((i, b.theorem(f)?));
        }
        let named = forms.into_iter().map(|f| b.theorem(f)).collect::<Result<_>>()?;
        Ok(NewProof { named, typedef_premises, order: b.order })
    }
}
