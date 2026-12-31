//! Decides which INST steps move, merge or disappear.
//!
//! An INST is not made at once but kept *pending*: theorem i is then
//! described by a more general theorem and values for its variables. Where a
//! rule joins two such theorems, it is applied to the general ones instead,
//! and the result is pending again. If that is not possible, the INST is
//! made; unless it only renames variables, and the general theorem can be
//! stated with the names of its user right away.

use super::variables::{unify, Classes, Pairs, Var, Variables};
use crate::outline::Outline;
use crate::rebuild::dest_cut;
use inspect::util::{Bits, FastMap};
use inspect::{Proof, Rule, Thm, Tm};

/// An original theorem (below `Plan::originals`) or a step of the plan.
pub type General = u32;

#[derive(Clone, Copy, PartialEq)]
pub enum Join {
    Rule(Rule),
    /// from a fact and a theorem that assumes it
    Cut,
}

/// A rule applied to general theorems.
pub struct Step {
    pub join: Join,
    pub premises: [General; 2],
    /// what it says, with unique variables
    concl: Tm,
    hyps: Vec<Tm>,
    piece: Option<Thm>,
    /// the original inference that it replaces
    pub instead_of: Thm,
}

/// (unique variable, nameless term with unique variables)
pub type Values = Vec<(Var, Tm)>;

/// An instance of a general theorem.
pub struct Pending {
    pub general: General,
    pub values: Values,
}

pub struct Plan {
    pub vars: Variables,
    pub originals: u32,
    pub steps: Vec<Step>,
    pub pending: FastMap<Thm, Pending>,
    /// cuts, which are treated as one step: (fact, theorem)
    pub cuts: FastMap<Thm, (Thm, Thm)>,
    /// is the theorem itself used, not only a general version of it?
    wanted: Bits,
    uses: Vec<u32>,
    concls: FastMap<Thm, Tm>,
    pub renamings: u64,
    pub joins: u64,
}

/// A premise of a join: a general theorem with pending values, or None for
/// a theorem as it is.
struct Side<'a> {
    general: General,
    values: Option<&'a Values>,
}

pub fn free_vars(p: &mut Proof, i: Thm) -> Vec<Tm> {
    let mut v = vec![];
    let (h, c) = p.sequent(i);
    p.free_vars(c, &mut v);
    for &h in p.hyps(h) {
        p.free_vars(h, &mut v);
    }
    v.sort_unstable();
    v.dedup();
    v
}

fn is_open(p: &mut Proof, i: Thm) -> bool {
    let (h, c) = p.sequent(i);
    p.has_vars(c) || p.hyps(h).iter().any(|&h| p.has_vars(h))
}

fn is_join(r: Rule) -> bool {
    matches!(r, Rule::Comb | Rule::Trans | Rule::EqMp | Rule::Deduct)
}

/// The value of a term with unique variables.
fn value(p: &mut Proof, vars: &Variables, values: &Values, t: Tm) -> Tm {
    let pairs: Vec<_> =
        values.iter().map(|&(v, x)| (vars.unique(v), x)).filter(|&(v, x)| v != x && p.var_filter(v) & p.var_filter(t) != 0).collect();
    if pairs.is_empty() {
        t
    } else {
        p.subst_nameless(&pairs, t)
    }
}

impl Plan {
    pub fn new(p: &mut Proof, o: &Outline) -> Plan {
        let n = p.len();
        let mut uses = crate::analysis::uses(p, o);
        let mut cuts = FastMap::default();
        for i in 0..n {
            if let Some((fact, th)) = dest_cut(p, i) {
                let e = p.arg(i, 0);
                if p.arg(e, 0) != fact {
                    continue;
                }
                if uses[e as usize] == 1 && th != fact {
                    cuts.insert(i, (fact, th));
                } else {
                    // `uses` has counted this as a cut
                    uses[fact as usize] += 1;
                }
            }
        }
        let vars = pieces(p, o);
        let mut plan = Plan {
            vars,
            originals: n,
            steps: vec![],
            pending: FastMap::default(),
            cuts,
            wanted: Bits::new(n as usize),
            uses,
            concls: FastMap::default(),
            renamings: 0,
            joins: 0,
        };
        // the left half of a cut is no step of its own
        let mut inside = Bits::new(n as usize);
        for &i in plan.cuts.keys() {
            inside.set(p.arg(i, 0));
        }
        for i in (0..n).filter(|&i| !inside.get(i)) {
            plan.inference(p, i);
        }
        for x in &o.named {
            plan.want(p, x.0);
        }
        for x in &o.typedef_premises {
            plan.want(p, x.1);
        }
        plan
    }

    fn inference(&mut self, p: &mut Proof, i: Thm) {
        let rule = p.rule(i);
        if rule == Rule::Inst {
            return self.inst(p, i);
        }
        if !is_join(rule) {
            for j in p.premises(i).to_vec() {
                self.want(p, j);
            }
            return;
        }
        let (join, a, b) = match self.cuts.get(&i) {
            Some(&(fact, th)) => (Join::Cut, fact, th),
            None => (Join::Rule(rule), p.arg(i, 0), p.arg(i, 1)),
        };
        if !self.lift(p, i, join, a, b) {
            self.want(p, a);
            self.want(p, b);
        }
    }

    fn inst(&mut self, p: &mut Proof, i: Thm) {
        let h = p.arg(i, 0);
        let (user, piece) = (self.vars.piece(i), self.vars.piece(h));
        let given: FastMap<Tm, Tm> = p.pairs(i).into_iter().collect();
        let mut values = vec![];
        for x in free_vars(p, h) {
            let v = self.vars.var(p, piece, x);
            let t = given.get(&x).copied().unwrap_or(x);
            let t = p.alpha(t);
            values.push((v, self.vars.unique_term(p, user, t)));
        }
        let new = if self.can_move(h) {
            let Some(inner) = self.pending.remove(&h) else { return };
            let composed = inner.values.into_iter().map(|(v, t)| (v, value(p, &self.vars, &values, t))).collect();
            Pending { general: inner.general, values: composed }
        } else {
            self.want(p, h);
            Pending { general: h, values }
        };
        self.pending.insert(i, new);
    }

    /// Is `i` a pending INST that nothing else needs?
    fn can_move(&self, i: Thm) -> bool {
        self.pending.contains_key(&i) && self.uses[i as usize] == 1 && !self.wanted.get(i)
    }

    /// Theorem `i` itself is needed.
    fn want(&mut self, p: &mut Proof, i: Thm) {
        if !self.wanted.add(i) {
            return;
        }
        let Some(pending) = self.pending.get(&i) else { return };
        let mut pairs = Pairs::new();
        for &(v, t) in &pending.values {
            let Some(w) = self.vars.of_unique(t) else { return };
            let (v, w) = (self.vars.class(v), self.vars.class(w));
            if v != w {
                pairs.push((v, w));
            }
        }
        let Some(a) = self.piece(p, pending.general) else { return };
        let b = self.vars.piece(i);
        let b = self.vars.joined(b);
        if self.vars.compatible(a, b, &pairs) {
            self.vars.join(a, b, &pairs);
            self.renamings += 1;
        }
    }

    /// The piece of a theorem with variables.
    fn piece(&mut self, p: &mut Proof, g: General) -> Option<Thm> {
        let piece = match g.checked_sub(self.originals) {
            Some(s) => self.steps[s as usize].piece?,
            None if is_open(p, g) => self.vars.piece(g),
            None => return None,
        };
        Some(self.vars.joined(piece))
    }

    fn concl(&mut self, p: &mut Proof, g: General) -> Tm {
        if let Some(s) = g.checked_sub(self.originals) {
            return self.steps[s as usize].concl;
        }
        if let Some(&c) = self.concls.get(&g) {
            return c;
        }
        let (piece, c) = (self.vars.piece(g), p.sequent(g).1);
        let c = self.vars.unique_term(p, piece, c);
        self.concls.insert(g, c);
        c
    }

    fn hyps(&mut self, p: &mut Proof, g: General) -> Vec<Tm> {
        if let Some(s) = g.checked_sub(self.originals) {
            return self.steps[s as usize].hyps.clone();
        }
        let piece = self.vars.piece(g);
        let h = p.hyps(p.hyps_id(g)).to_vec();
        h.into_iter().map(|t| self.vars.unique_term(p, piece, t)).collect()
    }

    /// Moves the pending INST of the premises `a` and `b` behind inference
    /// `i`: of both, or of one if the other has no variables. (Past a theorem
    /// with variables it would save nothing, and these variables would need
    /// other names more often.)
    fn lift(&mut self, p: &mut Proof, i: Thm, join: Join, a: Thm, b: Thm) -> bool {
        if !self.can_move(a) && !self.can_move(b) {
            return false;
        }
        let get = |s: &Self, i| s.pending.get(&i).map(|x| (x.general, x.values.clone()));
        let (sa, sb) = (get(self, a), get(self, b));
        let alone = |x| Side { general: x, values: None };
        if let (Some(x), Some(y)) = (&sa, &sb) {
            if self.join(p, i, join, [a, b], Side { general: x.0, values: Some(&x.1) }, Side { general: y.0, values: Some(&y.1) }) {
                return true;
            }
        }
        if let Some(x) = sa.filter(|_| self.can_move(a) && !is_open(p, b)) {
            if self.join(p, i, join, [a, b], Side { general: x.0, values: Some(&x.1) }, alone(b)) {
                self.want(p, b);
                return true;
            }
        }
        if let Some(y) = sb.filter(|_| self.can_move(b) && !is_open(p, a)) {
            if self.join(p, i, join, [a, b], alone(a), Side { general: y.0, values: Some(&y.1) }) {
                self.want(p, a);
                return true;
            }
        }
        false
    }

    /// Applies a rule to general theorems, if they fit after identifying
    /// variables; the result is pending for `i`. `original`: the premises.
    fn join(&mut self, p: &mut Proof, i: Thm, join: Join, original: [Thm; 2], a: Side, b: Side) -> bool {
        let (ca, cb) = (self.concl(p, a.general), self.concl(p, b.general));
        let (mut ha, mut hb) = (self.hyps(p, a.general), self.hyps(p, b.general));
        let mut pairs = Pairs::new();
        let concl = match join {
            Join::Rule(Rule::Comb) => {
                let (Some((f, g)), Some((x, y))) = (p.dest_eq(ca), p.dest_eq(cb)) else { return false };
                let (l, r) = (p.app(f, x), p.app(g, y));
                p.eq(l, r)
            }
            Join::Rule(Rule::Trans) => {
                let (Some((l, m)), Some((n, r))) = (p.dest_eq(ca), p.dest_eq(cb)) else { return false };
                if !unify(p, &mut self.vars, m, n, &mut pairs) {
                    return false;
                }
                p.eq(l, r)
            }
            Join::Rule(Rule::EqMp) => {
                let Some((l, r)) = p.dest_eq(ca) else { return false };
                if !unify(p, &mut self.vars, l, cb, &mut pairs) {
                    return false;
                }
                r
            }
            Join::Rule(Rule::Deduct) => {
                let instance = self.concl(p, original[1]);
                if !self.discharge(p, &mut ha, &a, cb, instance, &mut pairs) {
                    return false;
                }
                let mut other = Pairs::new();
                let instance = self.concl(p, original[0]);
                if !self.discharge(p, &mut hb, &b, ca, instance, &mut other) {
                    return false;
                }
                pairs.extend(other.into_iter().map(|(y, x)| (x, y)));
                p.eq(ca, cb)
            }
            Join::Cut => {
                let instance = self.concl(p, original[0]);
                if !self.discharge(p, &mut hb, &b, ca, instance, &mut pairs) {
                    return false;
                }
                pairs.iter_mut().for_each(|x| *x = (x.1, x.0));
                cb
            }
            Join::Rule(_) => return false,
        };
        let (pa, pb) = (self.piece(p, a.general), self.piece(p, b.general));
        match (pa, pb) {
            (Some(x), Some(y)) if self.vars.compatible(x, y, &pairs) => {}
            (Some(_), Some(_)) => return false,
            _ if !pairs.is_empty() => return false,
            _ => {}
        }
        let premises = [a.general, b.general];
        let Some(mut values) = self.merge_values(p, a, b, &pairs) else { return false };
        if let (Some(x), Some(y)) = (pa, pb) {
            self.vars.join(x, y, &pairs);
        }
        let hyps: Vec<Tm> = {
            ha.append(&mut hb);
            ha.sort_unstable();
            ha.dedup();
            ha
        };
        // variables that are gone need no value; a few may stay by mistake
        let filter = hyps.iter().fold(p.var_filter(concl), |f, &h| f | p.var_filter(h));
        values.retain(|v| p.var_filter(self.vars.unique(v.0)) & filter != 0);
        let general = self.originals + self.steps.len() as u32;
        self.steps.push(Step { join, premises, concl, hyps, piece: pb.or(pa), instead_of: i });
        self.pending.insert(i, Pending { general, values });
        self.joins += 1;
        true
    }

    /// Does `th`, with the final names, say what the plan says of `g`, or
    /// more?
    pub fn expects(&mut self, p: &mut Proof, g: General, th: Thm) -> bool {
        let concl = self.concl(p, g);
        let hyps = self.hyps(p, g);
        let concl = self.vars.rename(p, concl);
        let hyps: Vec<Tm> = hyps.into_iter().map(|h| self.vars.rename(p, h)).collect();
        let (h, c) = p.sequent(th);
        c == concl && p.hyps(h).iter().all(|h| hyps.contains(h))
    }

    /// Removes the hypotheses whose value is `instance`. In the general
    /// theorem they must be `general`, up to identifying variables.
    fn discharge(&mut self, p: &mut Proof, hyps: &mut Vec<Tm>, side: &Side, general: Tm, instance: Tm, pairs: &mut Pairs) -> bool {
        let mut kept = vec![];
        for &h in hyps.iter() {
            let v = match side.values {
                Some(values) => value(p, &self.vars, values, h),
                None => h,
            };
            if v != instance {
                kept.push(h);
            } else if !unify(p, &mut self.vars, h, general, pairs) {
                return false;
            }
        }
        *hyps = kept;
        true
    }

    /// The values of both sides together; None if a class of variables would
    /// get two of them.
    fn merge_values(&mut self, p: &mut Proof, a: Side, b: Side, pairs: &Pairs) -> Option<Values> {
        let to: FastMap<Var, Var> = pairs.iter().copied().collect();
        let mut known: FastMap<Var, Tm> = FastMap::default();
        let mut all = vec![];
        for s in [a, b] {
            let own: Values;
            let values = match s.values {
                Some(v) => v,
                None => {
                    let piece = self.vars.piece(s.general);
                    let vars: Vec<Var> = free_vars(p, s.general).into_iter().map(|x| self.vars.var(p, piece, x)).collect();
                    own = vars.into_iter().map(|v| (v, self.vars.unique(v))).collect();
                    &own
                }
            };
            for &(v, t) in values {
                let class = self.vars.class(v);
                let class = to.get(&class).copied().unwrap_or(class);
                if *known.entry(class).or_insert(t) != t {
                    return None;
                }
                all.push((v, t));
            }
        }
        all.sort_unstable();
        all.dedup();
        Some(all)
    }
}

/// Connects the inferences of each piece, and finds the variables of the
/// fixed ones.
fn pieces(p: &mut Proof, o: &Outline) -> Variables {
    let n = p.len();
    let mut fixed = vec![];
    let mut pieces = Classes::new(n);
    for i in 0..n {
        let rule = p.rule(i);
        if is_join(rule) || rule == Rule::Abs {
            for j in p.premises(i).to_vec() {
                if is_open(p, j) {
                    pieces.union(j, i);
                }
            }
        }
        if matches!(rule, Rule::InstType | Rule::TypeDef | Rule::TypeDefRep | Rule::Given) {
            fixed.push(i);
            fixed.extend(o.premises(p, i));
        }
    }
    fixed.extend(o.named.iter().map(|x| x.0));
    let mut fixed_pieces = Bits::new(n as usize);
    for i in fixed {
        fixed_pieces.set(pieces.find(i));
    }
    let mut vars = Variables::new(pieces, fixed_pieces);
    for i in 0..n {
        let piece = vars.piece(i);
        if !vars.is_fixed(piece) || is_join(p.rule(i)) {
            continue; // the variables of a join are those of its premises
        }
        let mut new = vec![];
        match p.rule(i) {
            Rule::Refl | Rule::Assume | Rule::Beta | Rule::Abs => {
                for t in p.term_args(i).to_vec() {
                    let t = p.alpha(t);
                    p.free_vars(t, &mut new);
                }
            }
            Rule::Inst => {
                let pairs = p.pairs(i);
                for &(_, t) in &pairs {
                    let t = p.alpha(t);
                    p.free_vars(t, &mut new);
                }
                new.extend(free_vars(p, p.arg(i, 0)).into_iter().filter(|x| pairs.iter().all(|q| q.0 != *x)));
            }
            _ => new = free_vars(p, i),
        }
        for x in new {
            vars.var(p, piece, x);
        }
    }
    vars
}
