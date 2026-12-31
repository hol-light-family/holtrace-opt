//! First-order unification of the premises of a rule.
//!
//! The premises have separate metavariables. Instead of renaming them
//! apart, every term is paired with the *side* it comes from, and a
//! metavariable of side s is a different variable from the one with the
//! same number on side t.
//!
//! Bound variables are de Bruijn indices and metavariables stand for closed
//! terms only, so this is plain first-order unification. `lemmas` calls it
//! on premises that have a common instance (the theorems in the proof), hence
//! it cannot fail there. `cut` uses general theorems of other examples, which
//! may not fit; then it does fail, and types are compared for that case.
//!
//! Cost: the pairs of subterms that were compared are remembered, so
//! unification is quadratic in the number of distinct subterms at worst and
//! linear in practice. Resolving costs a step for each subterm that changes.

use super::tools::{Metas, StampMap};
use inspect::util::{Memo, NONE};
use inspect::{Proof, Term, Terms, Tm, Ty};

/// The two premises, and auxiliary metavariables of the rule itself.
pub const FIRST: u8 = 0;
pub const SECOND: u8 = 1;
pub const RULE: u8 = 2;
const SIDES: usize = 3;

/// A term with the side its metavariables belong to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sided {
    pub side: u8,
    pub term: Tm,
}

pub fn on(side: u8, term: Tm) -> Sided {
    Sided { side, term }
}

/// A metavariable of a premise (or of the rule) that a new metavariable
/// stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Origin {
    pub side: u8,
    pub index: u32,
}

/// The premises cannot be unified, or the result is too large.
#[derive(Debug)]
pub struct Failed;

#[derive(Default)]
pub struct Unifier {
    bindings: [Vec<Option<Sided>>; SIDES],
    /// pairs of terms that were unified already; the value has one bit for
    /// each pair of sides
    equal: Memo,

    values: [Vec<Tm>; SIDES],
    resolved: [StampMap; SIDES],
    /// Bloom filters of the metavariables that do not stay as they are
    changed: [u64; SIDES],
    /// what the unbound metavariables became
    pub fresh: Vec<Tm>,
    pub origins: Vec<Origin>,
    /// steps left for `resolve`
    pub budget: u64,
    /// may other metavariables than those with a number appear?
    hide_fresh: bool,
    hidden: u32,
}

impl Unifier {
    /// Starts with unbound metavariables, `counts[s]` of them on side s.
    pub fn start(&mut self, counts: [usize; SIDES]) {
        for (b, n) in self.bindings.iter_mut().zip(counts) {
            b.clear();
            b.resize(n, None);
        }
        self.equal.reset();
    }

    pub fn bind(&mut self, side: u8, index: usize, to: Sided) {
        self.bindings[side as usize][index] = Some(to);
    }

    #[inline]
    fn binding(&self, m: Metas, t: &Terms, x: Sided) -> (Option<usize>, Option<Sided>) {
        let i = m.index(t, x.term);
        (i, i.and_then(|i| self.bindings[x.side as usize][i]))
    }

    /// Follows bindings; also returns the number if the end is an unbound
    /// metavariable.
    fn follow(&self, m: Metas, t: &Terms, mut x: Sided) -> (Sided, Option<usize>) {
        loop {
            match self.binding(m, t, x) {
                (_, Some(to)) => x = to,
                (i, None) => return (x, i),
            }
        }
    }

    pub fn unify(&mut self, t: &Terms, m: Metas, a: Sided, b: Sided) -> Result<(), Failed> {
        let (mut a, mut b) = (a, b);
        loop {
            let (va, vb);
            (a, va) = self.follow(m, t, a);
            (b, vb) = self.follow(m, t, b);
            if a.term == b.term && (a.side == b.side || !t.has_vars(a.term)) {
                return Ok(());
            }
            if (va.is_some() || vb.is_some()) && t.type_of(a.term) != t.type_of(b.term) {
                return Err(Failed);
            }
            if let Some(i) = va {
                self.bind(a.side, i, b);
                return Ok(());
            }
            if let Some(i) = vb {
                self.bind(b.side, i, a);
                return Ok(());
            }
            let bit = 1 << (a.side as usize * SIDES + b.side as usize);
            let known = self.equal.get(a.term, b.term).unwrap_or(0);
            if known & bit != 0 {
                return Ok(());
            }
            self.equal.put(a.term, b.term, known | bit);
            match (t.term(a.term), t.term(b.term)) {
                (Term::App { fun: f, arg: x }, Term::App { fun: g, arg: y }) => {
                    self.unify(t, m, on(a.side, f), on(b.side, g))?;
                    (a.term, b.term) = (x, y);
                }
                (Term::Lam { body: x, ty: y }, Term::Lam { body: z, ty: w }) if y == w => (a.term, b.term) = (x, z),
                // variables of the proof itself count as constants
                (x, y) if x == y => return Ok(()),
                _ => return Err(Failed),
            }
        }
    }

    fn start_resolving(&mut self, budget: u64) {
        for (v, b) in self.values.iter_mut().zip(&self.bindings) {
            v.clear();
            v.resize(b.len(), NONE);
        }
        self.resolved.iter_mut().for_each(StampMap::reset);
        self.changed = [u64::MAX; SIDES];
        self.fresh.clear();
        self.origins.clear();
        self.budget = budget;
        (self.hide_fresh, self.hidden) = (false, 0);
    }

    /// Prepares `resolve` for the terms `roots`. The unbound metavariables in
    /// them get the numbers from 0. `vars`: the metavariables of the
    /// premises.
    ///
    /// Those of the premise with the larger terms keep their numbers as far
    /// as they are small enough, and the others fill the gaps. So the parts of
    /// a large statement that a rule leaves alone stay the same terms and
    /// need not be built or even looked at again.
    pub fn number(&mut self, t: &mut Proof, m: Metas, roots: &[Sided], vars: [&[Tm]; 2], budget: u64) -> Result<(), Failed> {
        self.start_resolving(budget);
        let mut found = Appearing { unbound: vec![], waiting: [0, 0, u64::MAX], users: [[0; 64]; 2] };
        for (side, vars) in vars.iter().enumerate() {
            for &v in *vars {
                found.waiting[side] |= t.var_filter(v);
                found.users[side][t.var_filter(v).trailing_zeros() as usize] += 1;
            }
        }
        for &x in roots {
            self.find_unbound(t, m, x, &mut found);
        }
        self.resolved.iter_mut().for_each(StampMap::reset);
        let n = found.unbound.len();
        if n >= super::tools::MAX_METAS as usize {
            return Err(Failed);
        }
        let size = |side: u8| roots.iter().filter(|x| x.side == side).map(|x| t.tree_size(x.term) as u64).sum::<u64>();
        let keep = if size(SECOND) > size(FIRST) { SECOND } else { FIRST };
        self.fresh.resize(n, NONE);
        self.origins.resize(n, Origin { side: keep, index: 0 });
        for &(o, v) in found.unbound.iter().filter(|x| x.0.side == keep && (x.0.index as usize) < n) {
            self.fresh[o.index as usize] = v;
            self.origins[o.index as usize] = o;
            self.set_value(o, v);
        }
        let mut next = 0;
        for &(o, v) in &found.unbound {
            if self.values[o.side as usize][o.index as usize] != NONE {
                continue;
            }
            while self.fresh[next] != NONE {
                next += 1;
            }
            let ty = t.type_of(v);
            let v = m.var(t, next as u32, ty);
            self.fresh[next] = v;
            self.origins[next] = o;
            self.set_value(o, v);
        }
        self.find_changed(t, vars);
        Ok(())
    }

    /// Lists the unbound metavariables in `x` with all bindings applied.
    fn find_unbound(&mut self, t: &Terms, m: Metas, x: Sided, found: &mut Appearing) {
        let side = x.side as usize;
        if t.var_filter(x.term) & found.waiting[side] == 0 || !self.resolved[side].add(x.term) {
            return;
        }
        match t.term(x.term) {
            Term::Var { .. } => {
                let (i, to) = self.binding(m, t, x);
                let Some(i) = i else { return };
                if side < 2 {
                    // nothing to find in terms where all is found
                    let bit = t.var_filter(x.term).trailing_zeros() as usize;
                    found.users[side][bit] -= 1;
                    if found.users[side][bit] == 0 {
                        found.waiting[side] &= !(1 << bit);
                    }
                }
                match to {
                    Some(to) => self.find_unbound(t, m, to, found),
                    None => found.unbound.push((Origin { side: x.side, index: i as u32 }, x.term)),
                }
            }
            Term::App { fun, arg } => {
                self.find_unbound(t, m, on(x.side, fun), found);
                self.find_unbound(t, m, on(x.side, arg), found);
            }
            Term::Lam { body, .. } => self.find_unbound(t, m, on(x.side, body), found),
            _ => {}
        }
    }

    /// Lets `resolve` go on with other terms. Metavariables that were not in
    /// `roots` become ordinary variables h0, h1, ..
    pub fn hide_fresh(&mut self, t: &Terms, vars: [&[Tm]; 2]) {
        self.hide_fresh = true;
        self.budget = u64::MAX;
        self.find_changed(t, vars);
    }

    /// Finds out which metavariables stay as they are, so that `resolve` can
    /// leave out terms without others.
    fn find_changed(&mut self, t: &Terms, vars: [&[Tm]; 2]) {
        for (side, vars) in vars.into_iter().enumerate() {
            let stays = |i: usize, v: Tm| self.bindings[side][i].is_none() && self.values[side][i] == v;
            self.changed[side] = vars.iter().enumerate().filter(|&(i, &v)| !stays(i, v)).fold(0, |f, (_, &v)| f | t.var_filter(v));
        }
    }

    fn set_value(&mut self, o: Origin, value: Tm) {
        self.values[o.side as usize][o.index as usize] = value;
    }

    /// The term with all bindings applied. `Err` when the budget is used up.
    pub fn resolve(&mut self, t: &mut Proof, m: Metas, x: Sided) -> Result<Tm, Failed> {
        let side = x.side as usize;
        if t.var_filter(x.term) & self.changed[side] == 0 {
            return Ok(x.term);
        }
        if let Some(r) = self.resolved[side].get(x.term) {
            return Ok(r);
        }
        self.budget = self.budget.checked_sub(1).ok_or(Failed)?;
        let r = match t.term(x.term) {
            Term::Var { ty, .. } => match self.binding(m, t, x) {
                (_, Some(to)) => self.resolve(t, m, to)?,
                (None, None) => x.term,
                (Some(i), None) if self.values[side][i] == NONE => self.make_hidden(t, Origin { side: x.side, index: i as u32 }, ty)?,
                (Some(i), None) => self.values[side][i],
            },
            Term::App { fun, arg } => {
                let f = self.resolve(t, m, on(x.side, fun))?;
                let a = self.resolve(t, m, on(x.side, arg))?;
                t.app(f, a)
            }
            Term::Lam { ty, body } => {
                let b = self.resolve(t, m, on(x.side, body))?;
                t.lam(ty, b)
            }
            _ => x.term,
        };
        self.resolved[side].set(x.term, r);
        Ok(r)
    }

    fn make_hidden(&mut self, t: &mut Proof, o: Origin, ty: Ty) -> Result<Tm, Failed> {
        assert!(self.hide_fresh, "all metavariables have numbers");
        let name = t.name(&format!("h{}", self.hidden));
        self.hidden += 1;
        let v = t.var(name, ty);
        self.set_value(o, v);
        Ok(v)
    }
}

/// The unbound metavariables found so far, in order of appearance.
struct Appearing {
    unbound: Vec<(Origin, Tm)>,
    /// Bloom filters of the metavariables that were not met yet
    waiting: [u64; SIDES],
    /// for each premise and each bit: how many of these have this bit
    users: [[u32; 64]; 2],
}
