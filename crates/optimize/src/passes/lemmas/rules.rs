//! The inference rules on general statements: from the most general theorems
//! of the premises to the most general theorem of the conclusion.
//!
//! This is condensed detachment for HOL's rules. Two applications of a rule
//! get the same general conclusion if their premises have the same general
//! theorems and a few facts about the instances agree, which
//! [`Rules::distinguish`] and [`Rules::abs_key`] put into a key:
//! - which hypotheses DEDUCT_ANTISYM_RULE removes;
//! - where the variable of ABS occurs, down to the largest subterms without it;
//! - the type of an equation whose general form is only a variable;
//! - with many variables, which of them have equal values (such variables are
//!   identified; this only makes the theorem less general).

use super::tools::*;
use super::unify::*;
use inspect::util::{chain, FastMap, NONE};
use inspect::{Proof, Rule, Term, Terms, Tm, Ty};

/// A premise: its most general theorem and the instance that is used.
#[derive(Clone, Copy)]
pub struct Premise<'a> {
    pub general: Tm,
    pub hyps: &'a [Tm],
    pub vars: &'a [Tm],
    /// the values of `vars` that give the instance
    pub values: &'a [Tm],
    /// conclusion of the instance
    pub concl: Tm,
}

/// A most general theorem, with the origin of its metavariables.
#[derive(Default, Debug)]
pub struct Conclusion {
    pub general: Tm,
    pub hyps: Vec<Tm>,
    pub vars: Vec<Tm>,
    pub origins: Vec<Origin>,
}

/// The two sides of both premises, as far as they are equations.
#[derive(Clone, Copy)]
pub struct Sides([Sided; 4]);

pub struct Rules {
    pub metas: Metas,
    pub unifier: Unifier,
    pub loose: Loose,
    pub check: InstanceCheck,
    pub subst: Substitution,
    /// hypotheses that DEDUCT_ANTISYM_RULE removes, of both premises
    removed: [Vec<bool>; 2],
    /// for each value of both premises the position of the first equal one
    first_equal: Vec<u32>,
    first_at: StampMap,
    /// above this many metavariables, those with equal values are identified
    pub merge_above: usize,
    shapes: FastMap<Tm, (u64, u32)>,
    /// the variable that ABS binds, in general statements
    binder: inspect::Name,
}

impl Rules {
    pub fn new(t: &mut Proof) -> Self {
        Rules {
            metas: Metas::new(t),
            unifier: Unifier::default(),
            loose: Loose::default(),
            check: InstanceCheck::default(),
            subst: Substitution::default(),
            removed: Default::default(),
            first_equal: vec![],
            first_at: StampMap::default(),
            merge_above: 24,
            shapes: FastMap::default(),
            binder: t.name("\nbinder"),
        }
    }

    // ---- rules with two premises ----

    fn merges(&self, a: &Premise, b: &Premise) -> bool {
        a.vars.len() + b.vars.len() > self.merge_above
    }

    /// Adds to the key `h` what the general conclusion depends on besides
    /// the classes of the premises.
    pub fn distinguish(&mut self, t: &Terms, rule: Rule, a: &Premise, b: &Premise, mut h: u64) -> u64 {
        if rule == Rule::Deduct {
            self.find_removed(t, a, b);
            h = self.removed.iter().flatten().fold(h, |h, &r| chain(h, r as u64));
        } else {
            for (p, split) in [(a, true), (b, rule != Rule::EqMp)] {
                if split && t.dest_eq(p.general).is_none() {
                    h = chain(h, 0x7777 + operand_type(t, p.concl) as u64);
                }
            }
        }
        if self.merges(a, b) {
            self.find_equal(a, b);
            h = self.first_equal.iter().fold(h, |h, &i| chain(h, i as u64));
        }
        h
    }

    fn find_removed(&mut self, t: &Terms, a: &Premise, b: &Premise) {
        for (list, p, other) in [(0, a, b), (1, b, a)] {
            self.removed[list].clear();
            for &h in p.hyps {
                let removed = self.check.holds(t, self.metas, h, p.values, other.concl);
                self.removed[list].push(removed);
            }
        }
    }

    fn find_equal(&mut self, a: &Premise, b: &Premise) {
        self.first_at.reset();
        self.first_equal.clear();
        for (i, &v) in a.values.iter().chain(b.values).enumerate() {
            let first = self.first_at.get(v).unwrap_or(i as u32);
            if first == i as u32 {
                self.first_at.set(v, first);
            }
            self.first_equal.push(first);
        }
    }

    /// Unifies the premises as the rule asks for.
    pub fn unify(&mut self, t: &mut Proof, rule: Rule, a: &Premise, b: &Premise) -> Result<Sides, Failed> {
        self.unifier.start([a.vars.len(), b.vars.len(), 4]);
        if self.merges(a, b) {
            self.find_equal(a, b);
            let n = a.vars.len();
            let place = |i: usize| if i < n { (FIRST, i, a.vars[i]) } else { (SECOND, i - n, b.vars[i - n]) };
            for (i, &j) in self.first_equal.iter().enumerate() {
                if i != j as usize {
                    let ((side, at, _), (to, _, var)) = (place(i), place(j as usize));
                    self.unifier.bind(side, at, on(to, var));
                }
            }
        }
        let none = on(RULE, 0);
        let mut s = [none; 4];
        if rule == Rule::Deduct {
            self.find_removed(t, a, b);
            let removed = std::mem::take(&mut self.removed);
            for (list, side, p, other) in [(&removed[0], FIRST, a, b), (&removed[1], SECOND, b, a)] {
                for (&h, _) in p.hyps.iter().zip(list).filter(|x| *x.1) {
                    self.unifier.unify(t, self.metas, on(side, h), on(1 - side, other.general))?;
                }
            }
            self.removed = removed;
            return Ok(Sides(s));
        }
        (s[0], s[1]) = self.split(t, FIRST, a)?;
        if rule == Rule::EqMp {
            self.unifier.unify(t, self.metas, s[0], on(SECOND, b.general))?;
        } else {
            (s[2], s[3]) = self.split(t, SECOND, b)?;
            if rule == Rule::Trans {
                self.unifier.unify(t, self.metas, s[1], s[2])?;
            }
        }
        Ok(Sides(s))
    }

    /// Both sides of a premise that is an equation. If the general form is
    /// only a variable, it is bound to `?l = ?r`.
    fn split(&mut self, t: &mut Proof, side: u8, p: &Premise) -> Result<(Sided, Sided), Failed> {
        if let Some((l, r)) = t.dest_eq(p.general) {
            return Ok((on(side, l), on(side, r)));
        }
        let ty = operand_type(t, p.concl);
        let first = 2 * side as u32;
        let (l, r) = (self.metas.var(t, first, ty), self.metas.var(t, first + 1, ty));
        let e = t.eq(l, r);
        self.unifier.unify(t, self.metas, on(side, p.general), on(RULE, e))?;
        Ok((on(RULE, l), on(RULE, r)))
    }

    /// The most general conclusion after [`unify`](Self::unify), with new
    /// metavariables. Fails if more than `budget` subterms change.
    pub fn conclude(&mut self, t: &mut Proof, rule: Rule, s: Sides, a: &Premise, b: &Premise, budget: u64) -> Result<Conclusion, Failed> {
        let m = self.metas;
        let u = &mut self.unifier;
        let Sides([l1, r1, l2, r2]) = s;
        let mut roots = match rule {
            Rule::Comb => vec![l1, l2, r1, r2],
            Rule::EqMp => vec![r1],
            Rule::Trans => vec![l1, r2],
            Rule::Deduct => vec![on(FIRST, a.general), on(SECOND, b.general)],
            _ => unreachable!("not a rule with two premises"),
        };
        for (side, p) in [(FIRST, a), (SECOND, b)] {
            let stays = |i: usize| rule != Rule::Deduct || !self.removed[side as usize][i];
            roots.extend(p.hyps.iter().enumerate().filter(|x| stays(x.0)).map(|x| on(side, *x.1)));
        }
        u.number(t, m, &roots, [a.vars, b.vars], budget)?;
        let mut parts = Vec::with_capacity(roots.len());
        for &x in &roots {
            parts.push(u.resolve(t, m, x)?);
        }
        let (general, mut hyps) = match rule {
            Rule::Comb => {
                let (l, r) = (t.app(parts[0], parts[1]), t.app(parts[2], parts[3]));
                (t.eq(l, r), parts.split_off(4))
            }
            Rule::EqMp => (parts[0], parts.split_off(1)),
            _ => (t.eq(parts[0], parts[1]), parts.split_off(2)),
        };
        sort_set(&mut hyps);
        Ok(Conclusion { general, hyps, vars: std::mem::take(&mut u.fresh), origins: std::mem::take(&mut u.origins) })
    }

    /// The values of both premises' metavariables in the conclusion that was
    /// made last. Those that do not occur in it become variables h0, h1, ..
    pub fn patterns(&mut self, t: &mut Proof, a: &Premise, b: &Premise) -> [Vec<Tm>; 2] {
        self.unifier.hide_fresh(t, [a.vars, b.vars]);
        let mut of =
            |side, p: &Premise| p.vars.iter().map(|&v| self.unifier.resolve(t, self.metas, on(side, v)).expect("no limit")).collect();
        [of(FIRST, a), of(SECOND, b)]
    }

    // ---- ABS ----

    /// Which values of the premise contain `v`, and how. None if the
    /// surroundings of `v` are larger than `limit`.
    pub fn abs_key(&mut self, t: &mut Proof, v: Tm, p: &Premise, limit: u32, mut h: u64) -> Option<u64> {
        for (j, &x) in p.values.iter().enumerate() {
            if t.is_free(v, x) {
                let body = lam_body(t, v, x);
                let (shape, size) = self.shape(t, body);
                if size > limit {
                    return None;
                }
                h = chain(chain(h, j as u64), shape);
            }
        }
        Some(h)
    }

    /// ABS on the general premise. `vars[i]` gets the value `values[i]` in
    /// this instance. The result also says what the premise's metavariables
    /// become: patterns in which `#0` is the bound variable. None if the
    /// premise is not an equation in general form.
    pub fn abs(&mut self, t: &mut Proof, v: Tm, p: &Premise) -> Option<(Conclusion, Vec<Tm>)> {
        let ty = t.type_of(v);
        let bound = t.var(self.binder, ty);
        let (patterns, values) = self.abs_patterns(t, v, p)?;
        let mut vars = vec![];
        for (i, &x) in values.iter().enumerate() {
            let y = t.type_of(x);
            vars.push(self.metas.var(t, i as u32, y));
        }
        let mut opened = vec![];
        for &x in &patterns {
            opened.push(if self.loose.closed(t, x) { x } else { t.open(x, bound) });
        }
        self.subst.start_with(t, p.vars, &opened);
        let c = self.subst.apply(t, p.general);
        let hyps = self.subst.apply_set(t, p.hyps);
        let (l, r) = t.dest_eq(c)?;
        if hyps.iter().any(|&h| t.is_free(bound, h)) {
            return None;
        }
        let (l, r) = (t.close(bound, l), t.close(bound, r));
        let general = t.eq(l, r);
        Some((Conclusion { general, hyps, vars, origins: vec![] }, patterns))
    }

    /// The patterns of the premise's values around `v`, and the values of
    /// the metavariables in them. None if there are too many.
    fn abs_patterns(&mut self, t: &mut Proof, v: Tm, p: &Premise) -> Option<(Vec<Tm>, Vec<Tm>)> {
        let (parts, bodies) = self.abs_parts(t, v, p.values);
        if parts.len() > MAX_METAS as usize {
            return None;
        }
        let places = places(p.values.len(), &parts);
        let mut values = vec![NONE; parts.len()];
        for (&at, part) in places.iter().zip(&parts) {
            values[at as usize] = part.1;
        }
        let mut places = places.into_iter();
        let mut patterns = vec![];
        for (&var, body) in p.vars.iter().zip(bodies) {
            patterns.push(match body {
                Some(body) => self.pattern(t, body, &mut places),
                None => {
                    let y = t.type_of(var);
                    self.metas.var(t, places.next()?, y)
                }
            });
        }
        Some((patterns, values))
    }

    /// The values of the general theorem of ABS for another instance.
    pub fn abs_values(&mut self, t: &mut Proof, v: Tm, values: &[Tm], out: &mut Vec<Tm>) {
        let (parts, _) = self.abs_parts(t, v, values);
        out.resize(parts.len(), NONE);
        for (at, part) in places(values.len(), &parts).into_iter().zip(&parts) {
            out[at as usize] = part.1;
        }
    }

    /// The parts of the values that do not depend on `v`, each with the
    /// position of its value, and the values that do, with `v` as `#0`.
    #[allow(clippy::type_complexity)]
    fn abs_parts(&mut self, t: &mut Proof, v: Tm, values: &[Tm]) -> (Vec<(u32, Tm)>, Vec<Option<Tm>>) {
        let (mut parts, mut bodies, mut found) = (vec![], vec![], vec![]);
        for (i, &x) in values.iter().enumerate() {
            let body = t.is_free(v, x).then(|| lam_body(t, v, x));
            found.clear();
            match body {
                Some(body) => self.holes(t, body, &mut found),
                None => found.push(x),
            }
            parts.extend(found.iter().map(|&x| (i as u32, x)));
            bodies.push(body);
        }
        (parts, bodies)
    }

    // ---- BETA ----

    /// A key for `(\. body) v`, or None if the body is larger than `limit`.
    pub fn beta_key(&mut self, t: &Terms, ty: Ty, body: Tm, limit: u32) -> Option<u64> {
        let (shape, size) = self.shape(t, body);
        (size <= limit).then(|| chain(chain(3, ty as u64), shape))
    }

    /// |- (\. pattern) ?0 = pattern[?0], and the values of the metavariables.
    pub fn beta(&mut self, t: &mut Proof, redex: Tm) -> Conclusion {
        let (ty, body, arg) = dest_redex(t, redex);
        let mut values = vec![arg];
        self.holes(t, body, &mut values);
        let p = self.pattern(t, body, &mut (1..));
        let mut vars = vec![];
        for (i, &x) in values.iter().enumerate() {
            let y = t.type_of(x);
            vars.push(self.metas.var(t, i as u32, y));
        }
        let f = t.lam(ty, p);
        let (l, r) = (t.app(f, vars[0]), t.open(p, vars[0]));
        Conclusion { general: t.eq(l, r), hyps: vec![], vars, origins: vec![] }
    }

    pub fn beta_values(&mut self, t: &Terms, redex: Tm, out: &mut Vec<Tm>) {
        let (_, body, arg) = dest_redex(t, redex);
        out.push(arg);
        self.holes(t, body, out);
    }

    // ---- terms around a bound variable ----

    /// Hash and tree size of a term with loose bound variables, in which
    /// every largest closed subterm counts as one leaf.
    fn shape(&mut self, t: &Terms, x: Tm) -> (u64, u32) {
        if self.loose.closed(t, x) {
            return (chain(11, t.type_of(x) as u64), 1);
        }
        if let Some(&r) = self.shapes.get(&x) {
            return r;
        }
        let r = match t.term(x) {
            Term::Bound { index, ty } => (chain(chain(12, index as u64), ty as u64), 1),
            Term::App { fun, arg } => {
                let ((h, m), (g, n)) = (self.shape(t, fun), self.shape(t, arg));
                (chain(chain(13, h), g), m.saturating_add(n).saturating_add(1))
            }
            Term::Lam { ty, body } => {
                let (h, n) = self.shape(t, body);
                (chain(chain(14, ty as u64), h), n.saturating_add(1))
            }
            _ => unreachable!("closed"),
        };
        self.shapes.insert(x, r);
        r
    }

    /// The term with its largest closed subterms replaced by metavariables
    /// with the given numbers.
    fn pattern(&mut self, t: &mut Proof, x: Tm, numbers: &mut impl Iterator<Item = u32>) -> Tm {
        if self.loose.closed(t, x) {
            let y = t.type_of(x);
            return self.metas.var(t, numbers.next().expect("one for each hole"), y);
        }
        match t.term(x) {
            Term::App { fun, arg } => {
                let f = self.pattern(t, fun, numbers);
                let a = self.pattern(t, arg, numbers);
                t.app(f, a)
            }
            Term::Lam { ty, body } => {
                let b = self.pattern(t, body, numbers);
                t.lam(ty, b)
            }
            _ => x,
        }
    }

    /// The closed subterms that `pattern` cuts out, in the same order.
    fn holes(&mut self, t: &Terms, x: Tm, out: &mut Vec<Tm>) {
        if self.loose.closed(t, x) {
            return out.push(x);
        }
        match t.term(x) {
            Term::App { fun, arg } => {
                self.holes(t, fun, out);
                self.holes(t, arg, out);
            }
            Term::Lam { body, .. } => self.holes(t, body, out),
            _ => {}
        }
    }
}

/// Numbers for the parts of `n` values, see `Rules::abs_parts`. The first part
/// of value i gets the number i, so that the metavariables that ABS leaves
/// alone keep their numbers. Other parts take the numbers that are left.
fn places(n: usize, parts: &[(u32, Tm)]) -> Vec<u32> {
    let first = |i: usize| i == 0 || parts[i - 1].0 != parts[i].0;
    let keeps = |i: usize| first(i) && (parts[i].0 as usize) < parts.len();
    let mut taken = vec![false; n.max(parts.len())];
    (0..parts.len()).filter(|&i| keeps(i)).for_each(|i| taken[parts[i].0 as usize] = true);
    let mut free = (0..parts.len() as u32).filter(|&i| !taken[i as usize]);
    (0..parts.len()).map(|i| if keeps(i) { parts[i].0 } else { free.next().expect("as many as parts") }).collect()
}

/// The body of `\v. x`, nameless.
pub fn lam_body(t: &mut Proof, v: Tm, x: Tm) -> Tm {
    let f = t.close(v, x);
    match t.term(f) {
        Term::Lam { body, .. } => body,
        _ => unreachable!("close makes an abstraction"),
    }
}

/// Splits the nameless term `(\. body) arg`.
pub fn dest_redex(t: &Terms, x: Tm) -> (Ty, Tm, Tm) {
    let Term::App { fun, arg } = t.term(x) else { unreachable!("not a redex") };
    let Term::Lam { ty, body } = t.term(fun) else { unreachable!("not a redex") };
    (ty, body, arg)
}

fn operand_type(t: &Terms, equation: Tm) -> Ty {
    let (l, _) = t.dest_eq(equation).expect("the premise of an equality rule is an equation");
    t.type_of(l)
}

/// The value of a metavariable of the general conclusion in the instance
/// with the premises `a` and `b`.
pub fn value_of(t: &Terms, o: Origin, a: &Premise, b: &Premise) -> Tm {
    match o.side {
        FIRST => a.values[o.index as usize],
        SECOND => b.values[o.index as usize],
        _ => {
            let (l, r) = t.dest_eq(if o.index < 2 { a.concl } else { b.concl }).expect("an equation");
            [l, r][o.index as usize % 2]
        }
    }
}
