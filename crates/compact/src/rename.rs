//! Renames variables so that equal steps look the same.
//!
//! HOL Light makes a new variable for many steps, such as `s27` for the
//! 27th state of a program. So two proofs of similar facts differ in names
//! all the way through. But a variable only has to differ from the others in
//! the statements where it occurs. This is the problem of a compiler that
//! puts many variables into few registers, and has the same solution.
//!
//! 1. Split each variable into *ranges*: a variable of a theorem and the same
//!    variable of its premises belong together. After an INST or a GEN, the
//!    name can be used again for something else.
//! 2. Give each range the first name that no other range has with which it
//!    meets in some theorem. Ranges that reach a named theorem, an axiom or
//!    a definition keep their names. EQ_MP and TRANS compare terms up to the
//!    names of bound variables; if possible, these get equal names, too, and
//!    a file need not tell the second term.
//! 3. Do all inferences again with the new names.
//!
//! The result is not trusted. The kernel computes every theorem again, and
//! the named theorems are compared with the old ones at the end.
//!
//! Cost: linear in the total size of the statements, as lists of variables,
//! where theorems with the same variables as their premises count once; and
//! a walk through each pair of terms that EQ_MP or TRANS finds equal up to
//! names.

use inspect::sets::{Set, Sets, EMPTY};
use inspect::util::{Bits, FastMap, FastSet, NONE};
use inspect::{Hyps, Proof, Result, Rule, Term, Thm, Tm, Ty, Type};
use std::cmp::Reverse;

/// The same proof with other names for variables, and its named theorems.
/// Fails if this would change one of them.
pub fn rename(p: &mut Proof, named: &[(Thm, String)]) -> Result<(Proof, Vec<(Thm, String)>)> {
    let variables = Variables::new(p);
    let names = Ranges::new(p, &variables, named).names(p);
    Copy::new(p, &names).run(named)
}

/// Which variables occur where, free or bound.
struct Variables {
    sets: Sets,
    of_term: Vec<Set>,
    /// for each theorem the variables of its statement, and these together
    /// with the variables of the arguments of its inference
    statement: Vec<Set>,
    line: Vec<Set>,
}

impl Variables {
    fn new(p: &mut Proof) -> Variables {
        // The kernel keeps no names for the variables that a hypothesis
        // binds. Take those with which it was seen first, so that they are
        // in one range with the same names in other terms.
        let mut hyps: FastMap<Hyps, Vec<Tm>> = FastMap::default();
        for i in 0..p.len() {
            let h = p.hyps_id(i);
            hyps.entry(h).or_insert_with(|| {
                let terms = p.hyps(h).to_vec();
                terms.into_iter().map(|t| p.named(t)).collect()
            });
        }
        let mut sets = Sets::default();
        let mut of_term: Vec<Set> = Vec::with_capacity(p.term_count());
        for t in 0..p.term_count() as Tm {
            of_term.push(match p.term(t) {
                Term::Var { .. } => sets.intern(&[t]),
                Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => sets.union(of_term[a as usize], of_term[b as usize]),
                // nameless terms are not used
                Term::Const { .. } | Term::Bound { .. } | Term::Lam { .. } => EMPTY,
            });
        }
        let mut union = |s: Set, terms: &[Tm]| terms.iter().fold(s, |s, &t| sets.union(s, of_term[t as usize]));
        let of_hyps: FastMap<Hyps, Set> = hyps.into_iter().map(|(h, terms)| (h, union(EMPTY, &terms))).collect();
        let (mut statement, mut line) = (vec![], vec![]);
        for i in 0..p.len() {
            let s = union(of_hyps[&p.hyps_id(i)], &[p.concl(i)]);
            statement.push(s);
            line.push(union(s, p.term_args(i)));
        }
        Variables { sets, of_term, statement, line }
    }

    /// The pairs of theorems in inference `i` that have variables in common,
    /// and where to look for these.
    fn pairs(&self, p: &Proof, i: Thm) -> impl Iterator<Item = [(Thm, Set); 2]> {
        let own = (i, self.line[i as usize]);
        let of = |j: Thm| (j, self.statement[j as usize]);
        let pairs = match *p.premises(i) {
            [] => [None; 3],
            [a] => [Some([own, of(a)]), None, None],
            [a, b, ..] => [Some([own, of(a)]), Some([own, of(b)]), Some([of(a), of(b)])],
        };
        pairs.into_iter().flatten()
    }
}

/// Disjoint sets of numbers. The least one stands for its set.
struct UnionFind(Vec<u32>);

impl UnionFind {
    fn new(n: usize) -> UnionFind {
        UnionFind((0..n as u32).collect())
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x {
            self.0[x as usize] = self.0[self.0[x as usize] as usize];
            x = self.0[x as usize];
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        self.0[a.max(b) as usize] = a.min(b);
    }
    /// For each number the one that stands for its set.
    fn finish(mut self) -> Vec<u32> {
        (0..self.0.len() as u32).map(|x| self.find(x)).collect()
    }
}

/// Theorems with the same variables, all of them in the same ranges, are a
/// class. Each class has a *slot* for each of its variables.
struct Slots<'a> {
    v: &'a Variables,
    /// the first theorem in the class of each one
    class: Vec<Thm>,
    /// the first slot of each class, stored at its first theorem
    first: Vec<u32>,
    count: u32,
}

impl Slots<'_> {
    /// The slot of a variable of a theorem.
    fn find(&self, i: Thm, x: Tm) -> Option<u32> {
        let at = self.v.sets.position(self.v.line[i as usize], x)?;
        Some(self.first[self.class[i as usize] as usize] + at)
    }

    /// The slots of all variables of a theorem, in the order of its set.
    fn all(&self, i: Thm) -> std::ops::Range<u32> {
        let first = self.first[self.class[i as usize] as usize];
        first..first + self.v.sets.get(self.v.line[i as usize]).len() as u32
    }
}

/// The ranges of all variables.
struct Ranges<'a> {
    slots: Slots<'a>,
    /// for each slot the first one of the same range
    of_slot: Vec<u32>,
    /// ranges that keep their names
    kept: Bits,
}

impl<'a> Ranges<'a> {
    fn new(p: &mut Proof, v: &'a Variables, named: &[(Thm, String)]) -> Ranges<'a> {
        let n = p.len();
        let is_definition = |p: &Proof, i: Thm| p.rule(i).is_definition() || p.rule(i) == Rule::TypeDefRep;
        // type variables can be part of variables, so INST_TYPE changes these
        let changes_types = |p: &Proof, i: Thm| p.rule(i) == Rule::InstType && v.statement[p.arg(i, 0) as usize] != EMPTY;

        let mut classes = UnionFind::new(n as usize);
        for i in 0..n {
            if is_definition(p, i) || changes_types(p, i) {
                continue;
            }
            for [(a, s), (b, t)] in v.pairs(p, i) {
                if s == t && s == v.line[a as usize] && t == v.line[b as usize] {
                    classes.union(a, b);
                }
            }
        }
        let mut slots = Slots { v, class: classes.finish(), first: vec![NONE; n as usize], count: 0 };
        for i in 0..n {
            if slots.class[i as usize] == i {
                slots.first[i as usize] = slots.count;
                slots.count = slots.all(i).end;
            }
        }

        let mut b = Links { slots: &slots, ranges: UnionFind::new(slots.count as usize), kept: vec![], done: FastSet::default() };
        for i in 0..n {
            if is_definition(p, i) {
                b.keep(i);
                p.premises(i).iter().for_each(|&j| b.keep(j));
            } else if changes_types(p, i) {
                b.link_types(p, i);
            } else {
                for [x, y] in v.pairs(p, i) {
                    b.link(x, y);
                }
                if p.rule(i) == Rule::Inst && b.renames_bound_variables(p, i) {
                    b.keep(i);
                    b.keep(p.arg(i, 0));
                }
            }
        }
        for (i, _) in named {
            b.keep(*i);
        }
        let Links { ranges, kept: kept_slots, .. } = b;
        let of_slot = ranges.finish();
        let mut kept = Bits::new(slots.count as usize);
        for slot in kept_slots {
            kept.set(of_slot[slot as usize]);
        }
        Ranges { slots, of_slot, kept }
    }

    /// The range of a variable of a theorem.
    fn find(&self, i: Thm, x: Tm) -> Option<u32> {
        self.slots.find(i, x).map(|slot| self.of_slot[slot as usize])
    }

    /// Pairs of ranges that should have the same name, because EQ_MP or
    /// TRANS finds them at the same place in two terms. Each pair is there
    /// both ways, sorted by the first range and then by how often they meet.
    fn partners(&self, p: &Proof) -> Vec<(u32, u32)> {
        let mut pairs = vec![];
        let mut known: FastMap<(Tm, Tm), Vec<(Tm, Tm)>> = FastMap::default();
        for i in 0..p.len() {
            let &[a, b] = p.premises(i) else { continue };
            let Some((l, r)) = p.dest_eq(p.concl(a)) else { continue };
            let (s, t) = match (p.rule(i), p.dest_eq(p.concl(b))) {
                (Rule::EqMp, _) => (l, p.concl(b)),
                (Rule::Trans, Some((m, _))) => (r, m),
                _ => continue,
            };
            if s == t {
                continue;
            }
            let bound = known.entry((s, t)).or_insert_with(|| bound_pairs(p, s, t));
            for &(x, y) in bound.iter() {
                if let (Some(k), Some(l)) = (self.find(a, x), self.find(b, y)) {
                    pairs.extend([(k, l), (l, k)]);
                }
            }
        }
        pairs.sort_unstable();
        let mut counted: Vec<(u32, Reverse<u32>, u32)> = vec![];
        for (k, l) in pairs {
            match counted.last_mut() {
                Some(last) if (last.0, last.2) == (k, l) => last.1 .0 += 1,
                _ => counted.push((k, Reverse(1), l)),
            }
        }
        counted.sort_unstable();
        counted.into_iter().map(|(k, _, l)| (k, l)).collect()
    }

    /// Chooses a name for each range: that of a partner if it is free, or
    /// else the first free one. The names that ranges of a type have in a
    /// class are a set of bits.
    fn names(self, p: &Proof) -> Names<'a> {
        let partners = self.partners(p);
        let Ranges { slots, of_slot: ranges, kept } = self;
        let v = slots.v;
        // the ranges of one type in one class are a group
        let mut group = vec![0; ranges.len()];
        let mut groups = 0;
        for i in (0..p.len()).filter(|&i| slots.class[i as usize] == i) {
            let mut types: Vec<(Ty, u32)> = vec![];
            for (slot, &x) in slots.all(i).zip(v.sets.get(v.line[i as usize])) {
                let y = p.type_of(x);
                group[slot as usize] = match types.iter().find(|t| t.0 == y) {
                    Some(t) => t.1,
                    None => {
                        types.push((y, groups));
                        groups += 1;
                        groups - 1
                    }
                };
            }
        }
        // the groups of each range, one range after the other
        let mut ends = vec![0u32; ranges.len() + 1];
        for &r in &ranges {
            ends[r as usize + 1] += 1;
        }
        for k in 0..ranges.len() {
            ends[k + 1] += ends[k];
        }
        let mut next = ends.clone();
        let mut members = vec![0; ranges.len()];
        for (slot, &r) in ranges.iter().enumerate() {
            members[next[r as usize] as usize] = group[slot];
            next[r as usize] += 1;
        }
        drop((next, group));

        let mut used = NameSets::new(groups as usize);
        let mut name = vec![NONE; ranges.len()];
        let mut partners = partners.as_slice();
        for r in 0..ranges.len() {
            let groups = &members[ends[r] as usize..ends[r + 1] as usize];
            let own;
            (own, partners) = partners.split_at(partners.iter().take_while(|x| x.0 == r as u32).count());
            if groups.is_empty() || kept.get(r as u32) {
                continue;
            }
            let of_partner = own.iter().map(|x| name[x.1 as usize]).find(|&n| n != NONE && used.is_free(groups, n));
            name[r] = of_partner.unwrap_or_else(|| used.first_free(groups));
            used.add(groups, name[r]);
        }
        let count = name.iter().filter(|&&n| n != NONE).max().map_or(0, |n| n + 1);
        let of_slot = ranges.iter().map(|&r| name[r as usize]).collect();
        Names { slots, of_slot, count }
    }
}

/// The bound variables at the same places in two terms that are equal up to
/// these names, if they differ.
fn bound_pairs(p: &Proof, s: Tm, t: Tm) -> Vec<(Tm, Tm)> {
    fn walk(p: &Proof, s: Tm, t: Tm, seen: &mut FastSet<(Tm, Tm)>, out: &mut FastSet<(Tm, Tm)>) {
        if s == t || !seen.insert((s, t)) {
            return;
        }
        match (p.term(s), p.term(t)) {
            (Term::App { fun: f, arg: x }, Term::App { fun: g, arg: y }) => {
                walk(p, f, g, seen, out);
                walk(p, x, y, seen, out);
            }
            (Term::Abs { var: x, body: b }, Term::Abs { var: y, body: c }) => {
                if x != y {
                    out.insert((x, y));
                }
                walk(p, b, c, seen, out);
            }
            // bound variables
            _ => {}
        }
    }
    let mut out = FastSet::default();
    walk(p, s, t, &mut FastSet::default(), &mut out);
    out.into_iter().collect()
}

/// The construction of [`Ranges`] when the classes are known.
struct Links<'a> {
    slots: &'a Slots<'a>,
    ranges: UnionFind,
    /// slots whose variables keep their names
    kept: Vec<u32>,
    /// pairs of classes that are linked already
    done: FastSet<[u32; 4]>,
}

impl Links<'_> {
    /// The variables that both sets have go on from one theorem to the other.
    fn link(&mut self, (a, s): (Thm, Set), (b, t): (Thm, Set)) {
        let (c, d) = (self.slots.class[a as usize], self.slots.class[b as usize]);
        if c == d || s == EMPTY || t == EMPTY || !self.done.insert([c, d, s, t]) {
            return;
        }
        let sets = &self.slots.v.sets;
        for &x in sets.get(s) {
            if sets.position(t, x).is_some() {
                if let (Some(k), Some(l)) = (self.slots.find(a, x), self.slots.find(b, x)) {
                    self.ranges.union(k, l);
                }
            }
        }
    }

    /// All variables of this theorem keep their names.
    fn keep(&mut self, i: Thm) {
        self.kept.extend(self.slots.all(i));
    }

    /// INST_TYPE: variables whose types change keep their names. If two
    /// become one, all do.
    fn link_types(&mut self, p: &mut Proof, i: Thm) {
        let v = self.slots.v;
        let premise = p.arg(i, 0);
        let pairs = p.pairs(i);
        let mut images = FastSet::default();
        let mut regular = true;
        for &x in v.sets.get(v.statement[premise as usize]) {
            let Term::Var { name, ty } = p.term(x) else { unreachable!("not a variable") };
            let ty = p.type_subst(&pairs, ty);
            let y = p.var(name, ty);
            regular &= images.insert(y);
            match (self.slots.find(i, y), self.slots.find(premise, x)) {
                (Some(k), Some(l)) => {
                    self.ranges.union(k, l);
                    if x != y {
                        self.kept.push(k);
                    }
                }
                _ => regular = false,
            }
        }
        if !regular || images.len() != v.sets.get(v.statement[i as usize]).len() {
            self.keep(i);
            self.keep(premise);
        }
    }

    /// Has the conclusion of the instance `i` a variable that comes neither
    /// from its premise nor from the terms? Then INST had to rename a bound
    /// variable. Those of hypotheses have no names in the kernel.
    fn renames_bound_variables(&self, p: &Proof, i: Thm) -> bool {
        let v = self.slots.v;
        let premise = v.statement[p.arg(i, 0) as usize];
        let concl = v.of_term[p.concl(i) as usize];
        let comes_from = |x: Tm| {
            let terms = || p.term_args(i).iter().any(|&t| v.sets.position(v.of_term[t as usize], x).is_some());
            v.sets.position(premise, x).is_some() || terms()
        };
        concl != premise && !v.sets.get(concl).iter().all(|&x| comes_from(x))
    }
}

/// For each group of ranges, the names that it uses: a set of bits. All have
/// the same length, which doubles when it is not enough.
struct NameSets {
    words: usize,
    bits: Vec<u64>,
}

impl NameSets {
    fn new(groups: usize) -> NameSets {
        NameSets { words: 1, bits: vec![0; groups] }
    }

    /// The first name that none of these groups uses.
    fn first_free(&self, groups: &[u32]) -> u32 {
        for w in 0..self.words {
            let used = groups.iter().fold(0, |b, &g| b | self.bits[g as usize * self.words + w]);
            if used != u64::MAX {
                return w as u32 * 64 + used.trailing_ones();
            }
        }
        self.words as u32 * 64
    }

    /// Does none of these groups use this name?
    fn is_free(&self, groups: &[u32], name: u32) -> bool {
        let (w, bit) = (name as usize / 64, name % 64);
        w >= self.words || groups.iter().all(|&g| self.bits[g as usize * self.words + w] >> bit & 1 == 0)
    }

    fn add(&mut self, groups: &[u32], name: u32) {
        let (w, bit) = (name as usize / 64, name % 64);
        if w >= self.words {
            let longer = |old: &[u64]| old.iter().copied().chain(std::iter::repeat_n(0, old.len())).collect::<Vec<u64>>();
            self.bits = self.bits.chunks(self.words).flat_map(longer).collect();
            self.words *= 2;
        }
        for &g in groups {
            self.bits[g as usize * self.words + w] |= 1 << bit;
        }
    }
}

/// The new names of all variables: numbers, or NONE for the old name.
struct Names<'a> {
    slots: Slots<'a>,
    of_slot: Vec<u32>,
    count: u32,
}

/// Makes the new proof.
struct Copy<'a> {
    from: &'a Proof,
    to: Proof,
    v: &'a Variables,
    names: &'a Names<'a>,
    /// the new names
    strings: Vec<u32>,
    types: FastMap<Ty, Ty>,
    /// New terms. The new names of the variables of a term, in order, are
    /// its *signature*; two classes with the same one share the new term.
    terms: FastMap<(Tm, u32), Tm>,
    signatures: FastMap<Vec<u32>, u32>,
    /// the signature of a set of variables in a class
    in_class: FastMap<(Thm, Set), u32>,
}

/// The signature of variables that keep their names.
const SAME: u32 = 0;

impl<'a> Copy<'a> {
    fn new(from: &'a Proof, names: &'a Names<'a>) -> Copy<'a> {
        let mut to = Proof::new();
        let mut strings = vec![];
        for n in 0..names.count {
            let mut s = format!("_v{n}");
            while from.find_name(&s).is_some() {
                s.push('_');
            }
            strings.push(to.name(&s));
        }
        Copy {
            from,
            to,
            v: names.slots.v,
            names,
            strings,
            types: FastMap::default(),
            terms: FastMap::default(),
            signatures: FastMap::default(),
            in_class: FastMap::default(),
        }
    }

    fn run(mut self, named: &[(Thm, String)]) -> Result<(Proof, Vec<(Thm, String)>)> {
        let p = self.from;
        let mut new: Vec<Thm> = Vec::with_capacity(p.len() as usize);
        for i in 0..p.len() {
            let class = self.names.slots.class[i as usize];
            let mut terms = vec![];
            for &t in p.term_args(i) {
                terms.push(self.term(t, class)?);
            }
            let mut types = vec![];
            for &y in p.type_args(i) {
                types.push(self.ty(y)?);
            }
            let premises: Vec<Thm> = p.premises(i).iter().map(|&j| new[j as usize]).collect();
            new.push(match p.rule(i) {
                Rule::Axiom => self.to.axiom(terms[0])?,
                Rule::Define => self.to.define(terms[0])?,
                Rule::TypeDef => self.to.type_def(types[0], terms[0], premises[0], p.typedef_names(i))?,
                Rule::TypeDefRep => self.to.type_def_rep(premises[0])?,
                Rule::Abs => self.to.mk_abs(terms[0], premises[0])?,
                rule => self.to.infer(rule, &[premises, terms, types].concat())?,
            });
        }
        let mut result = vec![];
        for (i, name) in named {
            let j = new[*i as usize];
            // the same term with the old names
            if self.term(p.concl(*i), self.names.slots.class[*i as usize])? != self.to.concl(j) {
                return Err(format!("new names would change the theorem {name}").into());
            }
            result.push((j, name.clone()));
        }
        Ok((self.to, result))
    }

    fn ty(&mut self, y: Ty) -> Result<Ty> {
        if let Some(&r) = self.types.get(&y) {
            return Ok(r);
        }
        let from = self.from;
        let r = match from.ty(y) {
            Type::Var(n) => {
                let n = self.to.name(from.name_str(n));
                self.to.type_var(n)
            }
            Type::App(n, args) => {
                let mut new = vec![];
                for &a in args {
                    new.push(self.ty(a)?);
                }
                let n = self.to.name(from.name_str(n));
                self.to.type_operator(n, &new)?
            }
        };
        self.types.insert(y, r);
        Ok(r)
    }

    /// The names of some variables of a class.
    fn signature(&mut self, class: Thm, set: Set) -> u32 {
        if set == EMPTY {
            return SAME;
        }
        if let Some(&s) = self.in_class.get(&(class, set)) {
            return s;
        }
        let mut key = vec![set];
        key.extend(self.v.sets.get(set).iter().map(|&x| self.name(class, x)));
        let next = self.signatures.len() as u32 + 1;
        let s = if key[1..].iter().all(|&n| n == NONE) { SAME } else { *self.signatures.entry(key).or_insert(next) };
        self.in_class.insert((class, set), s);
        s
    }

    fn name(&self, class: Thm, x: Tm) -> u32 {
        let Some(slot) = self.names.slots.find(class, x) else { unreachable!("not a variable of this line") };
        self.names.of_slot[slot as usize]
    }

    fn term(&mut self, t: Tm, class: Thm) -> Result<Tm> {
        let s = self.signature(class, self.v.of_term[t as usize]);
        if let Some(&r) = self.terms.get(&(t, s)) {
            return Ok(r);
        }
        let from = self.from;
        let r = match from.term(t) {
            Term::Var { name, ty } => {
                let y = self.ty(ty)?;
                let n = match self.name(class, t) {
                    NONE => self.to.name(from.name_str(name)),
                    n => self.strings[n as usize],
                };
                self.to.var(n, y)
            }
            Term::Const { name, ty } => {
                let y = self.ty(ty)?;
                let n = self.to.name(from.name_str(name));
                self.to.constant(n, y)?
            }
            Term::App { fun, arg } => {
                let (f, x) = (self.term(fun, class)?, self.term(arg, class)?);
                self.to.app(f, x)
            }
            Term::Abs { var, body } => {
                let (x, b) = (self.term(var, class)?, self.term(body, class)?);
                self.to.abs(x, b)
            }
            Term::Lam { .. } | Term::Bound { .. } => unreachable!("rules have named terms"),
        };
        self.terms.insert((t, s), r);
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::{beta_conv, cut, sym};

    fn var(p: &mut Proof, name: &str, ty: Ty) -> Tm {
        let n = p.name(name);
        p.var(n, ty)
    }

    /// INST makes a hypothesis that nothing in the proof has with names for
    /// the bound variables. The others must get new names nevertheless.
    #[test]
    fn variables_of_instances_get_new_names() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let unary = p.fun_ty(b, b);
        let g = var(&mut p, "g", unary);
        let [w, y, z, t] = ["w", "y", "z", "t"].map(|s| var(&mut p, s, b));
        // (\w. w = y) = g |- (z = y) = g z
        let body = p.eq(w, y);
        let f = p.abs(w, body);
        let hyp = p.eq(f, g);
        let (hyp, rz) = (p.assume(hyp).unwrap(), p.refl(z).unwrap());
        let applied = p.mk_comb(hyp, rz).unwrap();
        let redex = p.dest_eq(p.concl(applied)).unwrap().0;
        let reduced = beta_conv(&mut p, redex).unwrap();
        let reduced = sym(&mut p, reduced).unwrap();
        let th = p.trans(reduced, applied).unwrap();
        let instance = p.inst(th, &[(y, t)]).unwrap();
        // the named theorem has no free variables
        let id = p.abs(w, w);
        let truth = p.eq(id, id);
        let last = p.inst(instance, &[(g, id), (z, truth), (t, truth)]).unwrap();
        let last = sym(&mut p, last).unwrap();

        let (q, named) = rename(&mut p, &[(last, "last".to_owned())]).unwrap();
        assert_eq!(q.show_thm(named[0].0, 1000), p.show_thm(last, 1000));
        let mut free = vec![];
        q.free_vars(q.concl(instance), &mut free);
        assert_eq!(free.len(), 3);
        assert!(free.iter().all(|&x| q.show(x, 100).starts_with("_v")), "{}", q.show_thm(instance, 1000));
    }

    /// The first free name for z is another one than x has.
    #[test]
    fn compared_terms_get_equal_names() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let [u, y, x, z, k] = ["u", "y", "x", "z", "k"].map(|s| var(&mut p, s, b));
        // |- (\x. (x = y) = y) = .., from a theorem with one variable more
        let body = p.eq(x, y);
        let body = p.eq(body, u);
        let f = p.abs(x, body);
        let th = p.refl(f).unwrap();
        let th = p.inst(th, &[(u, y)]).unwrap();
        // the same with z for x, by EQ_MP (REFL ..)
        let body = p.eq(z, y);
        let body = p.eq(body, y);
        let f = p.abs(z, body);
        let t = p.eq(f, f);
        let same = p.refl(t).unwrap();
        let th_z = p.eq_mp(same, th).unwrap();
        // a named theorem without these variables that needs all this
        let (h, rk) = (p.assume(t).unwrap(), p.refl(k).unwrap());
        let e = p.deduct(h, rk).unwrap();
        let weak = p.eq_mp(e, h).unwrap();
        let last = cut(&mut p, th_z, weak).unwrap();

        let (q, _) = rename(&mut p, &[(last, "last".to_owned())]).unwrap();
        assert_ne!(p.dest_eq(p.concl(same)).unwrap().0, p.concl(th));
        assert_eq!(q.dest_eq(q.concl(same)).unwrap().0, q.concl(th));
        assert!(q.show(q.concl(th), 100).contains("_v2"), "{}", q.show_thm(th, 1000));
    }
}
