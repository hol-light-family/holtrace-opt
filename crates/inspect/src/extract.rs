//! Copies some inferences of a proof into a new one.
//!
//! The copy of an inference has the copies of its premises and of its terms.
//! A rule looks at ids only to see whether two of them are equal, and at the
//! names of variables. So it would give the copy of the old theorem again,
//! and nothing has to be derived: a copy only gives new numbers to everything.
//!
//! **Invariant.** Every new theorem is the
//! image of an old one: rule, terms, types, premises, hypotheses and
//! conclusion are all mapped by the same one-to-one maps, which keep the
//! strings of names. The map starts empty and the new proof belongs to
//! `extract` alone, so nobody can put anything else into either. The old
//! theorem came from the kernel, and rules do not see numbers; hence the new
//! one is what the same rule gives for the new premises. A caller chooses
//! which lines to copy, and nothing else.
//!
//! The function [`Proof::differs_from`] compares a copy with a proof that was
//! derived by the rules. Tests use it, and the feature `check-copies` of
//! `holtrace-opt` calls it for every copy.
//!
//! The numbers are those that one gets by running the inferences one after
//! another, except for terms and hypothesis sets that only come up on the
//! way to a result.
//!
//! **Threads.** The lines are cut into portions. For each portion, a [`Scout`]
//! goes through what a kernel would make for its lines, and lists each term
//! at its first use there. If a term was used before, so were its parts. So
//! the terms of the copy, in their order, are those of the lists one after
//! another, without what is in the list of an earlier portion, and it makes
//! no difference if a scout knows about it: it may leave a term out as soon as
//! it sees that an earlier portion has it. The same is true for names,
//! types, filters and hypothesis sets.

use crate::proof::{Error, Proof, Result, Rule, Thm};
use crate::terms::*;
use crate::util::{in_batches, in_parallel, FastMap, Memo, NONE};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// The number of lines that a thread takes at once. Small proofs have several
/// portions, too, so that tests see them.
fn portion(lines: usize) -> usize {
    (lines / 64).clamp(16, 1 << 15)
}

impl Proof {
    /// A proof with copies of the inferences `lines`, in this order, and the
    /// copy of each theorem or NONE.
    ///
    /// Fails if an inference comes before a premise or before the definition
    /// of something that it mentions. `premise` can give another theorem that
    /// justifies a type definition; it must say the same as the old one.
    ///
    /// This adds the nameless forms of the conclusions to `self`. In the end
    /// both proofs sleep, see [`Proof::wake`]: often one of them is dropped
    /// next, and then there are never two hash tables.
    pub fn extract(&mut self, lines: &[Thm], premise: impl Fn(Thm) -> Option<Thm> + Sync, threads: usize) -> Result<(Proof, Vec<Thm>)> {
        self.name_nothing(lines, threads);
        self.terms.sleep();
        let from = &*self;
        let mut thms = vec![NONE; self.len() as usize];
        let mut defined = Defined::of(from);
        for (k, &i) in lines.iter().enumerate() {
            thms[i as usize] = k as Thm;
            if from.rule(i).is_definition() {
                defined.add(from, i, k as Thm)?;
            }
        }
        let plan = Plan {
            from,
            lines,
            premise: &premise,
            thms: &thms,
            defined: &defined,
            terms: unused(from.terms.term_count()),
            hyps: unused(from.terms.hyps.len()),
        };
        plan.hyps[NO_HYPS as usize].store(0, Relaxed);
        let copy = plan.copy(threads)?;
        Ok((copy, thms))
    }

    /// Makes the nameless forms that rules ask for in these lines.
    fn name_nothing(&mut self, lines: &[Thm], threads: usize) {
        let k = &self.terms;
        let missing = |i: Thm, f: &mut dyn FnMut(Tm)| {
            let (rule, c) = (self.rule(i), self.concl(i));
            if !rule.is_definition() && k.known_alpha(c).is_none() {
                f(c);
            }
            // INST asks for these if there are hypotheses
            if rule == Rule::Inst && self.hyps_id(i) != NO_HYPS {
                self.args(i).iter().skip(2).step_by(2).filter(|&&t| k.known_alpha(t).is_none()).for_each(|&t| f(t));
            }
        };
        let found = in_parallel(threads, lines.chunks(portion(lines.len())).collect(), |lines: &[Thm]| {
            let mut found = vec![];
            lines.iter().for_each(|&i| missing(i, &mut |t| found.push(t)));
            found
        });
        found.into_iter().flatten().for_each(|t| _ = self.terms.alpha(t));
    }
}

fn unused(n: usize) -> Vec<AtomicU32> {
    std::iter::repeat_with(|| AtomicU32::new(NONE)).take(n).collect()
}

/// In which line a constant or type operator is defined.
struct Defined {
    /// by the number of the name; NONE if there is none
    constants: Vec<Thm>,
    operators: Vec<Thm>,
    /// for each type definition the number of those before it
    typedefs: FastMap<Thm, u32>,
    /// the lines with definitions
    lines: Vec<Thm>,
}

/// for names that exist from the start
const BUILT_IN: Thm = 0;

impl Defined {
    fn of(from: &Proof) -> Self {
        let n = from.terms.name_count();
        let mut d = Defined { constants: vec![NONE; n], operators: vec![NONE; n], typedefs: FastMap::default(), lines: vec![] };
        from.constants.iter().filter(|x| x.1 .1.is_none()).for_each(|x| d.constants[*x.0 as usize] = BUILT_IN);
        from.operators.iter().filter(|x| x.1 .1.is_none()).for_each(|x| d.operators[*x.0 as usize] = BUILT_IN);
        d
    }

    /// Adds the definition `i` in line `k`.
    fn add(&mut self, from: &Proof, i: Thm, k: Thm) -> Result<()> {
        let new = |table: &mut Vec<Thm>, n: Name| match std::mem::replace(&mut table[n as usize], k + 1) {
            NONE => Ok(()),
            _ => Err(Error::from("definition: a name is in use")),
        };
        match from.rule(i) {
            Rule::Define => new(&mut self.constants, from.arg(i, 1))?,
            Rule::TypeDef => {
                let t = TypeDef::of(from, i)?;
                new(&mut self.operators, t.names[0])?;
                new(&mut self.constants, t.names[1])?;
                new(&mut self.constants, t.names[2])?;
                self.typedefs.insert(i, self.typedefs.len() as u32);
            }
            _ => return Ok(()),
        }
        self.lines.push(k);
        Ok(())
    }
}

/// What a type definition makes.
struct TypeDef {
    /// of the type, abs and rep
    names: [Name; 3],
    /// of abs and rep
    types: [Ty; 2],
    arity: u32,
    /// all terms, in the order in which [`Proof::type_def`] makes them; the
    /// last one is the statement of the second theorem
    terms: [Tm; 12],
}

impl TypeDef {
    fn of(from: &Proof, i: Thm) -> Result<TypeDef> {
        let bad = || Error::from("bad type definition");
        // abs (rep a) = a  and  pred r = (rep (abs r) = r)
        let (concl, second) = (from.concl(i), from.typedef_reps[&i]);
        let app = |t: Tm| match from.term(t) {
            Term::App { fun, arg } => Ok((fun, arg)),
            _ => Err(bad()),
        };
        let (ara, a) = from.dest_eq(concl).ok_or_else(bad)?;
        let (abs, ra) = app(ara)?;
        let (rep, _) = app(ra)?;
        let (l, e) = from.dest_eq(second).ok_or_else(bad)?;
        let (rar, r) = from.dest_eq(e).ok_or_else(bad)?;
        let Type::App(tn, vars) = from.ty(from.type_of(a)) else { return Err(bad()) };
        let constant = |t: Tm| match from.term(t) {
            Term::Const { name, ty } => Ok((name, ty)),
            _ => Err(bad()),
        };
        let ((an, to), (rn, back)) = (constant(abs)?, constant(rep)?);
        let terms = [abs, rep, a, r, ra, ara, concl, app(rar)?.1, rar, l, e, second];
        Ok(TypeDef { names: [tn, an, rn], types: [to, back], arity: vars.len() as u32, terms })
    }
}

struct Plan<'a, F> {
    from: &'a Proof,
    lines: &'a [Thm],
    premise: &'a F,
    /// for each old theorem its line, or NONE
    thms: &'a [Thm],
    defined: &'a Defined,
    /// for each old term and hypothesis set the first portion that uses it, as
    /// far as it is known, or NONE. Later its new number.
    terms: Vec<AtomicU32>,
    hyps: Vec<AtomicU32>,
}

/// What the lines of a portion use, each at its first use there.
#[derive(Default)]
struct Used {
    names: Vec<Name>,
    types: Vec<Ty>,
    terms: Vec<Tm>,
    filters: Vec<u32>,
    hyps: Vec<Hyps>,
    /// terms whose nameless form is made
    alphas: Vec<Tm>,
    /// arguments of all lines
    args: usize,
}

/// A memory for what a portion has used, with the number of the portion.
struct Seen {
    names: Vec<u32>,
    types: Vec<u32>,
    filters: Vec<u32>,
    alphas: Memo,
}

struct Scout<'a, F> {
    plan: &'a Plan<'a, F>,
    portion: u32,
    seen: &'a mut Seen,
    used: Used,
    /// what is defined before this line, can be used
    line: Thm,
}

impl<F: Fn(Thm) -> Option<Thm> + Sync> Scout<'_, F> {
    /// Uses all that the copy of an inference makes, in the order in which
    /// the rule would.
    fn line(&mut self, i: Thm) -> Result<()> {
        let from = self.plan.from;
        let (rule, args) = (from.rule(i), from.args(i));
        let (concl, hyps) = (from.concl(i), from.hyps_id(i));
        self.used.args += args.len();
        match rule {
            Rule::Define => {
                // the constant is a variable in the argument
                let Some((c, t)) = from.dest_eq(args[0]) else { return Err("bad definition".into()) };
                self.term(t)?;
                self.name(args[1]);
                self.term(c)?;
                self.term(args[0])?;
            }
            Rule::TypeDef => {
                self.ty(args[0])?;
                self.term(args[1])?;
                let j = (self.plan.premise)(i).unwrap_or(args[2]);
                if from.concl(j) != from.concl(args[2]) || from.hyps_id(j) != NO_HYPS {
                    return Err("the premise of a type definition says something else".into());
                }
            }
            _ => {
                rule.terms(args).iter().try_for_each(|&t| self.term(t))?;
                rule.types(args).iter().try_for_each(|&y| self.ty(y))?;
            }
        }
        // what the rule makes, in its order
        match rule {
            Rule::Assume => self.alpha(concl)?,
            Rule::Comb | Rule::Abs => {
                let Some((l, r)) = from.dest_eq(concl) else { return Err("not an equation".into()) };
                self.term(l)?;
                self.term(r)?;
            }
            Rule::Define => {
                let Some((_, t)) = from.dest_eq(concl) else { return Err("bad definition".into()) };
                self.alpha(t)?;
                self.ty(from.constants[&args[1]].0)?;
                self.line += 1;
            }
            Rule::TypeDef => {
                self.alpha(args[1])?;
                let t = TypeDef::of(from, i)?;
                t.names.iter().for_each(|&n| self.name(n));
                self.line += 1;
                t.types.iter().try_for_each(|&y| self.ty(y))?;
                t.terms.iter().try_for_each(|&t| self.term(t))?;
            }
            _ => {}
        }
        self.term(concl)?;
        if rule == Rule::Inst && hyps != NO_HYPS {
            for x in args[1..].chunks_exact(2) {
                self.alpha(x[1])?;
            }
        }
        if self.is_new(&self.plan.hyps[hyps as usize]) {
            for &t in from.terms.hyps(hyps) {
                self.term(t)?;
            }
            self.used.hyps.push(hyps);
        }
        if !rule.is_definition() {
            self.alpha(concl)?;
        }
        Ok(())
    }

    /// Notes a use. False if this portion or an earlier one has used it.
    #[inline]
    fn is_new(&self, first: &AtomicU32) -> bool {
        first.load(Relaxed) > self.portion && first.fetch_min(self.portion, Relaxed) > self.portion
    }

    fn name(&mut self, n: Name) {
        if std::mem::replace(&mut self.seen.names[n as usize], self.portion) != self.portion {
            self.used.names.push(n);
        }
    }

    fn ty(&mut self, y: Ty) -> Result<()> {
        if self.seen.types[y as usize] == self.portion {
            return Ok(());
        }
        match self.plan.from.ty(y) {
            Type::Var(n) => self.name(n),
            Type::App(n, args) => {
                args.iter().try_for_each(|&a| self.ty(a))?;
                self.name(n);
                if self.plan.defined.operators[n as usize] > self.line {
                    return Err("no such type operator".into());
                }
            }
        }
        self.seen.types[y as usize] = self.portion;
        self.used.types.push(y);
        Ok(())
    }

    fn term(&mut self, t: Tm) -> Result<()> {
        if !self.is_new(&self.plan.terms[t as usize]) {
            return Ok(());
        }
        let node = self.plan.from.terms.terms[t as usize];
        match node.tag() {
            VAR => self.name(node.a),
            CONST => {
                self.name(node.a);
                if self.plan.defined.constants[node.a as usize] > self.line {
                    return Err("no such constant".into());
                }
            }
            APP | ABS => {
                self.term(node.a)?;
                self.term(node.b)?;
            }
            LAM => self.term(node.b)?,
            _ => {}
        }
        self.ty(node.ty())?;
        if std::mem::replace(&mut self.seen.filters[node.filter as usize], self.portion) != self.portion {
            self.used.filters.push(node.filter);
        }
        self.used.terms.push(t);
        Ok(())
    }

    /// Uses the nameless form of a named term, and those of its parts.
    fn alpha(&mut self, t: Tm) -> Result<()> {
        let from = &self.plan.from.terms;
        let node = from.terms[t as usize];
        if node.tag_ty & HAS_ABS == 0 || self.seen.alphas.get(t, 0).is_some() {
            return Ok(());
        }
        self.seen.alphas.put(t, 0, 0);
        if node.tag() == APP {
            self.alpha(node.a)?;
        }
        self.alpha(node.b)?;
        self.term(t)?;
        self.term(from.alphas.get(t))?;
        self.used.alphas.push(t);
        Ok(())
    }
}

impl<F: Fn(Thm) -> Option<Thm> + Sync> Plan<'_, F> {
    fn copy(self, threads: usize) -> Result<Proof> {
        let from = self.from;
        let size = portion(self.lines.len());
        let portions: Vec<(usize, &[Thm])> = self.lines.chunks(size).enumerate().collect();
        let mut used: Vec<Result<Used>> = vec![];
        let seen = || Seen {
            names: vec![NONE; from.terms.name_count()],
            types: vec![NONE; from.terms.type_count()],
            filters: vec![NONE; from.terms.filter_count()],
            alphas: Memo::default(),
        };
        let look = |_: &(), seen: &mut Seen, &(k, lines): &(usize, &[Thm])| {
            seen.alphas.reset();
            let mut s = Scout { plan: &self, portion: k as u32, seen, used: Used::default(), line: 0 };
            for (n, &i) in lines.iter().enumerate() {
                s.line = (k * size + n) as Thm;
                s.line(i)?;
            }
            Ok(s.used)
        };
        let next = |_: &mut (), _: &[_], more: Vec<Result<Used>>, _: &[_]| used.extend(more);
        in_batches(threads, portions.len().max(1), &portions, (), seen, look, next);
        let mut used = used.into_iter().collect::<Result<Vec<Used>>>()?;

        // only the first portion with a term keeps it
        in_parallel(threads, used.iter_mut().enumerate().collect(), |(k, used)| {
            used.terms.retain(|&t| self.terms[t as usize].load(Relaxed) == k as u32);
            used.hyps.retain(|&h| self.hyps[h as usize].load(Relaxed) == k as u32);
        });

        // what is small has its numbers from one thread
        let mut to = Proof::new();
        let mut names = vec![NONE; from.terms.name_count()];
        for &n in used.iter().flat_map(|u| &u.names) {
            if names[n as usize] == NONE {
                names[n as usize] = to.terms.name(from.name_str(n));
            }
        }
        let mut filters = vec![NONE; from.terms.filter_count()];
        for &f in used.iter().flat_map(|u| &u.filters) {
            if filters[f as usize] == NONE {
                filters[f as usize] = to.terms.filter_from(&from.terms, f);
            }
        }
        for &k in &self.defined.lines {
            let i = self.lines[k as usize];
            if from.rule(i) == Rule::TypeDef {
                let t = TypeDef::of(from, i)?;
                to.operators.insert(names[t.names[0] as usize], (t.arity, Some(k)));
            }
        }
        let mut types = vec![NONE; from.terms.type_count()];
        for &y in used.iter().flat_map(|u| &u.types) {
            if types[y as usize] == NONE {
                types[y as usize] = match from.ty(y) {
                    Type::Var(n) => to.terms.type_var(names[n as usize]),
                    Type::App(n, args) => {
                        let args: Vec<Ty> = args.iter().map(|&a| types[a as usize]).collect();
                        to.type_operator(names[n as usize], &args)?
                    }
                };
            }
        }

        let mut start = 0;
        let mut starts = vec![];
        for u in &used {
            starts.push(start as u32);
            start += u.terms.len();
        }
        assert!(start < NONE as usize, "too many terms");
        in_parallel(threads, used.iter().zip(starts).collect(), |(used, start)| {
            used.terms.iter().zip(start..).for_each(|(&t, n)| self.terms[t as usize].store(n, Relaxed));
        });
        let term = |t: Tm| self.terms[t as usize].load(Relaxed);

        let node = |old: Tm| {
            let mut n = from.terms.terms[old as usize];
            let ty = types[n.ty() as usize];
            n.tag_ty = n.tag_ty & !(HAS_LAM - 1) | ty;
            n.filter = filters[n.filter as usize];
            (n.a, n.b) = match n.tag() {
                VAR | CONST => (names[n.a as usize], ty),
                APP | ABS => (term(n.a), term(n.b)),
                LAM => (types[n.a as usize], term(n.b)),
                _ => (n.a, ty),
            };
            n
        };
        let mut nodes = vec![TermNode { a: 0, b: 0, tag_ty: 0, size: 0, filter: 0 }; start];
        let parts = split(&mut nodes, used.iter().map(|u| u.terms.len()));
        in_parallel(threads, parts.into_iter().zip(&mut used).collect(), |(new, used)| {
            new.iter_mut().zip(std::mem::take(&mut used.terms)).for_each(|(n, old)| *n = node(old));
        });
        let k = &mut to.terms;
        k.sleep();
        k.terms = nodes;

        for h in used.iter().flat_map(|u| &u.hyps) {
            let off = k.hyp_elems.len();
            k.hyp_elems.extend(from.terms.hyps(*h).iter().map(|&t| term(t)));
            let elems = &mut k.hyp_elems[off..];
            elems.sort_unstable();
            let hash = elems.iter().fold(0u64, |h, &t| h.wrapping_add(elem_hash(t)));
            let new = k.hyps.len() as Hyps;
            self.hyps[*h as usize].store(new, Relaxed);
            k.hyps.push(HypsNode { off, len: elems.len() as u32, hash });
            k.hyps_ids.insert(hash, new);
        }
        for &t in used.iter().flat_map(|u| &u.alphas) {
            let (t, a) = (term(t), term(from.terms.alphas.get(t)));
            if k.alphas.get(t) == NONE {
                k.alphas.set(t, a);
                if k.named.get(a) == NONE {
                    k.named.set(a, t);
                }
            }
        }
        for &k in &self.defined.lines {
            let i = self.lines[k as usize];
            if from.rule(i) == Rule::Define {
                let n = from.arg(i, 1);
                to.constants.insert(names[n as usize], (types[from.constants[&n].0 as usize], Some(k)));
            } else {
                let t = TypeDef::of(from, i)?;
                for (n, y) in t.names[1..].iter().zip(t.types) {
                    to.constants.insert(names[*n as usize], (types[y as usize], Some(k)));
                }
                to.typedef_names.push(from.typedef_names(i).into());
                to.typedef_reps.insert(k, term(t.terms[11]));
            }
        }

        // the lines
        let n = self.lines.len();
        to.rules = vec![Rule::Refl; n];
        to.hyps = vec![NO_HYPS; n];
        to.concls = vec![0; n];
        to.ends = vec![0; n + 1];
        to.args = vec![0; used.iter().map(|u| u.args).sum()];
        let mut start = 0;
        let starts: Vec<usize> = used
            .iter()
            .map(|u| {
                start += u.args;
                start - u.args
            })
            .collect();
        let args = split(&mut to.args, used.iter().map(|u| u.args));
        let theorems = to.rules.chunks_mut(size).zip(to.hyps.chunks_mut(size)).zip(to.concls.chunks_mut(size));
        let parts: Vec<_> = portions.iter().zip(theorems).zip(to.ends[1..].chunks_mut(size)).zip(args).zip(starts).collect();
        let done = in_parallel(threads, parts, |((((&(k, lines), ((rules, hyps), concls)), ends), args), start)| {
            let mut at = 0;
            for (n, &i) in lines.iter().enumerate() {
                let line = (k * size + n) as Thm;
                let (rule, old) = (from.rule(i), from.args(i));
                let new = &mut args[at..at + old.len()];
                at += old.len();
                self.args(i, line, rule, old, new, &term, &names, &types)?;
                (rules[n], hyps[n]) = (rule, self.hyps[from.hyps_id(i) as usize].load(Relaxed));
                (concls[n], ends[n]) = (term(from.concl(i)), start + at);
            }
            Ok(())
        });
        done.into_iter().collect::<Result<()>>()?;
        Ok(to)
    }

    /// The new arguments of inference `i`, which gets the number `line`.
    #[allow(clippy::too_many_arguments)]
    fn args(
        &self,
        i: Thm,
        line: Thm,
        rule: Rule,
        old: &[u32],
        new: &mut [u32],
        term: &impl Fn(Tm) -> Tm,
        names: &[Name],
        types: &[Ty],
    ) -> Result<()> {
        let thm = |j: Thm| match self.thms[j as usize] {
            // also if it is NONE
            k if k >= line => Err(Error::from("premise is not there yet")),
            k => Ok(k),
        };
        match (rule, old) {
            (Rule::Define, &[t, n]) => new.copy_from_slice(&[term(t), names[n as usize]]),
            (Rule::TypeDef, &[y, t, th, _]) => {
                let th = (self.premise)(i).unwrap_or(th);
                new.copy_from_slice(&[types[y as usize], term(t), thm(th)?, self.defined.typedefs[&i]]);
            }
            (Rule::Abs, &[v, th]) => new.copy_from_slice(&[term(v), thm(th)?]),
            (Rule::InstType, [th, ys @ ..]) => {
                new[0] = thm(*th)?;
                new[1..].iter_mut().zip(ys).for_each(|(n, &y)| *n = types[y as usize]);
            }
            (Rule::Given, &[number, ref terms @ ..]) => {
                new[0] = number;
                new[1..].iter_mut().zip(terms).for_each(|(n, &t)| *n = term(t));
            }
            _ => {
                let premises = rule.premises(old).len();
                for (k, (n, &x)) in new.iter_mut().zip(old).enumerate() {
                    *n = if k < premises { thm(x)? } else { term(x) };
                }
            }
        }
        Ok(())
    }
}

/// Cuts a slice into parts of these lengths.
fn split<T>(mut all: &mut [T], lengths: impl Iterator<Item = usize>) -> Vec<&mut [T]> {
    let mut parts = vec![];
    for n in lengths {
        let (part, rest) = all.split_at_mut(n);
        parts.push(part);
        all = rest;
    }
    parts
}

impl Proof {
    /// The first theorem that is not the same in both proofs, up to the
    /// numbers of terms, types and hypothesis sets.
    pub fn differs_from(&self, other: &Proof) -> Option<Thm> {
        let mut c = Compare { a: self, b: other, terms: vec![NONE; self.term_count()], back: vec![NONE; other.term_count()] };
        let n = self.len().max(other.len());
        (0..n).find(|&i| i >= self.len() || i >= other.len() || !c.theorem(i))
    }
}

struct Compare<'a> {
    a: &'a Proof,
    b: &'a Proof,
    /// for each term the equal one of the other proof
    terms: Vec<Tm>,
    back: Vec<Tm>,
}

impl Compare<'_> {
    fn theorem(&mut self, i: Thm) -> bool {
        let (a, b) = (self.a, self.b);
        let types = a.type_args(i).len() == b.type_args(i).len();
        let mut hyps: Vec<Tm> = a.terms.hyps(a.hyps_id(i)).to_vec();
        a.rule(i) == b.rule(i)
            && (a.rule(i) != Rule::Given || a.arg(i, 0) == b.arg(i, 0))
            && a.premises(i) == b.premises(i)
            && types
            && a.type_args(i).iter().zip(b.type_args(i)).all(|(&x, &y)| self.ty(x, y))
            && a.term_args(i).len() == b.term_args(i).len()
            && a.term_args(i).iter().zip(b.term_args(i)).all(|(&x, &y)| self.term(x, y))
            && self.term(a.concl(i), b.concl(i))
            && {
                // all their terms occur in what was compared before, except
                // in new hypotheses, which are few
                let theirs = b.terms.hyps(b.hyps_id(i));
                hyps.retain(|&h| self.terms[h as usize] == NONE || theirs.binary_search(&self.terms[h as usize]).is_err());
                let mut rest: Vec<Tm> = theirs.iter().copied().filter(|&h| self.back[h as usize] == NONE).collect();
                a.terms.hyps(a.hyps_id(i)).len() == theirs.len()
                    && hyps.iter().all(|&h| rest.iter().position(|&x| self.term(h, x)).map(|k| rest.remove(k)).is_some())
            }
    }

    fn ty(&self, x: Ty, y: Ty) -> bool {
        match (self.a.ty(x), self.b.ty(y)) {
            (Type::Var(m), Type::Var(n)) => self.a.name_str(m) == self.b.name_str(n),
            (Type::App(m, v), Type::App(n, w)) => {
                self.a.name_str(m) == self.b.name_str(n) && v.len() == w.len() && v.iter().zip(w).all(|(&x, &y)| self.ty(x, y))
            }
            _ => false,
        }
    }

    fn term(&mut self, x: Tm, y: Tm) -> bool {
        if self.terms[x as usize] != NONE || self.back[y as usize] != NONE {
            return self.terms[x as usize] == y;
        }
        let same = match (self.a.term(x), self.b.term(y)) {
            (Term::Var { name: m, ty: v }, Term::Var { name: n, ty: w })
            | (Term::Const { name: m, ty: v }, Term::Const { name: n, ty: w }) => self.a.name_str(m) == self.b.name_str(n) && self.ty(v, w),
            (Term::App { fun: f, arg: v }, Term::App { fun: g, arg: w })
            | (Term::Abs { var: f, body: v }, Term::Abs { var: g, body: w }) => self.term(f, g) && self.term(v, w),
            (Term::Bound { index: m, ty: v }, Term::Bound { index: n, ty: w }) => m == n && self.ty(v, w),
            (Term::Lam { ty: v, body: a }, Term::Lam { ty: w, body: b }) => self.ty(v, w) && self.term(a, b),
            _ => false,
        };
        if same {
            self.terms[x as usize] = y;
            self.back[y as usize] = x;
        }
        same
    }
}
