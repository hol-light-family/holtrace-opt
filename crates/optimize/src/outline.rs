//! What a proof is for: the theorems to keep, and the lines they need.

use inspect::piece::Piece;
use inspect::util::{in_batches, Bits, NONE};
use inspect::{Error, Hyps, Proof, Result, Rule, Term, Thm, Tm, Ty, Type};
use std::collections::BTreeMap;
use std::ops::Range;

/// The purpose of a [`Proof`]: which of its theorems count.
///
/// A pass appends inferences to a proof and returns a new outline that
/// points to them. What no outline needs is dropped by [`compact()`].
#[derive(Clone, Default)]
pub struct Outline {
    /// the theorems to keep, with their names
    pub named: Vec<(Thm, String)>,
    /// type definitions whose premise has a new proof: pairs (the
    /// `TypeDef` inference, a theorem with the same statement)
    pub typedef_premises: Vec<(Thm, Thm)>,
    /// the order in which to write; the default is by number. Needed lines
    /// that are missing are added, and premises and definitions always move
    /// before their use.
    pub order: Option<Vec<Thm>>,
    /// The named theorems may get other bound names and lose hypotheses,
    /// because whoever uses them can do with that.
    pub loose: bool,
}

impl Outline {
    /// The premises of `i`, with new proofs for type definitions.
    pub fn premises<'a>(&'a self, p: &'a Proof, i: Thm) -> &'a [Thm] {
        if p.rule(i) == Rule::TypeDef {
            if let Some(x) = self.typedef_premises.iter().find(|x| x.0 == i) {
                return std::slice::from_ref(&x.1);
            }
        }
        p.premises(i)
    }
}

/// All axioms and definitions and the inferences that they and the named
/// theorems need, in an order in which they can be replayed: premises and
/// the definitions of the constants and types that are mentioned come
/// first, and axioms and definitions keep their original order. Fails if
/// there is no such order.
///
/// Cost: linear in the proof, and in its terms if the order is not that of the
/// proof.
pub fn schedule(p: &Proof, o: &Outline) -> Result<Vec<Thm>> {
    schedule_lines(p, o, &needed(p, o), None, definitions(p), o.order.as_deref().unwrap_or(&[]))
}

/// All axioms and definitions, and the inferences that they and the named
/// theorems need. Nobody has to look at the terms, which can only need
/// definitions.
pub fn needed(p: &Proof, o: &Outline) -> Bits {
    let mut lines = Bits::new(p.len() as usize);
    let premises = o.typedef_premises.iter().map(|x| x.1);
    definitions(p).into_iter().chain(o.named.iter().map(|x| x.0)).chain(premises).for_each(|i| lines.set(i));
    // Premises have smaller numbers. Only a type definition can have a new
    // one, and that is in the set already.
    for i in (0..p.len()).rev() {
        if lines.get(i) {
            o.premises(p, i).iter().for_each(|&j| lines.set(j));
        }
    }
    lines
}

/// The axioms and definitions of a proof, in its order.
pub fn definitions(p: &Proof) -> Vec<Thm> {
    (0..p.len()).filter(|&i| p.rule(i).is_definition()).collect()
}

/// As [`schedule`], for `lines`, if the lines in `before` are there already.
/// The two together contain what they need. `definitions` are the axioms and
/// definitions among the lines, in the order wanted; `order` is the order
/// wanted for the rest, which may be incomplete.
pub fn schedule_lines(
    p: &Proof,
    o: &Outline,
    lines: &Bits,
    before: Option<&Bits>,
    definitions: Vec<Thm>,
    order: &[Thm],
) -> Result<Vec<Thm>> {
    // An inference comes after its premises, and after the definitions of what
    // it mentions, since before them there is no such term.
    let rising = definitions.windows(2).all(|x| x[0] < x[1]);
    if order.is_empty() && before.is_none() && o.typedef_premises.is_empty() && rising {
        return Ok(lines.iter().collect());
    }
    let mut s = Scheduler {
        p,
        o,
        state: vec![State::New; p.len() as usize],
        terms: Bits::new(p.term_count()),
        types: Bits::new(p.type_count()),
        definitions,
        next_definition: 0,
        out: Vec::with_capacity(lines.count()),
    };
    if let Some(before) = before {
        before.iter().for_each(|i| s.state[i as usize] = State::Done);
    }
    for i in order.iter().copied().filter(|&i| lines.get(i)).chain(lines.iter()) {
        s.visit(i)?;
    }
    Ok(s.out)
}

/// Lines of a proof with everything that they need.
///
/// A result that should say the same as before has to keep all axioms and
/// definitions, even if a shorter proof does without them. (Pruning the
/// input has removed those that the theorems do not depend on.)
pub struct Selection {
    pub lines: Bits,
    pub terms: Bits,
    pub types: Bits,
}

impl Selection {
    pub fn new(p: &Proof, o: &Outline, lines: impl IntoIterator<Item = Thm>) -> Selection {
        Self::collect(p, o, lines, true)
    }

    /// The definitions that the definition `i` needs in its statement or in
    /// its justification, but not what these need.
    pub fn definitions_behind(p: &Proof, o: &Outline, i: Thm) -> Vec<Thm> {
        Self::collect(p, o, [i], false).lines.iter().filter(|&j| j != i && p.rule(j).is_definition()).collect()
    }

    fn collect(p: &Proof, o: &Outline, lines: impl IntoIterator<Item = Thm>, enter: bool) -> Selection {
        let mut m = Marker {
            p,
            o,
            enter,
            todo: vec![],
            found: Selection { lines: Bits::new(p.len() as usize), terms: Bits::new(p.term_count()), types: Bits::new(p.type_count()) },
        };
        for i in lines {
            if m.found.lines.add(i) {
                m.todo.push(i);
            }
        }
        m.run();
        m.found
    }
}

struct Marker<'a> {
    p: &'a Proof,
    o: &'a Outline,
    /// follow the needs of definitions, too?
    enter: bool,
    todo: Vec<Thm>,
    found: Selection,
}

impl Marker<'_> {
    fn run(&mut self) {
        while let Some(i) = self.todo.pop() {
            for &j in self.o.premises(self.p, i) {
                self.thm(j);
            }
            for &t in self.p.term_args(i) {
                self.term(t);
            }
            for &y in self.p.type_args(i) {
                self.ty(y);
            }
        }
    }
    fn thm(&mut self, i: Thm) {
        if self.found.lines.add(i) && (self.enter || !self.p.rule(i).is_definition()) {
            self.todo.push(i);
        }
    }
    fn ty(&mut self, y: Ty) {
        if !self.found.types.add(y) {
            return;
        }
        if let Type::App(n, args) = self.p.ty(y) {
            if let Some(d) = self.p.type_definition_of(n) {
                self.thm(d);
            }
            args.iter().for_each(|&a| self.ty(a));
        }
    }
    fn term(&mut self, t: Tm) {
        if !self.found.terms.add(t) {
            return;
        }
        self.ty(self.p.type_of(t));
        match self.p.term(t) {
            Term::Const { name, .. } => {
                if let Some(d) = self.p.definition_of(name) {
                    self.thm(d);
                }
            }
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                self.term(a);
                self.term(b);
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    New,
    Active,
    Done,
}

struct Scheduler<'a> {
    p: &'a Proof,
    o: &'a Outline,
    state: Vec<State>,
    /// terms and types whose definitions are out
    terms: Bits,
    types: Bits,
    definitions: Vec<Thm>,
    next_definition: usize,
    out: Vec<Thm>,
}

impl Scheduler<'_> {
    fn visit(&mut self, i: Thm) -> Result<()> {
        match self.state[i as usize] {
            State::Done => return Ok(()),
            State::Active => return Err("the proof is circular: a definition is used in its own justification".into()),
            State::New => self.state[i as usize] = State::Active,
        }
        for &j in self.o.premises(self.p, i) {
            self.visit(j)?;
        }
        // without a further definition, everything is there that a term needs
        if self.next_definition < self.definitions.len() {
            for &t in self.p.term_args(i) {
                self.term(t)?;
            }
            for &y in self.p.type_args(i) {
                self.ty(y)?;
            }
        }
        if self.p.rule(i).is_definition() {
            while self.definitions[self.next_definition] != i {
                self.visit(self.definitions[self.next_definition])?;
            }
            self.next_definition += 1;
        }
        self.state[i as usize] = State::Done;
        self.out.push(i);
        Ok(())
    }
    fn ty(&mut self, y: Ty) -> Result<()> {
        if !self.types.add(y) {
            return Ok(());
        }
        if let Type::App(n, args) = self.p.ty(y) {
            if let Some(d) = self.p.type_definition_of(n) {
                self.visit(d)?;
            }
            for &a in args {
                self.ty(a)?;
            }
        }
        Ok(())
    }
    fn term(&mut self, t: Tm) -> Result<()> {
        if !self.terms.add(t) {
            return Ok(());
        }
        self.ty(self.p.type_of(t))?;
        match self.p.term(t) {
            Term::Const { name, .. } => match self.p.definition_of(name) {
                Some(d) => self.visit(d),
                None => Ok(()),
            },
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                self.term(a)?;
                self.term(b)
            }
            _ => Ok(()),
        }
    }
}

/// Copies what the outline needs into a fresh proof, in the order of
/// [`schedule`]. In the result every inference is needed, and premises have
/// smaller numbers. The kernel copies the inferences without running them
/// again; with the feature `check-copies`, it does both and compares.
pub fn compact(p: &mut Proof, o: &Outline, threads: usize) -> Result<(Proof, Outline)> {
    let lines = schedule(p, o)?;
    let premises: BTreeMap<Thm, Thm> = o.typedef_premises.iter().copied().collect();
    let premise = |i: Thm| premises.get(&i).copied();
    let (new, thms) = p.extract(&lines, premise, threads)?;
    if cfg!(any(test, feature = "check-copies")) {
        let (derived, _) = compact_renamed(p, o, Renamed::default())?;
        assert_eq!(new.differs_from(&derived), None, "a copy says something else than the inferences");
    }
    let named = o.named.iter().map(|(i, s)| (thms[*i as usize], s.clone())).collect();
    Ok((new, Outline { named, loose: o.loose, ..Default::default() }))
}

/// As [`compact()`], with other names for some constants and types. All
/// inferences are run again, because other names could change what they give.
pub fn compact_renamed(p: &Proof, o: &Outline, renamed: Renamed) -> Result<(Proof, Outline)> {
    let mut c = Copier::new(p);
    c.renamed = renamed;
    for i in schedule(p, o)? {
        c.thm(i, o)?;
    }
    let named = o.named.iter().map(|(i, s)| (c.thms[*i as usize], s.clone())).collect();
    Ok((c.to, Outline { named, loose: o.loose, ..Default::default() }))
}

/// Runs every inference of a compact proof again, and fails if one of them does
/// not give what the proof says. For proofs that nobody reads again:
/// [`compact()`] has copied their inferences without running them.
///
/// With several threads, they run in pieces, and premises from another piece
/// are taken as the proof states them. As they have smaller numbers, all
/// statements are right by induction if all pieces are accepted, see
/// [`Piece`]. The first piece has all definitions.
pub fn run_again(p: &Proof, o: &Outline, threads: usize) -> Result<()> {
    let wrong = |i: Thm| Error::from(format!("inference {i} does not give what the proof says"));
    if let Some(i) = (0..p.len()).find(|&i| p.rule(i) == Rule::Given) {
        return Err(format!("theorem {i} has no proof").into());
    }
    if threads <= 1 {
        let (derived, _) = compact_renamed(p, o, Renamed::default())?;
        return p.differs_from(&derived).map_or(Ok(()), |i| Err(wrong(i)));
    }
    let run = |piece: &mut Piece, lines: Range<Thm>| -> Result<()> {
        for i in lines {
            let (rule, args) = (p.rule(i), p.args(i));
            let (args, names) = match rule {
                Rule::Define => (&args[..1], p.name_str(args[1])),
                Rule::TypeDef => (&args[..3], p.typedef_names(i)),
                _ => (args, ""),
            };
            if p.premises(i).iter().any(|&j| j >= i) {
                return Err(wrong(i));
            }
            piece.run(i, rule, args, names).map_err(|e| format!("{}: {e}", wrong(i)))?;
        }
        Ok(())
    };
    let first_end = (0..p.len()).rev().find(|&i| p.rule(i).is_definition() || p.rule(i) == Rule::TypeDefRep).map_or(0, |i| i + 1);
    let mut first = Piece::first(p);
    run(&mut first, 0..first_end)?;
    let pieces: Vec<Range<Thm>> = (first_end..p.len()).step_by(PIECE).map(|i| i..p.len().min(i.saturating_add(PIECE as Thm))).collect();
    let mut found = vec![];
    let look = |_: &(), _: &mut (), piece: &Range<Thm>| run(&mut Piece::after(&first), piece.clone());
    let next = |_: &mut (), _: &[_], more: Vec<Result<()>>, _: &[_]| found.extend(more);
    in_batches(threads, pieces.len().max(1), &pieces, (), || (), look, next);
    assert_eq!(found.len(), pieces.len());
    found.into_iter().collect()
}

/// Inferences that a thread runs at once in [`run_again`].
const PIECE: usize = if cfg!(test) { 20 } else { 1 << 17 };

/// Other names for constants and types that a proof defines.
#[derive(Clone, Default)]
pub struct Renamed {
    pub constants: BTreeMap<String, String>,
    pub types: BTreeMap<String, String>,
}

impl compact::order::Names for Renamed {
    fn constant<'a>(&'a self, s: &'a str) -> &'a str {
        self.constant(s)
    }
    fn operator<'a>(&'a self, s: &'a str) -> &'a str {
        self.ty(s)
    }
}

impl Renamed {
    pub fn is_empty(&self) -> bool {
        self.constants.is_empty() && self.types.is_empty()
    }
    pub fn constant<'a>(&'a self, s: &'a str) -> &'a str {
        self.constants.get(s).map_or(s, |s| s)
    }
    pub fn ty<'a>(&'a self, s: &'a str) -> &'a str {
        self.types.get(s).map_or(s, |s| s)
    }
    /// The names field of a type definition: `]type]constant]constant]`.
    pub fn typedef(&self, names: &str) -> String {
        let part = |(k, s)| match k {
            1 => self.ty(s),
            2 | 3 => self.constant(s),
            _ => s,
        };
        names.split(']').enumerate().map(part).collect::<Vec<_>>().join("]")
    }
}

/// Translates terms and inferences of one proof into another one.
pub struct Copier<'a> {
    from: &'a Proof,
    pub to: Proof,
    pub thms: Vec<Thm>,
    /// names in the target that differ
    pub renamed: Renamed,
    /// `!t` for each term that is there, else 0. So a copier for a small
    /// part of a proof uses little memory.
    terms: Vec<Tm>,
    types: Vec<Ty>,
}

impl<'a> Copier<'a> {
    pub fn new(from: &'a Proof) -> Self {
        Self::into(from, Proof::new())
    }
    pub fn into(from: &'a Proof, to: Proof) -> Self {
        Copier {
            thms: vec![NONE; from.len() as usize],
            terms: vec![0; from.term_count()],
            types: vec![0; from.type_count()],
            renamed: Renamed::default(),
            from,
            to,
        }
    }
    pub fn ty(&mut self, y: Ty) -> Result<Ty> {
        if self.types[y as usize] == 0 {
            self.types[y as usize] = !match self.from.ty(y) {
                Type::Var(n) => {
                    let n = self.to.name(self.from.name_str(n));
                    self.to.type_var(n)
                }
                Type::App(n, args) => {
                    let args = args.iter().map(|&a| self.ty(a)).collect::<Result<Vec<_>>>()?;
                    let n = self.to.name(self.renamed.ty(self.from.name_str(n)));
                    self.to.type_operator(n, &args)?
                }
            };
        }
        Ok(!self.types[y as usize])
    }
    /// A named term.
    pub fn term(&mut self, t: Tm) -> Result<Tm> {
        if self.terms[t as usize] == 0 {
            self.terms[t as usize] = !match self.from.term(t) {
                Term::Var { name, ty } => {
                    let (n, y) = (self.to.name(self.from.name_str(name)), self.ty(ty)?);
                    self.to.var(n, y)
                }
                Term::Const { name, ty } => {
                    let (n, y) = (self.to.name(self.renamed.constant(self.from.name_str(name))), self.ty(ty)?);
                    self.to.constant(n, y)?
                }
                Term::App { fun, arg } => {
                    let (f, x) = (self.term(fun)?, self.term(arg)?);
                    self.to.app(f, x)
                }
                Term::Abs { var, body } => {
                    let (v, b) = (self.term(var)?, self.term(body)?);
                    self.to.abs(v, b)
                }
                _ => return Err("nameless term in a proof".into()),
            };
        }
        Ok(!self.terms[t as usize])
    }
    /// States theorem `i` in the target without a proof, as number `number`.
    pub fn given(&mut self, i: Thm, number: Thm) -> Result<Thm> {
        let from = self.from;
        let named = |&t: &Tm| from.known_named(t).ok_or("a hypothesis has no bound names");
        let hyps = from.hyps(from.hyps_id(i)).iter().map(named).collect::<std::result::Result<Vec<Tm>, _>>()?;
        let hyps = hyps.into_iter().map(|t| self.term(t)).collect::<Result<Vec<Tm>>>()?;
        let concl = self.term(from.concl(i))?;
        let r = self.to.given_from(number, concl, &hyps)?;
        self.thms[i as usize] = r;
        Ok(r)
    }
    /// Runs inference `i` in the target; its premises must be there.
    pub fn thm(&mut self, i: Thm, o: &Outline) -> Result<Thm> {
        self.thm_unless(i, o, |_, _| None)
    }
    /// The same, but if `known` has a theorem for the resulting sequent, that
    /// one is used. Axioms and definitions are always copied.
    pub fn thm_unless(&mut self, i: Thm, o: &Outline, known: impl FnOnce(&Proof, (Hyps, Tm)) -> Option<Thm>) -> Result<Thm> {
        let from = self.from;
        let rule = from.rule(i);
        let r = match rule {
            Rule::Axiom => {
                let t = self.term(from.arg(i, 0))?;
                self.to.axiom(t)?
            }
            Rule::Define => {
                // `c = t`, where c is a variable
                let t = self.term(from.dest_eq(from.arg(i, 0)).ok_or("bad definition")?.1)?;
                let c = self.to.name(self.renamed.constant(from.name_str(from.arg(i, 1))));
                let c = self.to.var(c, self.to.type_of(t));
                let t = self.to.eq(c, t);
                self.to.define(t)?
            }
            Rule::TypeDef => {
                let (y, t) = (self.ty(from.arg(i, 0))?, self.term(from.arg(i, 1))?);
                let th = self.exact(o.premises(from, i)[0])?;
                let names = self.renamed.typedef(from.typedef_names(i));
                self.to.type_def(y, t, th, &names)?
            }
            Rule::Given => {
                let terms = from.term_args(i).iter().map(|&t| self.term(t)).collect::<Result<Vec<_>>>()?;
                self.to.given_from(from.arg(i, 0), terms[0], &terms[1..])?
            }
            _ => {
                let mut args = Vec::with_capacity(from.args(i).len());
                // terms come before the premise in ABS, else after
                if rule == Rule::Abs {
                    args.push(self.term(from.arg(i, 0))?);
                }
                for &j in from.premises(i) {
                    args.push(self.done(j)?);
                }
                if rule != Rule::Abs {
                    for &t in from.term_args(i) {
                        args.push(self.term(t)?);
                    }
                    for &y in from.type_args(i) {
                        args.push(self.ty(y)?);
                    }
                }
                self.to.infer_new(rule, &args, known)?
            }
        };
        self.thms[i as usize] = r;
        Ok(r)
    }
    /// The copy of theorem `i` with exactly its bound names. (Its hypotheses
    /// are those of `i` already.)
    pub fn exact(&mut self, i: Thm) -> Result<Thm> {
        let (th, goal) = (self.done(i)?, self.term(self.from.concl(i))?);
        if self.to.concl(th) == goal {
            return Ok(th);
        }
        let e = self.to.refl(goal)?;
        self.to.eq_mp(e, th)
    }
    fn done(&self, i: Thm) -> Result<Thm> {
        match self.thms[i as usize] {
            NONE => Err(Error::from("premise is not there yet")),
            j => Ok(j),
        }
    }
}

/// Makes a theorem that is alpha-equivalent to `old` and may have fewer
/// hypotheses into exactly the statement of `old`. At most two steps for
/// the bound names, and three for each missing hypothesis.
pub fn restate(p: &mut Proof, new: Thm, old: Thm) -> Result<Thm> {
    let (goal, h) = (p.concl(old), p.hyps_id(old));
    let mut th = new;
    if p.concl(th) != goal {
        let e = p.refl(goal)?;
        th = p.eq_mp(e, th)?;
    }
    if !p.hyps_subset(p.hyps_id(th), h) {
        return Err("a theorem got new hypotheses".into());
    }
    let missing: Vec<Tm> = p.hyps(h).iter().copied().filter(|&a| !p.hyps_contain(p.hyps_id(th), a)).collect();
    for a in missing {
        // a |- a and G |- c give a, G |- a = c, and so a, G |- c
        let a = p.named(a);
        let a = p.assume(a)?;
        let e = p.deduct(a, th)?;
        th = p.eq_mp(e, a)?;
    }
    Ok(th)
}

/// Repairs the statements after a pass: `after` proves the theorems of
/// `before`, in the same order, up to alpha-equivalence and weakening.
pub fn restate_all(p: &mut Proof, before: &Outline, after: &mut Outline) -> Result<()> {
    if before.named.len() != after.named.len() || before.named.iter().zip(&after.named).any(|(a, b)| a.1 != b.1) {
        return Err("the pass changed the list of named theorems".into());
    }
    after.loose = before.loose;
    for (old, new) in before.named.iter().zip(&mut after.named) {
        if before.loose {
            let ((h, c), (g, d)) = (p.sequent(old.0), p.sequent(new.0));
            if c != d || !p.hyps_subset(g, h) {
                return Err("a theorem says something else".into());
            }
        } else {
            new.0 = restate(p, new.0, old.0)?;
        }
    }
    for x in &mut after.typedef_premises {
        x.1 = restate(p, x.1, p.premises(x.0)[0])?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::random_proof;

    /// Running all inferences again gives the same proof as a copy, and the
    /// copy knows its terms.
    #[test]
    fn a_copy_says_what_its_inferences_say() {
        for seed in 0..300 {
            let (mut p, o) = random_proof(seed, 150);
            let (derived, x) = compact_renamed(&p, &o, Renamed::default()).unwrap();
            let (mut copy, y) = compact(&mut p, &o, 1 + seed as usize % 3).unwrap();
            assert_eq!(x.named, y.named);
            assert_eq!(copy.differs_from(&derived), None);
            (1..4).for_each(|threads| run_again(&copy, &y, threads).unwrap());
            copy.wake(1 + seed as usize % 3);
            for t in 0..copy.term_count() as Tm {
                let again = match copy.term(t) {
                    Term::Var { name, ty } => copy.var(name, ty),
                    Term::Const { name, ty } => copy.constant(name, ty).unwrap(),
                    Term::App { fun, arg } => copy.app(fun, arg),
                    Term::Abs { var, body } => copy.abs(var, body),
                    Term::Bound { index, ty } => copy.bound(index, ty),
                    Term::Lam { ty, body } => copy.lam(ty, body),
                };
                assert_eq!(again, t);
            }
            // every rule gives the same theorem again, with the same ids
            for i in 0..copy.len() {
                let (rule, args) = (copy.rule(i), copy.args(i).to_vec());
                if !rule.is_definition() {
                    let j = copy.infer(rule, &args).unwrap();
                    let (old, new) = (copy.sequent(i), copy.sequent(j));
                    assert_eq!((copy.concl(j), new), (copy.concl(i), old));
                }
            }
        }
    }

    /// The comparison finds a changed premise and a missing line.
    #[test]
    fn different_proofs_differ() {
        let (mut p, o) = random_proof(3, 100);
        let (mut a, _) = compact(&mut p, &o, 1).unwrap();
        a.wake(1);
        let mut b = a.clone();
        let t = b.concl(b.len() - 1);
        b.refl(t).unwrap();
        assert_eq!(a.differs_from(&b), Some(a.len()));
        assert_eq!(b.differs_from(&a), Some(a.len()));
        let mut c = a.clone();
        c.refl(a.concl(0)).unwrap();
        assert_eq!(b.differs_from(&c).is_some(), t != a.concl(0));
    }
}
