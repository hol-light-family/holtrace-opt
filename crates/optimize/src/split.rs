//! Several traces with common parts.
//!
//! Proofs about similar programs share most of their library. The base has
//! what proofs of different kinds need, the file of a family has what else
//! some similar proofs share, and the delta of an input has the rest. These
//! files are a tree (see [`families`](crate::families)). All of them are
//! pieces of an ordinary trace: the numbers of each continue those of the
//! piece above it. So all files from the base to the delta of an input, one
//! after the other, are a trace that proves its theorems. A checker needs
//! nothing new for this and trusts nothing new, as long as it replays all of
//! them.
//!
//! The base comes first, so its definitions come before those of the other
//! pieces. An input must still say its definitions in its own order. So if
//! it says `a` before `b`, and `b` is in the base, then `a` has to be there,
//! too. Not in the base are
//! - axioms that some input does not have;
//! - definitions that the inputs say in different orders, and different
//!   definitions of a name that they say;
//! - everything that needs one of these.
//!
//! The same holds for the file of a family and its members. A name can stand
//! for one thing in one family and for another in the next. If a name has
//! several definitions, those that no input of a file says have other names
//! there.

use crate::families::{count, has, Set, Tree};
use crate::merge::{order, Merged, Merger};
use crate::outline::{definitions, Outline, Renamed, Selection};
use crate::trace::claims::Claims;
use crate::trace::layout::Part;
use crate::trace::read::Reader;
use crate::trace::write::{Emitter, Numbers, Size};
use inspect::util::{Bits, FastMap};
use inspect::{Proof, Result, Rule, Term, Thm, Tm, Type};
use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::io::Write;

/// Which lines go where.
pub struct Split<'a> {
    m: &'a Merged,
    /// what each input says
    says: Vec<Vec<Thm>>,
    /// each comes after the piece that it continues
    pub pieces: Vec<Piece>,
    /// to try several orders of the lines at the same time
    pub threads: usize,
}

/// The base, the file of a family, or a delta.
#[derive(Default)]
pub struct Piece {
    /// the piece that this one continues
    pub after: Option<usize>,
    /// the inputs whose traces have this piece
    pub inputs: Vec<usize>,
    /// is it a delta?
    pub last: bool,
    lines: Bits,
    /// the lines of the pieces before
    before: Option<Bits>,
    /// the axioms and definitions among the lines, in the order wanted
    definitions: Vec<Thm>,
    /// terms that several inputs need, perhaps without a line here
    terms: Vec<Tm>,
    o: Outline,
    /// new names of what the inputs define in different ways
    names: Renamed,
}

impl<'a> Split<'a> {
    /// `weight` says what a byte costs that a check of one input reads, if a
    /// byte in a file costs 1. Without `families` there are no files between
    /// the base and the deltas.
    pub fn new(m: &'a Merged, weight: f64, families: bool) -> Result<Split<'a>> {
        let (p, o) = (&m.proof, &m.outline);
        let says = m.says();
        let needed: Vec<Selection> = m
            .inputs
            .iter()
            .zip(&says)
            .map(|(x, s)| Selection::new(p, o, o.named[x.theorems.clone()].iter().map(|n| n.0).chain(s.iter().copied())))
            .collect();
        let users = Users::new(p, &needed);
        let tree = match families {
            true => Tree::find(users.bytes(p), needed.len(), weight),
            false => Tree::flat(needed.len(), weight),
        };
        let mut s = Split { m, says, pieces: vec![], threads: 1 };
        // the piece for each node of the tree, or the one above if it is empty
        let mut place: Vec<usize> = vec![];
        for (k, x) in tree.nodes.iter().enumerate() {
            let after = x.above.map(|a| place[a]);
            let inputs: Vec<usize> = (0..needed.len()).filter(|&i| has(&x.proofs, i)).collect();
            let piece = match (x.below.is_empty(), after) {
                (true, Some(after)) => s.delta(inputs[0], after, &needed[inputs[0]])?,
                _ => s.shared(inputs, after, &users, |u| tree.fits(k, u))?,
            };
            match after {
                Some(after) if !piece.last && piece.lines.count() == 0 => place.push(after),
                _ => {
                    place.push(s.pieces.len());
                    s.pieces.push(piece);
                }
            }
        }
        Ok(s)
    }

    /// The lines of a piece and those before it.
    fn up_to(&self, k: usize) -> Bits {
        let x = &self.pieces[k];
        let mut all = x.lines.clone();
        x.before.iter().for_each(|b| b.iter().for_each(|i| all.set(i)));
        all
    }

    /// The names in a piece for these inputs, and the definitions that cannot
    /// be there because the inputs say another one of the same name, too.
    fn names(&self, inputs: &[usize], after: Option<usize>) -> (Renamed, Vec<Thm>) {
        let (mut names, several) = self.m.names_for(inputs);
        if let Some(k) = after {
            // that piece is also for these inputs, so what has its old name
            // there is the only thing of this name that they say
            let before = &self.pieces[k].names;
            names.constants.extend(before.constants.clone());
            names.types.extend(before.types.clone());
        }
        (names, several.into_iter().map(|x| x.0).collect())
    }

    /// The piece for what `belongs` says of the inputs that need a line.
    fn shared(&self, inputs: Vec<usize>, after: Option<usize>, users: &Users, belongs: impl Fn(&Set) -> bool) -> Result<Piece> {
        let p = &self.m.proof;
        let before = after.map(|k| self.up_to(k));
        let (names, several) = self.names(&inputs, after);
        let belongs: Vec<bool> = users.sets.iter().map(belongs).collect();
        let mut wanted = Bits::new(p.len() as usize);
        (0..p.len()).filter(|&i| belongs[users.lines[i as usize] as usize]).for_each(|i| wanted.set(i));
        let (lines, definitions) = self.choose(&inputs, before.as_ref(), several, wanted);
        // `c`, `(=) c` and `c = t` can be written before the definition of c,
        // but c may have another name in the piece with the definition
        let mut later = BTreeSet::new();
        let there = |i: Thm| lines.get(i) || before.as_ref().is_some_and(|b| b.get(i));
        for i in definitions_of(p).filter(|&i| p.rule(i) == Rule::Define && self.m.is_renamed(i) && !there(i)) {
            let equation = p.arg(i, 0);
            later.insert(equation);
            if let Term::App { fun, .. } = p.term(equation) {
                later.insert(fun);
                if let Term::App { arg, .. } = p.term(fun) {
                    later.insert(arg);
                }
            }
        }
        let terms = (0..p.term_count() as u32).filter(|&t| belongs[users.terms[t as usize] as usize] && !later.contains(&t)).collect();
        Ok(Piece { after, inputs, lines, before, definitions, terms, names, ..Default::default() })
    }

    /// Finds out which of the wanted lines can be in a piece for these
    /// inputs, after the lines in `before`, and in which order it says its
    /// axioms and definitions. Those in `outside` cannot be there.
    fn choose(&self, inputs: &[usize], before: Option<&Bits>, mut outside: Vec<Thm>, mut wanted: Bits) -> (Bits, Vec<Thm>) {
        let (p, o) = (&self.m.proof, &self.m.outline);
        let new = |i: &Thm| !before.is_some_and(|b| b.get(*i));
        let says: Vec<Vec<Thm>> = inputs.iter().map(|&k| self.says[k].iter().copied().filter(new).collect()).collect();
        let everywhere = |i: &Thm| says.iter().all(|s| s.contains(i));
        outside.extend(definitions_of(p).filter(|i| p.rule(*i) == Rule::Axiom && new(i) && !everywhere(i)));
        loop {
            let banned = needs_one_of(p, &outside);
            let has = |i: Thm| wanted.get(i) && !banned.get(i);
            // definitions that come before one of this piece, but are not there
            let (mut add, mut remove) = (vec![], vec![]);
            for chain in &says {
                let last = chain.iter().rposition(|&d| has(d)).unwrap_or(0);
                let missing: Vec<Thm> = chain[..last].iter().copied().filter(|&d| !has(d)).collect();
                match missing.iter().position(|&d| banned.get(d)) {
                    None => add.extend(missing),
                    // what follows a banned one cannot be here either
                    Some(k) => {
                        let from = chain.iter().position(|&d| d == missing[k]).unwrap_or(0);
                        remove.extend(chain[from..].iter().copied().filter(|&d| has(d)));
                    }
                }
            }
            if !remove.is_empty() {
                outside.extend(remove);
            } else if !add.is_empty() {
                Selection::new(p, o, add).lines.iter().for_each(|i| wanted.set(i));
            } else {
                let mut lines = Bits::new(p.len() as usize);
                wanted.iter().filter(|&i| has(i) && new(&i)).for_each(|i| lines.set(i));
                match order(p, o, &lines, &says) {
                    Ok(definitions) => return (lines, definitions),
                    Err(stuck) => outside.extend(stuck),
                }
            }
        }
    }

    /// The rest of input `k`.
    fn delta(&self, k: usize, after: usize, needed: &Selection) -> Result<Piece> {
        let p = &self.m.proof;
        let o = self.m.theorems_of(&[k])?;
        let before = self.up_to(after);
        let mut lines = Bits::new(p.len() as usize);
        needed.lines.iter().filter(|&i| !before.get(i)).for_each(|i| lines.set(i));
        // only a type definition needs a proof, perhaps one of another input
        let late = |_| format!("the common proof for a type definition needs a definition that input {} has only later", k + 1);
        let definitions = order(p, &o, &lines, &self.says[k..=k]).map_err(late)?;
        let names = self.names(&[k], Some(after)).0;
        Ok(Piece { after: Some(after), inputs: vec![k], last: true, lines, before: Some(before), definitions, terms: vec![], o, names })
    }

    fn part(&self, k: usize) -> Part<'_> {
        let x = &self.pieces[k];
        Part {
            p: &self.m.proof,
            o: &x.o,
            lines: &x.lines,
            definitions: x.definitions.clone(),
            terms: x.terms.clone(),
            before: x.before.as_ref(),
            renamed: Some(&x.names),
            claims: self.m.claims.as_ref(),
            later: (k + 1..self.pieces.len()).filter(|&j| self.pieces[j].after == Some(k)).map(|j| self.part(j)).collect(),
            threads: self.threads,
        }
    }

    /// Writes piece `k`. `at` has the numbers of the piece that it continues.
    pub fn write(&self, k: usize, at: Option<&Numbers>, out: &mut dyn Write) -> Result<(Size, Numbers)> {
        self.part(k).write(at, out)
    }
}

fn definitions_of(p: &Proof) -> impl Iterator<Item = Thm> {
    definitions(p).into_iter()
}

/// The inputs that need each line and each term.
struct Users {
    sets: Vec<Set>,
    /// for each line and term the number of its set
    lines: Vec<u32>,
    terms: Vec<u32>,
}

impl Users {
    fn new(p: &Proof, needed: &[Selection]) -> Users {
        let mut numbers = FastMap::<Set, u32>::default();
        let mut sets = vec![];
        let mut set = vec![0; needed.len().div_ceil(64)];
        let mut number = |has: &dyn Fn(&Selection) -> bool| {
            set.fill(0);
            needed.iter().enumerate().filter(|x| has(x.1)).for_each(|(k, _)| set[k / 64] |= 1 << (k % 64));
            numbers.get(&set).copied().unwrap_or_else(|| {
                numbers.insert(set.clone(), sets.len() as u32);
                sets.push(set.clone());
                sets.len() as u32 - 1
            })
        };
        let lines = (0..p.len()).map(|i| number(&|s| s.lines.get(i))).collect();
        let terms = (0..p.term_count() as u32).map(|t| number(&|s| s.terms.get(t))).collect();
        Users { sets, lines, terms }
    }

    /// The bytes that exactly each set of inputs needs, if one file has
    /// everything: first what most of them need, so that a term is written
    /// before a line that fewer need.
    fn bytes(&self, p: &Proof) -> Vec<(Set, u64)> {
        let sizes: Vec<usize> = self.sets.iter().map(count).collect();
        let size = |i: Thm| sizes[self.lines[i as usize] as usize];
        let mut lines: Vec<Thm> = (0..p.len()).filter(|&i| size(i) > 0).collect();
        lines.sort_by_key(|&i| (Reverse(size(i)), i));
        let o = Outline::default();
        let mut e = Emitter::new(p, &o, None, None, None);
        let (mut bytes, mut written) = (vec![0; self.sets.len()], 0);
        let mut count = |e: &Emitter, set: u32| {
            bytes[set as usize] += e.bytes() - written;
            written = e.bytes();
        };
        for i in lines {
            for &t in p.term_args(i) {
                self.subterms(p, &mut e, t, &mut count);
            }
            e.thm(i);
            count(&e, self.lines[i as usize]);
        }
        self.sets.iter().cloned().zip(bytes).collect()
    }

    fn subterms(&self, p: &Proof, e: &mut Emitter, t: Tm, count: &mut dyn FnMut(&Emitter, u32)) {
        if e.has_term(t) {
            return;
        }
        if let Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } = p.term(t) {
            self.subterms(p, e, a, count);
            self.subterms(p, e, b, count);
        }
        e.term(t);
        count(e, self.terms[t as usize]);
    }
}

/// Writes the delta of a further proof for a base that is there already. If
/// `any_order` holds, the result may say its definitions in another order. The
/// proof is compact, and none of its hypotheses has bound variables. Fails if
/// the base has axioms that the proof does not have, or if it says one of its
/// definitions in another way or place. The delta has claims if the base has.
pub fn write_delta_for(base: &Reader, p: &Proof, o: &Outline, any_order: bool, out: &mut dyn Write) -> Result<Size> {
    let len = base.p.len();
    let mut m = Merger::over(base.p.clone());
    m.add(p, o)?;
    let (mut p, o, says) = m.finish_over()?;
    if (0..len).any(|i| p.rule(i) == Rule::Axiom && !says.contains(&i)) {
        return Err("the base has an axiom that this proof does without".into());
    }
    // definitions of the base have to come first here, too, in its order
    if let Some(w) = says.windows(2).find(|w| w[0] > w[1] && !any_order) {
        let [first, second] = [w[0], w[1]].map(|i| p.show_thm(i, 60));
        return Err(format!("the base has {second}, but not {first} before it, as this proof does").into());
    }
    let mut before = Bits::new(p.len() as usize);
    (0..len).for_each(|i| before.set(i));
    let mut lines = Bits::new(p.len() as usize);
    let roots = o.named.iter().map(|n| n.0).chain(says.iter().copied());
    Selection::new(&p, &o, roots).lines.iter().filter(|&i| i >= len).for_each(|i| lines.set(i));
    let definitions = lines.iter().filter(|&i| p.rule(i).is_definition()).collect();
    let claims = base.claims().then(|| Claims::new(&mut p));
    let part = Part {
        p: &p,
        o: &o,
        lines: &lines,
        definitions,
        terms: vec![],
        before: Some(&before),
        renamed: None,
        claims: claims.as_ref(),
        later: vec![],
        threads: 1,
    };
    part.write(Some(&base.numbers(&p)), out).map(|x| x.0)
}

/// The lines that need one of these axioms and definitions, directly or
/// indirectly, and these themselves. Linear in the proof and its terms: what
/// a line needs has a smaller number.
fn needs_one_of(p: &Proof, some: &[Thm]) -> Bits {
    let mut lines = Bits::new(p.len() as usize);
    if some.is_empty() {
        return lines;
    }
    some.iter().for_each(|&i| lines.set(i));
    // the numbers of terms and types do not tell which definitions come
    // before them, so repeat until nothing changes
    loop {
        let before = lines.count();
        let mut types = Bits::new(p.type_count());
        for y in 0..p.type_count() as u32 {
            if let Type::App(n, args) = p.ty(y) {
                if p.type_definition_of(n).is_some_and(|d| lines.get(d)) || args.iter().any(|&a| types.get(a)) {
                    types.set(y);
                }
            }
        }
        let mut terms = Bits::new(p.term_count());
        for t in 0..p.term_count() as u32 {
            let inside = match p.term(t) {
                Term::Const { name, .. } => p.definition_of(name).is_some_and(|d| lines.get(d)),
                Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => terms.get(a) || terms.get(b),
                Term::Lam { body, .. } => terms.get(body),
                Term::Var { .. } | Term::Bound { .. } => false,
            };
            if inside || types.get(p.type_of(t)) {
                terms.set(t);
            }
        }
        for i in 0..p.len() {
            if p.premises(i).iter().any(|&j| lines.get(j))
                || p.term_args(i).iter().any(|&t| terms.get(t))
                || p.type_args(i).iter().any(|&y| types.get(y))
            {
                lines.set(i);
            }
        }
        if lines.count() == before {
            return lines;
        }
    }
}
