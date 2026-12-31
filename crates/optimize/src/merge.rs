//! Several traces in one proof, each fact proved once.
//!
//! All proofs are copied into one kernel. A definition that is there
//! already is used again, and so is a theorem with the same statement.
//!
//! What an input says must not change: its theorems, its axioms, and the
//! definitions that they mention, in their order (see
//! [`meaning`](crate::theory::meaning)). Other definitions only help in
//! proofs. So a proof may serve another input even if it uses a helper that
//! this input does not have.
//!
//! If inputs define a name in different ways, each of the constants or types
//! gets a name of its own in the merged proof. When it is written, what the
//! statements mention has its old name again ([`Merged::names_for`]). Only
//! inputs that mention different things of the same name cannot go into one
//! file.

use crate::outline::{compact_renamed, definitions, Copier, Outline, Renamed, Selection};
use crate::theory::mentioned;
use crate::trace::claims::Claims;
use crate::trace::layout::Part;
use crate::trace::write::Size;
use inspect::util::{Bits, FastMap};
use inspect::{Hyps, Proof, Result, Rule, Term, Thm, Tm, Type};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::ops::Range;

/// The proofs of all inputs.
pub struct Merged {
    pub proof: Proof,
    /// the theorems of all inputs; the names are unique, but not the old ones
    pub outline: Outline,
    pub inputs: Vec<Input>,
    /// for a file that states its theorems; see [`Merged::add_claims`]
    pub claims: Option<Claims>,
    aliases: Vec<Alias>,
}

pub struct Input {
    /// where its theorems are in `outline.named`
    pub theorems: Range<usize>,
    /// their names in the input
    pub names: Vec<String>,
    /// the axioms and definitions that it says, in its order: positions
    /// among all of the merged proof, which do not change with a new proof
    says: Vec<usize>,
}

/// A constant or type whose name in the merged proof is not the old one.
struct Alias {
    constant: bool,
    name: String,
    old: String,
}

#[derive(Default)]
pub struct Merger {
    proof: Proof,
    /// theorem for each sequent
    known: FastMap<(Hyps, Tm), Thm>,
    axioms: Vec<Thm>,
    /// for each name of a constant (true) or type (false) in the inputs what
    /// it stands for: the definition, and the name in `proof`
    versions: BTreeMap<(bool, String), Vec<(Thm, String)>>,
    /// the names that the inputs give to type definitions
    typedefs: FastMap<Thm, String>,
    named: Vec<(Thm, String)>,
    inputs: Vec<(Range<usize>, Vec<String>, Vec<Thm>)>,
    rests: Rests,
}

impl Merger {
    /// Starts with a proof whose lines and names stay.
    pub fn over(proof: Proof) -> Merger {
        let mut m = Merger { proof, ..Default::default() };
        m.rests.extend(&m.proof);
        for i in 0..m.proof.len() {
            for key in defined(&m.proof, i) {
                m.versions.insert(key.clone(), vec![(i, key.1)]);
            }
            match m.proof.rule(i) {
                Rule::Axiom => m.axioms.push(i),
                Rule::TypeDef => {
                    m.typedefs.insert(i, m.proof.typedef_names(i).into());
                }
                _ => {}
            }
            let sequent = m.proof.sequent(i);
            m.known.entry(sequent).or_insert(i);
        }
        m
    }

    /// Adds a compact proof in which no hypothesis has bound variables. After
    /// an error the merger is of no more use.
    pub fn add(&mut self, p: &Proof, o: &Outline) -> Result<()> {
        let mut names = BTreeSet::new();
        if let Some(x) = o.named.iter().find(|x| !names.insert(&x.1)) {
            return Err(format!("there are two theorems {}", x.1).into());
        }
        let mut c = Copier::into(p, std::mem::take(&mut self.proof));
        let r = self.copy(&mut c, p, o);
        self.proof = c.to;
        r
    }

    fn copy(&mut self, c: &mut Copier, p: &Proof, o: &Outline) -> Result<()> {
        // a proof from further axioms does not serve this input
        let mut allowed = 0;
        for i in 0..p.len() {
            if p.rule(i).is_definition() {
                self.definition(c, p, o, i)?;
                self.rests.extend(&c.to);
                if p.rule(i) == Rule::Axiom {
                    allowed |= self.rests.theorems[c.thms[i as usize] as usize] & !MANY;
                }
                continue;
            }
            let next = c.to.len();
            let (known, rests) = (&mut self.known, &self.rests);
            c.thm_unless(i, o, |_, s| {
                let old = known.get(&s).copied().filter(|&j| rests.theorems[j as usize] & !allowed == 0);
                if old.is_none() {
                    known.insert(s, next);
                }
                old
            })?;
            self.rests.extend(&c.to);
        }
        let from = self.named.len();
        for (i, name) in &o.named {
            // an equal sequent may have other bound names
            let j = c.exact(*i)?;
            self.named.push((j, format!("{}/{name}", self.inputs.len())));
        }
        self.rests.extend(&c.to);
        let names = o.named.iter().map(|x| x.1.clone()).collect();
        let axioms = (0..p.len()).filter(|&i| p.rule(i) == Rule::Axiom).collect();
        let says = mentioned(p, &o.named, axioms).into_iter().map(|i| c.thms[i as usize]).collect();
        self.inputs.push((from..self.named.len(), names, says));
        Ok(())
    }

    /// Finds the definition or axiom `i` of `p`, or adds it.
    fn definition(&mut self, c: &mut Copier, p: &Proof, o: &Outline, i: Thm) -> Result<()> {
        let names = defined(p, i);
        // all inputs that define the first name, define the others with it
        let versions = names.first().and_then(|n| self.versions.get(n)).map_or(&[][..], |v| v);
        let mut versions = versions.iter().map(|v| v.0);
        let old = match p.rule(i) {
            Rule::Axiom => {
                let t = c.term(p.concl(i))?;
                self.axioms.iter().copied().find(|&j| c.to.concl(j) == t)
            }
            Rule::Define => {
                let t = c.term(right_side(p, i))?;
                versions.find(|&j| c.to.rule(j) == Rule::Define && right_side(&c.to, j) == t)
            }
            _ => {
                let t = c.term(p.arg(i, 1))?;
                versions.find(|&j| c.to.arg(j, 1) == t && self.typedefs[&j] == p.typedef_names(i))
            }
        };
        if let Some(j) = old {
            for (key, now) in names.iter().zip(defined(&c.to, j)) {
                rename(&mut c.renamed, key, now.1);
            }
            c.thms[i as usize] = j;
            return Ok(());
        }
        for key in names.iter().filter(|key| definition_of(&c.to, key).is_some()) {
            rename(&mut c.renamed, key, unused(&c.to, &key.1, &BTreeSet::new()));
        }
        let j = c.thm(i, o)?;
        match p.rule(i) {
            Rule::Axiom => self.axioms.push(j),
            Rule::TypeDef => {
                self.typedefs.insert(j, p.typedef_names(i).into());
            }
            _ => {}
        }
        for (key, now) in names.into_iter().zip(defined(&c.to, j)) {
            self.versions.entry(key).or_default().push((j, now.1));
        }
        Ok(())
    }

    /// For a merger that began [`over`](Self::over) another proof and got one
    /// more: the proof, whose first lines are the old ones, the new theorems,
    /// and the axioms and definitions that they mention, in their order.
    pub fn finish_over(mut self) -> Result<(Proof, Outline, Vec<Thm>)> {
        let Some((_, names, says)) = self.inputs.pop().filter(|_| self.inputs.is_empty()) else { return Err("not one proof".into()) };
        for ((_, old), all) in &self.versions {
            if all.iter().any(|(i, now)| now != old && says.contains(i)) {
                return Err(format!("the theorems mention {old}, which the base defines in another way").into());
            }
        }
        let named = self.named.into_iter().map(|x| x.0).zip(names).collect();
        Ok((self.proof, Outline { named, ..Default::default() }, says))
    }

    pub fn finish(self) -> Result<Merged> {
        let mut renamed = Renamed::default();
        let mut aliases = vec![];
        let mut used = BTreeSet::new();
        for ((constant, old), all) in self.versions.iter().filter(|v| v.1.len() > 1) {
            for (_, now) in all {
                let name = unused(&self.proof, old, &used);
                used.insert(name.clone());
                rename(&mut renamed, &(*constant, now.clone()), name.clone());
                aliases.push(Alias { constant: *constant, name, old: old.clone() });
            }
        }
        let place: FastMap<Thm, usize> = definitions(&self.proof).into_iter().enumerate().map(|(k, i)| (i, k)).collect();
        let input = |(theorems, names, says): (_, _, Vec<Thm>)| Input { theorems, names, says: says.iter().map(|i| place[i]).collect() };
        let inputs = self.inputs.into_iter().map(input).collect();
        let outline = Outline { named: self.named, ..Default::default() };
        let (proof, outline) = compact_renamed(&self.proof, &outline, renamed)?;
        Ok(Merged { proof, outline, inputs, claims: None, aliases })
    }
}

impl Merged {
    /// The files that are written now have claims. Nobody may change the proof
    /// after this.
    pub fn add_claims(&mut self) {
        self.claims = Some(Claims::new(&mut self.proof));
    }

    /// For each input the axioms and definitions that it says, in its order.
    pub fn says(&self) -> Vec<Vec<Thm>> {
        let all = definitions(&self.proof);
        self.inputs.iter().map(|x| x.says.iter().map(|&k| all[k]).collect()).collect()
    }

    /// The names of constants and types in a file for these inputs: the old
    /// ones for all that they mention. If they mention different things of
    /// the same name, there is none for these. The second result has their
    /// definitions, with the old name.
    pub fn names_for(&self, inputs: &[usize]) -> (Renamed, Vec<(Thm, &str)>) {
        let all = definitions(&self.proof);
        let says: BTreeSet<Thm> = inputs.iter().flat_map(|&k| &self.inputs[k].says).map(|&k| all[k]).collect();
        let mentioned: BTreeMap<_, _> =
            says.into_iter().flat_map(|i| defined(&self.proof, i).into_iter().map(move |key| (key, i))).collect();
        let mut things: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for a in &self.aliases {
            if let Some((key, i)) = mentioned.get_key_value(&(a.constant, a.name.clone())) {
                things.entry((a.constant, a.old.as_str())).or_default().push((key, *i));
            }
        }
        let (mut names, mut several) = (Renamed::default(), vec![]);
        for ((_, old), all) in things {
            match all[..] {
                [(key, _)] => rename(&mut names, key, old.into()),
                _ => several.extend(all.into_iter().map(|x| (x.1, old))),
            }
        }
        (names, several)
    }

    /// Does the definition `i` have another name than in the inputs?
    pub fn is_renamed(&self, i: Thm) -> bool {
        defined(&self.proof, i).iter().any(|(constant, name)| self.aliases.iter().any(|a| a.constant == *constant && a.name == *name))
    }

    /// The theorems of these inputs with their old names, each name once.
    pub fn theorems_of(&self, inputs: &[usize]) -> Result<Outline> {
        let p = &self.proof;
        let mut found = BTreeMap::new();
        let mut named = vec![];
        for x in inputs.iter().map(|&k| &self.inputs[k]) {
            for (&(i, _), name) in self.outline.named[x.theorems.clone()].iter().zip(&x.names) {
                match found.insert(name, i) {
                    None => named.push((i, name.clone())),
                    Some(j) if (p.concl(i), p.hyps_id(i)) == (p.concl(j), p.hyps_id(j)) => {}
                    Some(_) => return Err(format!("there are two different theorems {name}").into()),
                }
            }
        }
        Ok(Outline { named, typedef_premises: self.outline.typedef_premises.clone(), order: None, loose: false })
    }

    /// Writes everything as one trace, in which all theorems have their old
    /// names. Fails if two inputs mention different things of one name, or
    /// the same definitions in different orders.
    pub fn write(&self, out: &mut dyn Write) -> Result<Size> {
        let p = &self.proof;
        let all: Vec<usize> = (0..self.inputs.len()).collect();
        let (o, (renamed, several)) = (self.theorems_of(&all)?, self.names_for(&all));
        if let Some((_, old)) = several.first() {
            return Err(format!("the theorems mention {old}, which is defined in different ways").into());
        }
        let mut lines = Bits::new(p.len() as usize);
        (0..p.len()).for_each(|i| lines.set(i));
        let definitions = order(p, &o, &lines, &self.says()).map_err(|_| "they have the same definitions in different orders")?;
        let part = Part {
            p,
            o: &o,
            lines: &lines,
            definitions,
            terms: vec![],
            before: None,
            renamed: Some(&renamed),
            claims: self.claims.as_ref(),
            later: vec![],
            threads: 1,
        };
        part.write(None, out).map(|x| x.0)
    }
}

/// These axioms and definitions in an order that agrees with each chain, and
/// in which everything comes after what it needs. Where that leaves a
/// choice, they keep the order of the proof. If there is no such order, the
/// error has those that wait for each other and those that wait for them.
pub fn order(p: &Proof, o: &Outline, wanted: &Bits, chains: &[Vec<Thm>]) -> std::result::Result<Vec<Thm>, Vec<Thm>> {
    let wanted: BTreeSet<Thm> = wanted.iter().filter(|&i| p.rule(i).is_definition()).collect();
    let chains: Vec<Vec<Thm>> = chains.iter().map(|c| c.iter().copied().filter(|i| wanted.contains(i)).collect()).collect();
    if chains.iter().all(|c| c.is_sorted()) {
        return Ok(wanted.into_iter().collect());
    }
    // how many must still come before a definition, and what it comes before
    let mut open: BTreeMap<Thm, (usize, Vec<Thm>)> = wanted.iter().map(|&i| (i, (0, vec![]))).collect();
    let mut first = |a: Thm, b: Thm| {
        open.get_mut(&a).expect("a wanted definition").1.push(b);
        open.get_mut(&b).expect("a wanted definition").0 += 1;
    };
    for &i in &wanted {
        Selection::definitions_behind(p, o, i).into_iter().filter(|j| wanted.contains(j)).for_each(|j| first(j, i));
    }
    chains.iter().flat_map(|c| c.windows(2)).for_each(|w| first(w[0], w[1]));
    let mut ready: BTreeSet<Thm> = open.iter().filter(|x| x.1 .0 == 0).map(|x| *x.0).collect();
    let mut order = Vec::with_capacity(wanted.len());
    while let Some(i) = ready.pop_first() {
        order.push(i);
        for next in std::mem::take(&mut open.get_mut(&i).expect("a wanted definition").1) {
            let before = &mut open.get_mut(&next).expect("a wanted definition").0;
            *before -= 1;
            if *before == 0 {
                ready.insert(next);
            }
        }
    }
    if order.len() < wanted.len() {
        return Err(open.into_iter().filter(|x| x.1 .0 > 0).map(|x| x.0).collect());
    }
    Ok(order)
}

/// Axioms behind theorems, terms and types: a bit for each of the first
/// seven, and one bit for all others. Definitions count with what they need.
#[derive(Default)]
struct Rests {
    axioms: u32,
    theorems: Vec<u8>,
    terms: Vec<u8>,
    types: Vec<u8>,
}

const MANY: u8 = 1 << 7;

impl Rests {
    /// For what is new in the proof.
    fn extend(&mut self, p: &Proof) {
        let of = |v: &[u8], i: Option<Thm>| i.map_or(0, |i| v.get(i as usize).copied().unwrap_or(0));
        for y in self.types.len() as u32..p.type_count() as u32 {
            let bits = match p.ty(y) {
                Type::Var(_) => 0,
                Type::App(n, args) => args.iter().fold(of(&self.theorems, p.type_definition_of(n)), |b, &a| b | self.types[a as usize]),
            };
            self.types.push(bits);
        }
        for t in self.terms.len() as u32..p.term_count() as u32 {
            let bits = match p.term(t) {
                Term::Const { name, .. } => of(&self.theorems, p.definition_of(name)),
                Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => self.terms[a as usize] | self.terms[b as usize],
                Term::Lam { body, .. } => self.terms[body as usize],
                Term::Var { .. } | Term::Bound { .. } => 0,
            };
            self.terms.push(bits | self.types[p.type_of(t) as usize]);
        }
        for i in self.theorems.len() as u32..p.len() {
            let mut bits = 0;
            if p.rule(i) == Rule::Axiom {
                bits = MANY.min(1 << self.axioms.min(7));
                self.axioms += 1;
            }
            bits |= p.premises(i).iter().fold(0, |b, &j| b | self.theorems[j as usize]);
            bits |= p.term_args(i).iter().fold(0, |b, &t| b | self.terms[t as usize]);
            bits |= p.type_args(i).iter().fold(0, |b, &y| b | self.types[y as usize]);
            self.theorems.push(bits);
        }
    }
}

/// The constants (true) and types (false) that a definition introduces.
fn defined(p: &Proof, i: Thm) -> Vec<(bool, String)> {
    match p.rule(i) {
        Rule::Define => vec![(true, p.name_str(p.arg(i, 1)).into())],
        Rule::TypeDef => p.typedef_names(i).split(']').skip(1).take(3).enumerate().map(|(k, s)| (k > 0, s.into())).collect(),
        _ => vec![],
    }
}

/// The definition of this constant (true) or type (false).
fn definition_of(p: &Proof, (constant, name): &(bool, String)) -> Option<Thm> {
    let n = p.find_name(name)?;
    match constant {
        true => p.definition_of(n),
        false => p.type_definition_of(n),
    }
}

fn right_side(p: &Proof, i: Thm) -> Tm {
    p.dest_eq(p.concl(i)).expect("a definition is an equation").1
}

fn rename(names: &mut Renamed, (constant, old): &(bool, String), new: String) {
    if *old != new {
        if *constant { &mut names.constants } else { &mut names.types }.insert(old.clone(), new);
    }
}

/// A name like `name` that neither the proof nor `used` has.
fn unused(p: &Proof, name: &str, used: &BTreeSet<String>) -> String {
    (1u64..).map(|k| format!("{name}'{k}")).find(|s| p.find_name(s).is_none() && !used.contains(s)).expect("there is always a free name")
}

/// The definition or axiom `i` of `p`, if the target of `c` has the same.
pub fn same_definition(c: &mut Copier, p: &Proof, i: Thm) -> Result<Option<Thm>> {
    let old = defined(p, i).first().and_then(|key| definition_of(&c.to, key));
    Ok(match p.rule(i) {
        Rule::Axiom => {
            let t = c.term(p.concl(i))?;
            (0..c.to.len()).find(|&j| c.to.rule(j) == Rule::Axiom && c.to.concl(j) == t)
        }
        rule => {
            let Some(j) = old.filter(|&j| c.to.rule(j) == rule) else { return Ok(None) };
            let same = match rule {
                Rule::Define => c.term(right_side(p, i))? == right_side(&c.to, j),
                _ => c.to.typedef_names(j) == p.typedef_names(i) && c.term(p.concl(p.premises(i)[0]))? == c.to.concl(c.to.premises(j)[0]),
            };
            same.then_some(j)
        }
    })
}
