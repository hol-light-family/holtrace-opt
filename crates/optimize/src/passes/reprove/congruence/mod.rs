//! Congruences between nested linear forms, with small numbers.
//!
//! A theorem `(l == r) (mod n)` with a literal n can have a left side like
//! `x + a * (y + b * (z - c * w))` and as the right side the flat sum
//! `x * k0 + y * k1 + ..` with reduced coefficients. Such theorems say what a
//! fast transform computes. HOL Light multiplies out both sides over the
//! real or rational numbers, where the coefficients grow with every level,
//! and compares each of them. This theory gives every nested part a sum with
//! coefficients below n (`forms`): the numbers stay small, each part costs
//! one step for the new coefficients only, and equal parts are proved once,
//! even if they are about different variables. Products of residues are
//! looked up in a table of powers if they lie in a small group (`facts`).
//!
//! If one side is no linear form but the proof has an equation `r = r'` with
//! a side that is one, that equation is used.

mod connect;
pub(super) mod facts;
pub(super) mod forms;
pub(super) mod language;
mod nodes;
pub(super) mod sides;
#[cfg(test)]
mod tests;

use super::laws::Laws;
use super::numerals::Numerals;
use super::steps::Steps;
use super::{AnyTheory, Theory};
use crate::pass::Counts;
use facts::{Facts, Names, Rules, Table};
use forms::Forms;
use inspect::util::FastMap;
use inspect::{Result, Rule, Thm, Tm, NO_HYPS};
use language::{Language, Linear, Reader, UNIT};

/// Equations for one term that are looked at.
const EQUATIONS: usize = 64;

/// Closed equations of the proof.
pub(super) struct Known {
    /// left side to right sides, oldest first
    equations: FastMap<Tm, Vec<(Tm, Thm)>>,
    /// closed terms that equal a literal
    pub(super) named: FastMap<Tm, (Tm, Thm)>,
}

impl Known {
    pub(super) fn new(p: &Steps, l: &Language) -> Known {
        let mut k = Known { equations: FastMap::default(), named: FastMap::default() };
        for i in 0..p.old {
            if p.hyps_id(i) != NO_HYPS || p.rule(i) == Rule::Refl {
                continue;
            }
            let Some((a, b)) = p.dest_eq(p.concl(i)).filter(|x| x.0 != x.1 && p.type_of(x.0) == l.int) else { continue };
            if !p.has_vars(a) && l.literal(p, b).is_some() && l.literal(p, a).is_none() {
                k.named.entry(a).or_insert((b, i));
            }
            k.equations.entry(a).or_default().push((b, i));
        }
        k
    }

    /// Right sides and theorems for a left side.
    pub(super) fn about(&self, t: Tm) -> impl Iterator<Item = &(Tm, Thm)> {
        self.equations.get(&t).into_iter().flatten().take(EQUATIONS)
    }
}

/// A congruence that the theory can prove.
struct Goal {
    modulus: Tm,
    left: Tm,
    right: Tm,
    /// the side that an equation changes (0 or 1), the new side, the equation
    via: Option<(usize, Tm, Thm)>,
    /// for atoms of one side the atom of the other one and the equation
    atoms: FastMap<Tm, (Tm, Thm)>,
}

struct Congruences {
    l: Language,
    known: Known,
    /// by the literal n in `(mod n)`
    moduli: FastMap<Tm, Modulus>,
    /// congruences that are not between linear forms
    others: u64,
}

/// What proofs of congruences with the same modulus have in common.
struct Modulus {
    reader: Reader,
    forms: Forms,
}

/// The rules and names that do not depend on the modulus.
#[derive(Clone)]
pub(super) struct Tools {
    rules: Rules,
    names: Names,
    numerals: Numerals,
    pub(super) l: Language,
}

impl Tools {
    pub(super) fn new(s: &mut Steps, laws: &Laws, numerals: Numerals, l: Language) -> Result<Tools> {
        let rules = Rules::new(laws, s)?;
        let names = Names::new(s, &l, numerals.ty);
        Ok(Tools { rules, names, numerals, l })
    }
}

impl Modulus {
    fn new(t: &Tools, s: &mut Steps, (reader, table): (Reader, Option<Table>)) -> Modulus {
        let facts = Facts::new(t.clone(), s, &reader, table);
        Modulus { reader, forms: Forms::new(facts) }
    }
}

/// A reader for one modulus. `factors` are typical coefficients; `base` is a
/// number whose powers occur.
fn reader(l: Language, s: &mut Steps, (n, term): (u64, Tm), factors: &[u64], base: Option<u64>) -> (Reader, Option<Table>) {
    let mut r = Reader::new(l, n, term);
    let table = Table::plan(&r, s, factors, base);
    r.base = base.filter(|_| table.is_some());
    (r, table)
}

/// Groups the congruences by their moduli, to see which factors they have.
/// Copies the laws only if there is a congruence that the theory can prove.
pub fn open(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>> {
    let sharing = s.set_sharing(true);
    let theory = Congruences::new(s, laws, candidates);
    s.set_sharing(sharing);
    Ok(theory.map(|t| Box::new(t) as Box<dyn AnyTheory>))
}

impl Congruences {
    fn new(s: &mut Steps, laws: &Laws, candidates: &[Thm]) -> Option<Congruences> {
        let numerals = Numerals::new(laws, s).ok()?;
        let l = Language::new(laws, s, numerals.digits).ok()?;
        let mut sides: FastMap<Tm, Vec<Tm>> = FastMap::default();
        let mut moduli = vec![];
        for &i in candidates {
            let Some((x, y, m)) = l.dest_congruence(s, s.concl(i)) else { continue };
            let Some(n) = l.literal(s, m).filter(|&n| n >= 2) else { continue };
            let sides = sides.entry(m).or_insert_with(|| {
                moduli.push((n, m));
                vec![]
            });
            sides.extend([x, y]);
        }
        if moduli.is_empty() {
            return None;
        }
        let known = Known::new(s, &l);
        let mut readers = FastMap::default();
        for (n, m) in moduli {
            let mut r = Reader::new(l, n, m);
            let (mut factors, mut bases) = (vec![], FastMap::default());
            for &t in &sides[&m] {
                r.factors(s, &known.named, t, &mut factors, &mut bases);
                for &(t, _) in known.about(t) {
                    r.factors(s, &known.named, t, &mut factors, &mut bases);
                }
            }
            let base = bases.into_iter().max_by_key(|&(b, n)| (n, b)).map(|x| x.0);
            readers.insert(m, reader(l, s, (n, m), &factors, base));
        }
        let mut is_goal = |i: Thm| {
            let (x, y, m) = l.dest_congruence(s, s.concl(i))?;
            read_goal(s, &mut readers.get_mut(&m)?.0, &known, i, (x, y))
        };
        candidates.iter().find_map(|&i| is_goal(i))?;
        let tools = Tools::new(s, laws, numerals, l).ok()?;
        let moduli = readers.into_iter().map(|(m, r)| (m, Modulus::new(&tools, s, r))).collect();
        Some(Congruences { l, known, moduli, others: 0 })
    }
}

impl Theory for Congruences {
    type Goal = Goal;
    const TRIED: &'static str = "congruences tried";
    const PROVED: &'static str = "congruences proved again";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Goal> {
        let (left, right, m) = self.l.dest_congruence(s, s.concl(i))?;
        let goal = read_goal(s, &mut self.moduli.get_mut(&m)?.reader, &self.known, i, (left, right));
        self.others += goal.is_none() as u64;
        goal
    }

    fn prove(&mut self, s: &mut Steps, goal: &Goal) -> Result<Thm> {
        let m = self.moduli.get_mut(&goal.modulus).ok_or("another modulus")?;
        prove(s, &mut m.reader, &self.known, &mut m.forms, goal)
    }

    fn report(&self, counts: &mut Counts) {
        counts.add_many("congruences of another kind", self.others);
        for m in self.moduli.values() {
            counts.add_many("products proved directly", m.forms.facts.direct as u64);
            counts.add_many("products proved by the table of powers", m.forms.facts.by_table as u64);
        }
    }
}

/// Looks for a way to read both sides as the same linear form.
fn read_goal(s: &Steps, r: &mut Reader, known: &Known, i: Thm, (left, right): (Tm, Tm)) -> Option<Goal> {
    if left == right {
        return None;
    }
    let (a, b) = (r.linear(s, &known.named, left), r.linear(s, &known.named, right));
    let modulus = r.modulus;
    let goal = |via, atoms| Some(Goal { modulus, left, right, via, atoms });
    if let Some(atoms) = same_form(known, i, &a, &b) {
        return goal(None, atoms);
    }
    // the side with fewer atoms is an abbreviation
    let sides = if b.len() <= a.len() { [1, 0] } else { [0, 1] };
    for side in sides {
        let (t, other) = if side == 0 { (left, &b) } else { (right, &a) };
        for &(new, eq) in known.about(t).filter(|x| x.1 < i) {
            let f = r.linear(s, &known.named, new);
            let atoms = same_form(known, i, other, &f);
            if let Some(atoms) = atoms {
                return goal(Some((side, new, eq)), atoms);
            }
        }
    }
    None
}

/// Are the forms equal if atoms of the second are replaced by equations?
fn same_form(known: &Known, i: Thm, a: &Linear, b: &Linear) -> Option<FastMap<Tm, (Tm, Thm)>> {
    if a.len() != b.len() || a.is_empty() {
        return None;
    }
    let place: FastMap<Tm, u64> = a.iter().copied().collect();
    let mut atoms = FastMap::default();
    for &(t, c) in b.iter() {
        if let Some(&d) = place.get(&t) {
            if c != d {
                return None;
            }
            continue;
        }
        if t == UNIT {
            return None;
        }
        let &(v, eq) = known.about(t).find(|x| x.1 < i && place.get(&x.0) == Some(&c))?;
        atoms.insert(t, (v, eq));
    }
    Some(atoms)
}

fn prove(s: &mut Steps, r: &mut Reader, known: &Known, forms: &mut Forms, g: &Goal) -> Result<Thm> {
    let (mut x, mut y) = (g.left, g.right);
    match g.via {
        Some((0, t, _)) => x = t,
        Some((_, t, _)) => y = t,
        None => {}
    }
    // the atoms with equations are on side 0 if that is the one that changes
    let swap = matches!(g.via, Some((0, ..)));
    let (e, f) = if swap { (y, x) } else { (x, y) };
    let (a, b) = (forms.read(s, r, &known.named, e)?, forms.read(s, r, &known.named, f)?);
    let mut th = forms.connect(s, (r, &known.named), (e, &a), (f, &b), &g.atoms)?;
    let law = |s: &mut Steps, name: &str, pairs: &[(&str, Tm)], th: &[Thm]| forms.facts.law(s, name, pairs, th);
    if let Some((side, t, eq)) = g.via {
        // e == t and side = t
        let from = if side == 0 { g.left } else { g.right };
        let h = law(s, "C_EQ", &[("x", from), ("y", t)], &[eq])?;
        if side == 0 {
            let back = law(s, "C_SYM", &[("x", e), ("y", t)], &[th])?;
            th = law(s, "C_TRANS", &[("x", from), ("y", t), ("z", e)], &[h, back])?;
        } else {
            let back = law(s, "C_SYM", &[("x", from), ("y", t)], &[h])?;
            th = law(s, "C_TRANS", &[("x", e), ("y", t), ("z", from)], &[th, back])?;
        }
    }
    Ok(th)
}
