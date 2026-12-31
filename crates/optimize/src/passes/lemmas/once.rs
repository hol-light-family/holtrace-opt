//! General statements for derivations that occur only once.
//!
//! A derivation that does not repeat has a concrete class, so two different
//! proofs of the same schema, each used once, stay two proofs. To find such
//! pairs, a first analysis gives *every* derivation a most general theorem
//! and looks for covers. The pairs found are kept as [`Link`]s, and the
//! second, normal analysis makes only the derivations general that a link
//! needs. That makes all later steps much cheaper than going on with the
//! first analysis.
//!
//! Example: the bits of a result are proved equal to a formula by one
//! decision diagram each, with different variable orders. The derivations
//! differ, but there are only a few different statements up to renaming.
//!
//! Cost: about that of a second analysis.

use super::classes::*;
use super::cover::*;
use super::rules::Rules;
use inspect::util::Bits;
use inspect::{Proof, Rule, Thm, Tm};

/// The class of `by` covers the theorem `thm`, with these values for the
/// metavariables of its general theorem.
pub struct Link {
    thm: Thm,
    by: Thm,
    values: Vec<Tm>,
}

pub struct Links {
    links: Vec<Link>,
    /// theorems that need a general theorem although they do not repeat
    pub general: Bits,
}

/// A lemma that saves more lines than this needs to save only a tenth of
/// `worth` times its own. Small lemmas often save less than estimated and
/// pay for their new terms with difficulty. With a large one, later
/// derivations become equal as well, so it saves more than estimated: in
/// one large proof, a dozen lemmas that save 1,000 to 5,000 lines each by
/// this count removed two thirds of all lines.
const MANY_LINES: f64 = 1000.0;

/// Finds links for theorems that at least `min_lines` lines serve alone.
/// A derivation that occurs once becomes general only if that saves `worth`
/// times its own lines: in general form it consists of new terms, which the
/// rest of the proof does not share. The lines are an estimate, because some
/// of them may be lemmas already.
pub fn find_links(p: &mut Proof, r: &mut Rules, uses: &[u32], min_lines: u32, worth: f64, limits: &Limits, o: &CoverOptions) -> Links {
    let mut classes = Classes::build(p, r, uses, Select::All, limits.clone());
    let covers = Covers::find(p, r, &mut classes, o);
    let mut members = vec![0u32; classes.count() as usize];
    for i in (0..p.len()).filter(|&i| p.rule(i) != Rule::Inst) {
        members[classes.of(i) as usize] += 1;
    }
    let lines = lines_for(p, uses);
    let once = |c: ClassId| members[c as usize] == 1;
    let lines_of = |c: ClassId| lines[classes.class(c).example as usize];
    // what each class would save as a lemma, in lines
    let mut saved = vec![0f64; classes.count() as usize];
    for c in 1..classes.count() {
        if let Some(k) = covers.get(c) {
            saved[k.by as usize] += lines_of(c) as f64;
        }
    }
    let mut found = Links { links: vec![], general: Bits::new(p.len() as usize) };
    for c in 1..classes.count() {
        let Some(k) = covers.get(c) else { continue };
        let (thm, by) = (classes.class(c).example, classes.class(k.by).example);
        let (once, by_once) = (once(c), once(k.by));
        if !once && !by_once || once && lines_of(c) < min_lines || !classes.is_schematic(k.by) {
            continue;
        }
        let saves = saved[k.by as usize];
        let times = if saves > MANY_LINES { worth / 10.0 } else { worth };
        if by_once && saves < times * lines_of(k.by) as f64 {
            continue;
        }
        if once {
            let mut values = covers.values(k).to_vec();
            if classes.is_schematic(c) {
                r.subst.start_with(p, classes.vars(c), classes.values(thm));
                values.iter_mut().for_each(|x| *x = r.subst.apply(p, *x));
            }
            found.links.push(Link { thm, by, values });
        }
        if by_once {
            found.need_general(p, &classes, by);
        }
    }
    found
}

impl Links {
    /// Marks `i` and all lines above it that have no concrete class.
    fn need_general(&mut self, p: &Proof, classes: &Classes, i: Thm) {
        let mut todo = vec![i];
        while let Some(i) = todo.pop() {
            let concrete = p.rule(i) != Rule::Inst && !classes.is_schematic(classes.of(i));
            if !concrete && self.general.add(i) {
                todo.extend(p.premises(i));
            }
        }
    }

    /// Adds the links to the covers of the second analysis, as far as they
    /// still hold there. Returns how many do.
    pub fn add_to(&self, p: &mut Proof, r: &mut Rules, classes: &Classes, covers: &mut Covers) -> usize {
        let mut added = 0;
        for l in &self.links {
            let (c, by) = (classes.of(l.thm), classes.of(l.by));
            if by >= c || covers.get(c).is_some() || classes.is_schematic(c) || !classes.is_schematic(by) {
                continue;
            }
            let hyps = p.hyps(p.hyps_id(l.thm)).to_vec();
            if gives(p, r, classes, by, &l.values, classes.concl(l.thm), &hyps) {
                covers.set(c, by, &l.values, false);
                added += 1;
            }
        }
        added
    }
}

/// For each theorem the number of lines that serve only it, with itself.
pub fn lines_for(p: &Proof, uses: &[u32]) -> Vec<u32> {
    let mut lines = vec![1u32; p.len() as usize];
    for i in 0..p.len() {
        for &j in p.premises(i) {
            if uses[j as usize] == 1 {
                lines[i as usize] = lines[i as usize].saturating_add(lines[j as usize]);
            }
        }
    }
    lines
}
