//! The proof as the translator sees it: derived rules that take several
//! inferences count as one step, and theorems with the same statement are
//! one theorem.

use crate::lemma::dest_binary;
use crate::rules::ModusPonens;
use inspect::util::{Bits, FastMap, NONE};
use inspect::{Hyps, Proof, Rule, Term, Thm, Tm};

/// How a theorem is made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// by one inference
    Plain,
    /// PROVE_HYP a b
    Cut,
    /// MP
    Mp,
    Sym,
    /// BETA_CONV
    Beta,
    /// from a = b, a = r and r = s to b = s
    Conv,
    /// TRANS, made of other rules
    Trans,
}

pub struct Graph {
    pub step: Vec<Step>,
    /// the first theorem with the same statement
    pub first_same: Vec<Thm>,
    /// is it part of the proof when derived rules are single steps?
    pub needed: Bits,
    /// theorems that get a line of their own
    pub root: Bits,
    /// how often it is used, and its first user
    pub uses: Vec<u32>,
    pub user: Vec<Thm>,
    pub mp: Option<ModusPonens>,
}

/// The premises of a step, up to three.
#[derive(Clone, Copy, Default)]
pub struct Premises {
    all: [Thm; 3],
    len: usize,
}

impl std::ops::Deref for Premises {
    type Target = [Thm];
    fn deref(&self) -> &[Thm] {
        &self.all[..self.len]
    }
}

/// Do two theorems have the same statement, with the same bound names?
pub fn same_statement(p: &Proof, a: Thm, b: Thm) -> bool {
    a == b || p.concl(a) == p.concl(b) && p.hyps_id(a) == p.hyps_id(b)
}

/// Theorems that take one symbol wherever they are needed.
fn is_leaf(p: &Proof, i: Thm, step: Step) -> bool {
    step == Step::Beta || p.premises(i).is_empty() || p.rule(i).is_definition() || p.rule(i) == Rule::TypeDefRep
}

impl Graph {
    /// Cost: a few passes over the proof.
    pub fn new(p: &Proof, named: &[Thm]) -> Graph {
        let n = p.len() as usize;
        let mut g = Graph {
            step: vec![Step::Plain; n],
            first_same: (0..p.len()).collect(),
            needed: Bits::new(n),
            root: Bits::new(n),
            uses: vec![0; n],
            user: vec![NONE; n],
            mp: find_mp(p),
        };
        for i in 0..p.len() {
            g.step[i as usize] = g.recognise(p, i);
        }
        let mut seen: FastMap<(Tm, Hyps), Thm> = FastMap::default();
        for i in 0..p.len() {
            if !is_leaf(p, i, g.step[i as usize]) {
                g.first_same[i as usize] = *seen.entry((p.concl(i), p.hyps_id(i))).or_insert(i);
            }
        }
        drop(seen);

        if let Some(mp) = &mut g.mp {
            mp.thm = g.first_same[mp.thm as usize];
        }
        let types = (0..p.len()).filter(|&i| p.rule(i) == Rule::TypeDef).map(|i| p.premises(i)[0]);
        let lines = named.iter().copied().chain(types).map(|i| g.first_same[i as usize]).chain(g.mp.map(|mp| mp.thm));
        let mut roots: Vec<Thm> = lines.collect();
        roots.extend((0..p.len()).filter(|&i| p.rule(i).is_definition() || p.rule(i) == Rule::TypeDefRep));
        for i in roots {
            g.root.set(i);
        }
        for i in (0..p.len()).rev() {
            if g.root.get(i) {
                g.needed.set(i);
                g.uses[i as usize] += 1;
            }
            if g.needed.get(i) {
                for &j in g.premises(p, i).iter() {
                    g.needed.set(j);
                    g.uses[j as usize] += 1;
                    g.user[j as usize] = i;
                }
            }
        }
        g
    }

    /// The premises of theorem `i`, by the step that makes it:
    /// `Cut`: a, b. `Mp`: the implication, its antecedent. `Conv`: a = b,
    /// a = r, r = s. All others: in the order of the rule.
    pub fn premises(&self, p: &Proof, i: Thm) -> Premises {
        let a = p.premises(i);
        let of = |i: Thm, j: usize| p.premises(i)[j];
        let all: &[Thm] = match self.step[i as usize] {
            Step::Beta => &[],
            Step::Cut => &[a[1], of(a[0], 1)],
            Step::Mp => &[a[1], of(of(a[0], 0), 0)],
            Step::Sym => &[of(of(a[0], 0), 1)],
            Step::Conv => &[of(of(a[0], 0), 1), a[1], of(a[0], 1)],
            Step::Trans => &[a[1], of(a[0], 1)],
            Step::Plain => a,
        };
        let mut r = Premises { all: [NONE; 3], len: all.len() };
        for (x, &j) in r.all.iter_mut().zip(all) {
            *x = self.first_same[j as usize];
        }
        r
    }

    fn recognise(&self, p: &Proof, i: Thm) -> Step {
        let a = p.premises(i);
        if p.rule(i) == Rule::Inst && p.rule(a[0]) == Rule::Beta {
            // INST [t/v] (BETA ((\v. b) v))
            let redex = p.term_args(a[0])[0];
            let one = matches!((p.term(redex), p.term_args(i)), (Term::App { arg, .. }, &[v, _]) if v == arg);
            return if one { Step::Beta } else { Step::Plain };
        }
        if p.rule(i) != Rule::EqMp {
            return Step::Plain;
        }
        let (e, th) = (a[0], a[1]);
        if p.rule(e) == Rule::Deduct && same_statement(p, p.premises(e)[0], th) {
            return Step::Cut;
        }
        if self.step[e as usize] == Step::Cut {
            // EQ_MP (PROVE_HYP a (INST s ([p] |- (p ==> q) = q))) |- p ==> q
            let s = p.premises(p.premises(e)[0])[1];
            if let Some(mp) = self.mp.filter(|mp| p.rule(s) == Rule::Inst && p.premises(s)[0] == mp.thm) {
                // the derived rule takes both sides from the implication, but
                // here the names of bound variables could differ
                if dest_binary(p, Some(mp.implies), p.concl(th)).is_some_and(|(_, q)| q == p.concl(i)) {
                    return Step::Mp;
                }
            }
        }
        if p.rule(e) == Rule::Comb {
            return self.recognise_conv(p, e, th).unwrap_or(Step::Plain);
        }
        Step::Plain
    }

    /// EQ_MP of an equation between equations, `e`: (a = r) = (b = s), and
    /// `th`: a = r.
    fn recognise_conv(&self, p: &Proof, e: Thm, th: Thm) -> Option<Step> {
        let sides = |i: Thm| p.dest_eq(p.concl(i));
        let is_eq = |t: Tm| p.is_const(t, p.name_eq);
        let (f, d) = (p.premises(e)[0], p.premises(e)[1]);
        let (a, r) = sides(th)?;
        let fits = sides(d)?.0 == r;
        match p.rule(f) {
            // MK_COMB (MK_COMB (REFL (=)) c) d
            Rule::Comb => {
                let (eq, c) = (p.premises(f)[0], p.premises(f)[1]);
                if p.rule(eq) != Rule::Refl || !is_eq(p.term_args(eq)[0]) || sides(c)?.0 != a {
                    return None;
                }
                if p.rule(th) == Rule::Refl && same_statement(p, d, th) {
                    return Some(Step::Sym);
                }
                let step = if p.rule(c) == Rule::Refl { Step::Trans } else { Step::Conv };
                fits.then_some(step)
            }
            // MK_COMB (REFL ((=) a)) d
            Rule::Refl => match p.term(p.term_args(f)[0]) {
                Term::App { fun, arg } if is_eq(fun) && arg == a => fits.then_some(Step::Trans),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The theorem [p] |- (p OP q) = q that is used most in the way of MP:
/// EQ_MP (PROVE_HYP a (INST s theorem)) b.
fn find_mp(p: &Proof) -> Option<ModusPonens> {
    let mut count: FastMap<Thm, u32> = FastMap::default();
    let premise = |i: Thm, rule: Rule, j: usize| (p.rule(i) == rule).then(|| p.premises(i)[j]);
    for i in 0..p.len() {
        let theorem = premise(i, Rule::EqMp, 0)
            .and_then(|e| premise(e, Rule::EqMp, 0))
            .and_then(|z| premise(z, Rule::Deduct, 1))
            .and_then(|s| premise(s, Rule::Inst, 0));
        if let Some(t) = theorem {
            *count.entry(t).or_default() += 1;
        }
    }
    let mut v: Vec<(Thm, u32)> = count.into_iter().collect();
    v.sort_by_key(|&(t, n)| (std::cmp::Reverse(n), t));
    v.into_iter().find_map(|(t, _)| ModusPonens::new(p, t))
}
