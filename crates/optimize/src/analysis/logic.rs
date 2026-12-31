//! The logic that HOL Light defines on top of equality: its connectives, and
//! the lemmas from which its derived rules are made.
//!
//! Nothing is found by its name in the trace. A connective is a constant
//! with the definition that HOL Light gives it, and a lemma is a theorem
//! with the right statement.

use super::index::Matcher;
use inspect::util::NONE;
use inspect::{Name, Proof, Rule, Term, Thm, Tm, Ty, NO_HYPS};

/// The names of the connectives; NONE for one that is not defined, which no
/// constant has.
#[derive(Clone, Copy, Debug)]
pub struct Logic {
    pub truth: Name,
    pub and: Name,
    pub implies: Name,
    pub forall: Name,
    pub exists: Name,
    pub falsity: Name,
    pub not: Name,
}

/// The lemmas of the derived rules, with their variables: propositions p and
/// q, or a predicate P and an element x. In the order of `SHAPES`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Shape {
    /// `|- T`
    Truth,
    /// `|- p = (p = T)`
    EqtIntro,
    /// `[p] |- (p ==> q) = q`
    Mp,
    /// `[p] |- q = (p /\ q)`
    Conj,
    /// `[p /\ q] |- p`
    Conjunct1,
    /// `[p /\ q] |- q`
    Conjunct2,
    /// `|- ((p /\ q) = p) = (p ==> q)`
    Disch,
    /// `|- ((p ==> q) /\ (q ==> p)) = (p = q)`
    ImpAntisym,
    /// `|- ~p = (p ==> F)`
    NotElim,
    /// `|- (p ==> F) = ~p`
    NotIntro,
    /// `|- (!) P ==> P x`
    Spec,
    /// `[(!) P] |- P x`
    SpecHyp,
    /// `|- (P = (\x. T)) = (!) P`
    Gen,
    /// `[P x] |- (?) P`
    Exists,
    /// `|- (!x. P x ==> q) ==> (?) P ==> q`
    Choose,
    /// `|- !P x. P x ==> P ((@) P)`, the axiom of choice
    Select,
}

const SHAPES: [Shape; 16] = {
    use Shape::*;
    [Truth, EqtIntro, Mp, Conj, Conjunct1, Conjunct2, Disch, ImpAntisym, NotElim, NotIntro, Spec, SpecHyp, Gen, Exists, Choose, Select]
};

impl Logic {
    /// Compares every definition with those of HOL Light.
    pub fn new(p: &mut Proof) -> Logic {
        let mut l = Logic { truth: NONE, and: NONE, implies: NONE, forall: NONE, exists: NONE, falsity: NONE, not: NONE };
        let mut wanted = l.definitions(p);
        for i in 0..p.len() {
            if p.rule(i) != Rule::Define {
                continue;
            }
            let concl = p.sequent(i).1;
            let Some((c, rhs)) = p.dest_eq(concl) else { continue };
            let Term::Const { name, .. } = p.term(c) else { continue };
            let Some(at) = wanted.iter().position(|&t| t == Some(rhs)) else { continue };
            let slots = l.slots();
            if *slots[at] == NONE {
                *slots[at] = name;
                wanted = l.definitions(p);
            }
        }
        l
    }

    fn slots(&mut self) -> [&mut Name; 7] {
        [&mut self.truth, &mut self.and, &mut self.implies, &mut self.forall, &mut self.exists, &mut self.falsity, &mut self.not]
    }

    /// The right sides, nameless, in the order of `slots`; None if a constant
    /// in it is not known yet.
    fn definitions(&self, p: &mut Proof) -> [Option<Tm>; 7] {
        let b = p.bool_ty;
        let bb = p.fun_ty(b, b);
        let op = p.fun_ty(b, bb);
        let a = p.name("A");
        let a = p.type_var(a);
        let pred = p.fun_ty(a, b);
        // variables by their distance to the binder
        let v = |p: &mut Proof, i| p.bound(i, b);

        // T      = (\p. p) = (\p. p)
        let x = v(p, 0);
        let id = p.lam(b, x);
        let truth = Some(p.eq(id, id));
        // /\     = \p q. (\f. f p q) = (\f. f T T)
        let and = self.constant(p, self.truth).map(|t| {
            let f = p.bound(0, op);
            let (x, y) = (v(p, 2), v(p, 1));
            let sides = [(x, y), (t, t)].map(|(x, y)| {
                let g = p.app(f, x);
                let g = p.app(g, y);
                p.lam(op, g)
            });
            let e = p.eq(sides[0], sides[1]);
            let e = p.lam(b, e);
            p.lam(b, e)
        });
        // ==>    = \p q. (p /\ q) = p
        let (x, y) = (v(p, 1), v(p, 0));
        let implies = self.and(p, x, y).map(|t| {
            let e = p.eq(t, x);
            let e = p.lam(b, e);
            p.lam(b, e)
        });
        // !      = \P. P = (\x. T)
        let forall = self.constant(p, self.truth).map(|t| {
            let (f, always) = (p.bound(0, pred), p.lam(a, t));
            let e = p.eq(f, always);
            p.lam(pred, e)
        });
        // ?      = \P. !q. (!x. P x ==> q) ==> q
        let (f, x, q, q1) = (p.bound(2, pred), p.bound(0, a), v(p, 0), v(p, 1));
        let fx = p.app(f, x);
        let exists = self.implies(p, fx, q1).and_then(|t| {
            let all = self.quantified(p, self.forall, a, t)?;
            let t = self.implies(p, all, q)?;
            let t = self.quantified(p, self.forall, b, t)?;
            Some(p.lam(pred, t))
        });
        // F      = !p. p
        let falsity = self.quantified(p, self.forall, b, q);
        // ~      = \p. p ==> F
        let not = self.constant(p, self.falsity).and_then(|f| {
            let t = self.implies(p, q, f)?;
            Some(p.lam(b, t))
        });
        [truth, and, implies, forall, exists, falsity, not]
    }

    // ---- making terms; None if the constant is missing ----

    fn constant(&self, p: &mut Proof, name: Name) -> Option<Tm> {
        p.constant(name, p.bool_ty).ok()
    }
    pub fn truth(&self, p: &mut Proof) -> Option<Tm> {
        self.constant(p, self.truth)
    }
    fn binary(&self, p: &mut Proof, op: Name, x: Tm, y: Tm) -> Option<Tm> {
        let b = p.bool_ty;
        let ty = p.fun_ty(b, b);
        let ty = p.fun_ty(b, ty);
        let c = p.constant(op, ty).ok()?;
        let f = p.app(c, x);
        Some(p.app(f, y))
    }
    pub fn and(&self, p: &mut Proof, x: Tm, y: Tm) -> Option<Tm> {
        self.binary(p, self.and, x, y)
    }
    pub fn implies(&self, p: &mut Proof, x: Tm, y: Tm) -> Option<Tm> {
        self.binary(p, self.implies, x, y)
    }
    /// `x ==> F`
    pub fn refutes(&self, p: &mut Proof, x: Tm) -> Option<Tm> {
        let f = self.constant(p, self.falsity)?;
        self.implies(p, x, f)
    }
    pub fn not(&self, p: &mut Proof, x: Tm) -> Option<Tm> {
        let b = p.bool_ty;
        let ty = p.fun_ty(b, b);
        let c = p.constant(self.not, ty).ok()?;
        Some(p.app(c, x))
    }
    /// `!` or `?` applied to a predicate.
    pub fn quantifier(&self, p: &mut Proof, q: Name, pred: Tm) -> Option<Tm> {
        let ty = p.fun_ty(p.type_of(pred), p.bool_ty);
        let c = p.constant(q, ty).ok()?;
        Some(p.app(c, pred))
    }
    /// The same applied to `\x. body` for a nameless body.
    fn quantified(&self, p: &mut Proof, q: Name, ty: Ty, body: Tm) -> Option<Tm> {
        let f = p.lam(ty, body);
        self.quantifier(p, q, f)
    }
}

/// A lemma and its variables: p and q, or P, x and q, as far as it has them.
#[derive(Clone, Debug)]
pub struct Lemma {
    pub thm: Thm,
    pub vars: Vec<Tm>,
}

/// Which theorems are lemmas of the derived rules.
pub struct Lemmas {
    /// the first theorem of each shape
    first: [Option<Lemma>; SHAPES.len()],
    /// the shape of each theorem or of the theorem of which it is an instance
    shapes: Vec<Option<Shape>>,
}

impl Lemmas {
    pub fn get(&self, s: Shape) -> Option<&Lemma> {
        self.first[s as usize].as_ref()
    }
    /// Is theorem `i` such a lemma or an instance of one?
    pub fn is(&self, i: Thm, s: Shape) -> bool {
        self.shapes[i as usize] == Some(s)
    }

    /// Compares every theorem with the statements above. A quick look at the
    /// size excludes nearly all.
    pub fn new(p: &mut Proof, l: &Logic) -> Lemmas {
        let patterns: Vec<_> = statements(p, l).into_iter().flatten().collect();
        let mut found = Lemmas { first: Default::default(), shapes: vec![None; p.len() as usize] };
        let mut matcher = Matcher::default();
        for i in 0..p.len() {
            let mut shape = None;
            let (hyps, concl) = p.sequent(i);
            if let Some(t) = as_term(p, hyps, concl) {
                let (size, closed) = (p.tree_size(t), hyps == NO_HYPS);
                matcher.learn(p);
                for pattern in patterns.iter().filter(|x| x.size == size && x.closed == closed) {
                    if let Some(vars) = pattern.variant(p, &matcher, t) {
                        shape = Some(pattern.shape);
                        found.first[pattern.shape as usize].get_or_insert(Lemma { thm: i, vars });
                    }
                }
            }
            if matches!(p.rule(i), Rule::Inst | Rule::InstType) {
                shape = shape.or(found.shapes[p.arg(i, 0) as usize]);
            }
            found.shapes[i as usize] = shape;
        }
        found
    }
}

struct Pattern {
    shape: Shape,
    /// see [`as_term`]
    statement: Tm,
    closed: bool,
    size: u32,
    vars: Vec<Tm>,
}

impl Pattern {
    /// If `t` is the statement with other variables and type variables: the
    /// variables of `t`.
    fn variant(&self, p: &Proof, m: &Matcher, t: Tm) -> Option<Vec<Tm>> {
        let i = m.instance(p, self.statement, t)?;
        let vars: Option<Vec<Tm>> = self.vars.iter().map(|v| i.terms.iter().find(|x| x.0 == *v).map(|x| x.1)).collect();
        let vars = vars?;
        let distinct = |v: &[u32]| (1..v.len()).all(|k| !v[..k].contains(&v[k]));
        let types: Vec<Ty> = i.types.iter().map(|x| x.1).collect();
        let renaming = vars.iter().all(|&v| p.is_var(v)) && distinct(&vars) && types.iter().all(|&y| p.is_type_var(y)) && distinct(&types);
        renaming.then_some(vars)
    }
}

/// A sequent with at most one hypothesis as one term, for matching: `h = c`
/// for `h |- c`. An equation without hypotheses can look the same.
fn as_term(p: &mut Proof, hyps: u32, concl: Tm) -> Option<Tm> {
    match *p.hyps(hyps) {
        [] => Some(concl),
        [h] => Some(p.eq(h, concl)),
        _ => None,
    }
}

/// The statements of the shapes; None where a connective is missing.
fn statements(p: &mut Proof, l: &Logic) -> [Option<Pattern>; SHAPES.len()] {
    use Shape::*;
    let b = p.bool_ty;
    let a = p.name("A");
    let a = p.type_var(a);
    let pred = p.fun_ty(a, b);
    let [r, s, f, x] = [("p", b), ("q", b), ("P", pred), ("x", a)].map(|(n, ty)| {
        let n = p.name(n);
        p.var(n, ty)
    });
    let fx = p.app(f, x);
    SHAPES.map(|shape| {
        let p = &mut *p;
        let (hyp, concl, vars) = match shape {
            Truth => (None, l.truth(p)?, vec![]),
            EqtIntro => {
                let t = l.truth(p)?;
                let e = p.eq(r, t);
                (None, p.eq(r, e), vec![r])
            }
            Mp => {
                let t = l.implies(p, r, s)?;
                (Some(r), p.eq(t, s), vec![r, s])
            }
            Conj => {
                let t = l.and(p, r, s)?;
                (Some(r), p.eq(s, t), vec![r, s])
            }
            Conjunct1 => (Some(l.and(p, r, s)?), r, vec![r, s]),
            Conjunct2 => (Some(l.and(p, r, s)?), s, vec![r, s]),
            Disch => {
                let (t, u) = (l.and(p, r, s)?, l.implies(p, r, s)?);
                let e = p.eq(t, r);
                (None, p.eq(e, u), vec![r, s])
            }
            ImpAntisym => {
                let (t, u) = (l.implies(p, r, s)?, l.implies(p, s, r)?);
                let (t, e) = (l.and(p, t, u)?, p.eq(r, s));
                (None, p.eq(t, e), vec![r, s])
            }
            NotElim | NotIntro => {
                let (t, u) = (l.not(p, r)?, l.refutes(p, r)?);
                (None, if shape == NotElim { p.eq(t, u) } else { p.eq(u, t) }, vec![r])
            }
            Spec => {
                let t = l.quantifier(p, l.forall, f)?;
                (None, l.implies(p, t, fx)?, vec![f, x])
            }
            SpecHyp => (Some(l.quantifier(p, l.forall, f)?), fx, vec![f, x]),
            Gen => {
                let (t, truth) = (l.quantifier(p, l.forall, f)?, l.truth(p)?);
                let always = p.lam(a, truth);
                let e = p.eq(f, always);
                (None, p.eq(e, t), vec![f])
            }
            Exists => (Some(fx), l.quantifier(p, l.exists, f)?, vec![f, x]),
            Choose => {
                let t = l.implies(p, fx, s)?;
                let t = p.close(x, t);
                let (t, e) = (l.quantifier(p, l.forall, t)?, l.quantifier(p, l.exists, f)?);
                let u = l.implies(p, e, s)?;
                (None, l.implies(p, t, u)?, vec![f, s])
            }
            Select => {
                let choose = p.name("@");
                let ty = p.fun_ty(pred, a);
                let choose = p.constant(choose, ty).ok()?;
                let t = p.app(choose, f);
                let t = p.app(f, t);
                let mut t = l.implies(p, fx, t)?;
                for v in [x, f] {
                    let body = p.close(v, t);
                    t = l.quantifier(p, l.forall, body)?;
                }
                (None, t, vec![])
            }
        };
        let hyps = hyp.map_or(NO_HYPS, |h| p.hyps_of(&[h]));
        let statement = as_term(p, hyps, concl)?;
        Some(Pattern { shape, statement, closed: hyp.is_none(), size: p.tree_size(statement), vars })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::logic::bool_lemmas;

    #[test]
    fn the_lemmas_of_hol_light_are_recognised() {
        let (mut p, o) = bool_lemmas();
        let l = Logic::new(&mut p);
        let names = [l.truth, l.and, l.implies, l.forall, l.exists, l.falsity, l.not].map(|n| p.name_str(n).to_owned());
        assert_eq!(names, ["T", "/\\", "==>", "!", "?", "F", "~"]);
        let lemmas = Lemmas::new(&mut p, &l);
        for (shape, name) in SHAPES.iter().map(|&s| (s, format!("{s:?}"))) {
            let lemma = lemmas.get(shape).unwrap_or_else(|| panic!("{name} is missing"));
            let (i, _) = o.named.iter().find(|x| x.1 == name).unwrap();
            assert_eq!(lemma.thm, *i, "{name}: {}", p.show_thm(lemma.thm, 200));
        }
    }

    #[test]
    fn instances_keep_the_shape_and_other_statements_have_none() {
        let (mut p, _) = bool_lemmas();
        let l = Logic::new(&mut p);
        let i = Lemmas::new(&mut p, &l).get(Shape::Conj).unwrap().clone();
        // p := q makes the variables equal, so this is an instance only
        let same = p.inst(i.thm, &[(i.vars[0], i.vars[1])]).unwrap();
        // q |- q = T and |- q = (q = T) are different statements
        let truth = l.truth(&mut p).unwrap();
        let eq = p.eq(i.vars[1], truth);
        let assumed = p.assume(eq).unwrap();
        let lemmas = Lemmas::new(&mut p, &l);
        assert!(lemmas.is(same, Shape::Conj));
        assert_eq!(lemmas.get(Shape::Conj).unwrap().thm, i.thm);
        assert_eq!(lemmas.shapes[assumed as usize], None);
    }
}
