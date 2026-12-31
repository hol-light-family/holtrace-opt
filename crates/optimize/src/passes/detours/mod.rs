//! Removes detours: a connective that is introduced and then taken apart.
//!
//! HOL Light states a fact as `!x. p ==> a /\ b`, by `GEN`, `DISCH` and
//! `CONJ`, and every use takes it apart again by `SPEC`, `MP` and
//! `CONJUNCT1`. The pass follows such an *elimination* down to the
//! *introduction* of the same connective, and uses its premises instead:
//!
//! ```text
//! CONJUNCT1 (CONJ a b)             = a
//! MP (DISCH p y) th                = cut th y
//! SPEC t (GEN x y)                 = INST [t/x] y
//! NOT_ELIM (NOT_INTRO y)           = y
//! CHOOSE (x, EXISTS (P, t) a) y    = cut a (INST [t/x] y)
//! IMP_ANTISYM_RULE a b             = DEDUCT_ANTISYM (UNDISCH b) (UNDISCH a)
//! EQT_INTRO th                     = DEDUCT_ANTISYM th TRUTH
//! ```
//!
//! On the way it passes through `INST`, `INST_TYPE`, cuts, other
//! eliminations, and through `EQ_MP` with an equation that rewrites below
//! the connective: `MP (EQ_MP ((p ==> q) = (p ==> r)) y) th` becomes
//! `EQ_MP (q = r) (MP y th)`.
//!
//! If there is no introduction, a lemma of `bool.ml` does the elimination,
//! but once for all uses: `!x. p ==> q` turns into `p |- q`, which costs one
//! `INST` for each use, and a cut for each premise that has a proof.
//!
//! A `CHOOSE` of a fact `?x. P x` without a known witness takes `(@) P`, if
//! the proof has the axiom of choice: `P ((@) P)` follows from the fact in a
//! few steps, and the introduction of `!x. P x ==> q` that `CHOOSE` needs
//! goes away.
//!
//! Terms stay small. An `INST` never moves into a cut, so its terms get to
//! places only where the input had them, or into the hypothesis `P t` for a
//! witness t, which the next cut removes.
//!
//! Connectives and lemmas are found by what they say (see
//! [`Logic`]). A new theorem that does not say the
//! same as the old one is dropped, and the old derivation stays.
//!
//! Nearly linear: every elimination is done once for each form of a
//! theorem, see `forms`.

mod choose;
mod convert;
mod derived;
mod forms;
mod instance;
#[cfg(test)]
mod tests;

use crate::analysis::{trivial_equations, uses, Lemmas, Logic, Shape};
use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use choose::ChoiceFact;
use derived::{derived_rules, Derived};
use forms::{is_name_free, Form, Forms, Node, Part};
use inspect::util::{Bits, FastMap, NONE};
use inspect::{Proof, Result, Rule, Term, Thm, Tm};
use instance::{apply, merge, Step};

pub struct Detours;

impl Pass for Detours {
    fn name(&self) -> &'static str {
        "detours"
    }
    fn about(&self) -> &'static str {
        "removes logical steps that are undone later: DISCH and MP, GEN and SPEC, CONJ and CONJUNCT1, ..; the first pass for every proof"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let mut rewriter = Rewriter::new(p, o);
        let (new, counts) = Rebuild::new(p).finish(&mut rewriter, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// The result of an elimination.
#[derive(Clone, Copy)]
struct Piece {
    form: Form,
    /// For [`Part::Body`]: the variable that stands for any term. It occurs
    /// in no hypothesis, and in the conclusion only for the bound variable.
    var: Tm,
    /// The elimination met an introduction, and needs no lemma.
    cancelled: bool,
    /// Inferences for the steps that came before the elimination in the old
    /// proof, and come after it now.
    outside: u32,
}

struct Rewriter {
    logic: Logic,
    lemmas: Lemmas,
    derived: Vec<Derived>,
    /// theorems `t = t`
    trivial: Bits,
    /// see [`users`]
    users: Vec<u32>,
    forms: Forms,
    /// the form of each original theorem, NONE if not known yet
    of: Vec<Form>,
    pieces: FastMap<(Part, Form), Piece>,
    /// the new theorem of each form, NONE if not proved yet
    built: Vec<Thm>,
    choice: Option<ChoiceFact>,
    /// the original theorem that gets a new proof now
    current: Thm,
}

impl Rewriter {
    fn new(p: &mut Proof, o: &Outline) -> Self {
        let n = p.len() as usize;
        let logic = Logic::new(p);
        let lemmas = Lemmas::new(p, &logic);
        let trivial = trivial_equations(p);
        let derived = derived_rules(p, &lemmas, &trivial);
        Rewriter {
            logic,
            lemmas,
            users: users(uses(p, o), &derived),
            derived,
            trivial,
            forms: Forms::default(),
            of: vec![NONE; n],
            pieces: FastMap::default(),
            built: vec![],
            choice: None,
            current: 0,
        }
    }
}

impl Rewrite for Rewriter {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        let outer = std::mem::replace(&mut self.current, i);
        let new = self.prove(r, i);
        self.current = outer;
        match new {
            Ok(None) => Ok(None),
            Ok(Some(new)) if r.proves(new, i) => Ok(Some(new)),
            // a failed attempt leaves nothing behind but unused steps
            _ => {
                r.counts.add("eliminations left as they were");
                Ok(None)
            }
        }
    }
}

// ---- where an elimination is done ----

impl Rewriter {
    /// How the original theorem `i` can be derived.
    fn form(&mut self, r: &mut Rebuild, i: Thm) -> Form {
        if self.of[i as usize] == NONE {
            // what cannot be described stays whole
            let f = self.describe(r, i).unwrap_or_else(|_| self.whole(i));
            self.forms.set_original(f, i);
            self.of[i as usize] = f;
        }
        self.of[i as usize]
    }

    /// The original theorem without a look at its derivation.
    fn whole(&mut self, i: Thm) -> Form {
        self.forms.add(Node::Original(i))
    }

    fn describe(&mut self, r: &mut Rebuild, i: Thm) -> Result<Form> {
        Ok(match self.derived[i as usize] {
            Derived::Inst(th) => {
                let f = self.form(r, th);
                self.forms.inst(f, r.p.pairs(i))
            }
            Derived::InstType(th) => {
                let f = self.form(r, th);
                self.forms.inst_type(f, r.p.pairs(i))
            }
            Derived::Cut { lemma, th } => {
                let f = self.form(r, th);
                self.cut(f, lemma)
            }
            Derived::Same(th) => self.form(r, th),
            Derived::Conjunct1(th) => self.part(r, Part::Left, th)?,
            Derived::Conjunct2(th) => self.part(r, Part::Right, th)?,
            Derived::Mp { imp, th } => {
                let f = self.part(r, Part::Consequence, imp)?;
                self.cut(f, th)
            }
            Derived::Undisch(th) => self.part(r, Part::Consequence, th)?,
            Derived::NotElim(th) => self.part(r, Part::Refutation, th)?,
            Derived::Spec { all, at } => {
                let f = self.form(r, all);
                self.specialise(r, f, at)?
            }
            Derived::Choose { all, exists } => self.choose(r, i, all, exists)?,
            _ => self.whole(i),
        })
    }

    fn cut(&mut self, f: Form, lemma: Thm) -> Form {
        let lemma = self.whole(lemma);
        self.forms.add(Node::Cut(f, lemma))
    }

    fn part(&mut self, r: &mut Rebuild, part: Part, i: Thm) -> Result<Form> {
        let f = self.form(r, i);
        Ok(self.eliminate(r, part, f)?.form)
    }

    /// From `!x. b`: b with `t` for x.
    fn specialise(&mut self, r: &mut Rebuild, f: Form, t: Tm) -> Result<Form> {
        let x = self.eliminate(r, Part::Body, f)?;
        Ok(self.forms.inst(x.form, vec![(x.var, t)]))
    }

    /// Takes a part from the conclusion of `f`, as deep inside as possible.
    /// There may be an introduction, and if not, the lemma for the
    /// connective is used on a theorem that is more general and has more
    /// uses. Only if too many steps would be repeated, the lemma is used
    /// outside of them.
    fn eliminate(&mut self, r: &mut Rebuild, part: Part, f: Form) -> Result<Piece> {
        if let Some(&x) = self.pieces.get(&(part, f)) {
            return Ok(x);
        }
        let piece = match self.forms.inner(f) {
            Some(g) if self.shows(r, part, g) => {
                let x = self.eliminate(r, part, g)?;
                let outside = x.outside + self.forms.step_cost(f);
                let users = self.forms.original(f).map_or(1, |i| self.users[i as usize]);
                if part.lemma_is_cheaper(outside, users, x.cancelled) {
                    self.by_lemma(r, part, f)?
                } else {
                    Piece { outside, ..self.step_around(r, x, f) }
                }
            }
            _ => self.eliminate_here(r, part, f)?,
        };
        self.pieces.insert((part, f), piece);
        Ok(piece)
    }

    /// Does the conclusion of `f` have the connective of `part`? If the core
    /// has it, all steps keep it.
    fn shows(&mut self, r: &mut Rebuild, part: Part, f: Form) -> bool {
        [self.forms.core(f), f].into_iter().any(|f| {
            let c = self.forms.concl(r.p, &self.logic, f);
            c.is_some_and(|c| part.shows(r.p, &self.logic, c))
        })
    }

    /// The elimination on a core, or on a step that has brought in the
    /// connective.
    fn eliminate_here(&mut self, r: &mut Rebuild, part: Part, f: Form) -> Result<Piece> {
        let rule = match self.forms.node(f) {
            &Node::Original(i) => self.derived[i as usize],
            _ => Derived::Other,
        };
        let (form, var) = match (part, rule) {
            (Part::Left, Derived::Conj { left: None, .. }) => {
                let c = self.forms.concl(r.p, &self.logic, f);
                let t = c.and_then(|c| part.of(r.p, &self.logic, c, NONE)).ok_or("no conjunction")?;
                (self.forms.add(Node::Assume(t)), NONE)
            }
            (Part::Left, Derived::Conj { left: Some(th), .. })
            | (Part::Right, Derived::Conj { right: th, .. })
            | (Part::Consequence, Derived::Disch(th))
            | (Part::Refutation, Derived::NotIntro(th)) => (self.form(r, th), NONE),
            (Part::Body, Derived::Gen { var, th }) => (self.form(r, th), var),
            _ => {
                return match self.through(r, part, f)? {
                    Some(x) => Ok(x),
                    None => self.by_lemma(r, part, f),
                }
            }
        };
        Ok(Piece { form, var, cancelled: true, outside: 0 })
    }

    fn by_lemma(&mut self, r: &mut Rebuild, part: Part, f: Form) -> Result<Piece> {
        let var = if part == Part::Body { self.generic_variable(r, f)? } else { NONE };
        Ok(Piece { form: self.forms.add(Node::Part(part, f, var)), var, cancelled: false, outside: 0 })
    }

    /// For `f: |- !x. b`: x, or a variant of it if f mentions x elsewhere.
    fn generic_variable(&mut self, r: &mut Rebuild, f: Form) -> Result<Tm> {
        let c = self.forms.concl(r.p, &self.logic, f).ok_or("no such form")?;
        let pred = r.p.dest_unary(c, self.logic.forall).ok_or("no quantifier")?;
        let Term::Abs { var, .. } = r.p.term(pred) else { return Err("no bound variable".into()) };
        Ok(self.variant(r, var, f))
    }

    /// `v` with as many primes as it needs to be new to `f`.
    fn variant(&mut self, r: &mut Rebuild, mut v: Tm, f: Form) -> Tm {
        while self.forms.mentions(r.p, f, v) {
            v = r.p.primed(v);
        }
        v
    }

    /// Does the outermost step of `f` around the piece `x` instead.
    fn step_around(&mut self, r: &mut Rebuild, mut x: Piece, f: Form) -> Piece {
        let mut step = self.forms.node(f).clone();
        if x.var != NONE {
            // The variable is bound in `f`. If the step brings in another
            // one of the same name, or replaces one, that is not meant.
            let captured = match &mut step {
                Node::Inst(_, pairs) => {
                    pairs.retain(|p| p.0 != x.var);
                    pairs.iter().any(|p| is_name_free(r.p, x.var, p.1))
                }
                Node::Cut(_, lemma) => self.forms.assumes(r.p, *lemma, x.var),
                // another variable of this name can get its type
                Node::InstType(..) => self.forms.mentions(r.p, f, x.var),
                _ => false,
            };
            if captured {
                x = self.rename(r, x, f);
            }
        }
        match step {
            Node::Inst(_, pairs) => x.form = self.forms.inst(x.form, pairs),
            Node::Cut(_, lemma) => x.form = self.forms.add(Node::Cut(x.form, lemma)),
            Node::InstType(_, pairs) => {
                if x.var != NONE {
                    x.var = r.p.subst_types(&pairs, x.var);
                }
                x.form = self.forms.inst_type(x.form, pairs);
            }
            _ => unreachable!("not a step"),
        }
        x
    }

    /// Takes a variable that is new to the piece and to `f`.
    fn rename(&mut self, r: &mut Rebuild, x: Piece, f: Form) -> Piece {
        let mut var = r.p.primed(x.var);
        while self.forms.mentions(r.p, x.form, var) || self.forms.mentions(r.p, f, var) {
            var = r.p.primed(var);
        }
        Piece { form: self.forms.inst(x.form, vec![(x.var, var)]), var, ..x }
    }
}

// ---- the new proof ----

impl Rewriter {
    /// A shorter derivation of the original theorem `i`, or None.
    fn prove(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        let new = match self.derived[i as usize] {
            Derived::EqtIntro(th) => {
                let truth = self.lemma(r, Shape::Truth)?.0;
                let th = r.image(self, th)?;
                r.infer(Rule::Deduct, &[th, truth])?
            }
            Derived::ImpAntisym(a, b) => {
                let a = self.part(r, Part::Consequence, a)?;
                let b = self.part(r, Part::Consequence, b)?;
                let (a, b) = (self.build(r, a)?, self.build(r, b)?);
                r.infer(Rule::Deduct, &[b, a])?
            }
            Derived::Conjunct1(_)
            | Derived::Conjunct2(_)
            | Derived::Mp { .. }
            | Derived::Undisch(_)
            | Derived::Spec { .. }
            | Derived::NotElim(_)
            | Derived::Choose { .. } => {
                let f = self.form(r, i);
                if *self.forms.node(f) == Node::Original(i) {
                    return Ok(None);
                }
                self.build(r, f)?
            }
            _ => return Ok(None),
        };
        Ok(Some(new))
    }

    /// Proves the theorem that `f` describes.
    fn build(&mut self, r: &mut Rebuild, f: Form) -> Result<Thm> {
        if let Some(&th) = self.built.get(f as usize) {
            if th != NONE {
                return Ok(th);
            }
        }
        let th = match self.forms.node(f).clone() {
            Node::Original(i) => r.image(self, i)?,
            Node::Assume(t) => r.infer(Rule::Assume, &[t])?,
            Node::Part(part, g, x) => {
                let th = self.build(r, g)?;
                self.by_kernel(r, part, th, x)?
            }
            Node::Convert(g, equations) => {
                let mut th = self.build(r, g)?;
                for (eq, flipped) in equations {
                    let eq = self.build(r, eq)?;
                    let eq = if flipped { r.sym(eq)? } else { eq };
                    th = r.eq_mp(eq, th)?;
                }
                th
            }
            Node::Cut(g, lemma) => {
                let th = self.build(r, g)?;
                let lemma = self.build(r, lemma)?;
                r.cut(lemma, th)?
            }
            Node::Inst(..) | Node::InstType(..) => self.build_instance(r, f)?,
        };
        if self.built.len() < self.forms.len() {
            self.built.resize(self.forms.len(), NONE);
        }
        self.built[f as usize] = th;
        Ok(th)
    }

    /// Several `INST` and `INST_TYPE` in a row become one of each.
    fn build_instance(&mut self, r: &mut Rebuild, f: Form) -> Result<Thm> {
        let (core, steps) = self.forms.instances(f);
        let mut th = self.build(r, core)?;
        let steps = merge(r.p, th, steps);
        if let rule @ (Rule::Refl | Rule::Assume) = r.p.rule(th) {
            let t = apply(r.p, &steps, r.p.arg(th, 0));
            return r.infer(rule, &[t]);
        }
        for step in &steps {
            th = match step {
                Step::Terms(pairs) => r.inst(th, pairs)?,
                Step::Types(pairs) => r.inst_type(th, pairs)?,
            };
        }
        Ok(th)
    }

    /// The new version of a lemma, and its variables. The lemma has to come
    /// before the theorem that needs it, so that no proof becomes circular.
    fn lemma(&mut self, r: &mut Rebuild, shape: Shape) -> Result<(Thm, Vec<Tm>)> {
        match self.lemmas.get(shape) {
            Some(l) if l.thm < self.current => {
                let (i, vars) = (l.thm, l.vars.clone());
                Ok((r.image(self, i)?, vars))
            }
            _ => Err("a lemma of the logic is missing".into()),
        }
    }

    /// An elimination by the lemma for the connective, applied to `th`.
    fn by_kernel(&mut self, r: &mut Rebuild, part: Part, th: Thm, x: Tm) -> Result<Thm> {
        let c = r.p.concl(th);
        let l = self.logic;
        let (shape, terms) = match part {
            Part::Left => (Shape::Conjunct1, r.p.dest_binary(c, l.and).map(|t| vec![t.0, t.1])),
            Part::Right => (Shape::Conjunct2, r.p.dest_binary(c, l.and).map(|t| vec![t.0, t.1])),
            Part::Consequence => (Shape::Mp, r.p.dest_binary(c, l.implies).map(|t| vec![t.0, t.1])),
            Part::Refutation => (Shape::NotElim, r.p.dest_unary(c, l.not).map(|t| vec![t])),
            Part::Body => return self.spec(r, th, x),
        };
        let terms = terms.ok_or("the connective is missing")?;
        let (lemma, vars) = self.lemma(r, shape)?;
        let pairs: Vec<_> = vars.into_iter().zip(terms).collect();
        let lemma = r.inst(lemma, &pairs)?;
        match part {
            // [p /\ q] |- p
            Part::Left | Part::Right => r.cut(th, lemma),
            // [p] |- (p ==> q) = q
            _ => r.eq_mp(lemma, th),
        }
    }

    /// From `th: |- !x. b`: b with the variable `v` for x.
    fn spec(&mut self, r: &mut Rebuild, th: Thm, v: Tm) -> Result<Thm> {
        let pred = r.p.dest_unary(r.p.concl(th), self.logic.forall).ok_or("no quantifier")?;
        let Term::Abs { var, .. } = r.p.term(pred) else { return Err("no bound variable".into()) };
        // [(!) P] |- P x
        let (lemma, vars) = match self.lemma(r, Shape::SpecHyp) {
            Ok(l) => l,
            Err(_) => {
                let (_, vars) = self.lemma(r, Shape::Spec)?;
                let i = self.lemmas.get(Shape::Spec).ok_or("no lemma for SPEC")?.thm;
                let f = self.part(r, Part::Consequence, i)?;
                (self.build(r, f)?, vars)
            }
        };
        let types = [(r.p.type_of(vars[1]), r.p.type_of(v))];
        let lemma = r.inst_type(lemma, &types)?;
        let vars = [vars[0], vars[1]].map(|v| r.p.subst_types(&types, v));
        let lemma = r.inst(lemma, &[(vars[0], pred), (vars[1], v)])?;
        let th = r.cut(th, lemma)?;
        let redex = r.p.app(pred, var);
        let beta = r.infer(Rule::Beta, &[redex])?;
        let beta = r.inst(beta, &[(var, v)])?;
        r.eq_mp(beta, th)
    }
}

/// How many users every theorem will have, given how many it has now: who
/// takes `DISCH p th` apart uses `th` instead.
fn users(mut n: Vec<u32>, derived: &[Derived]) -> Vec<u32> {
    for i in (0..n.len()).rev() {
        if let Derived::Same(th) | Derived::Disch(th) | Derived::Gen { th, .. } | Derived::NotIntro(th) = derived[i] {
            n[th as usize] += n[i].saturating_sub(1);
        }
    }
    n
}
