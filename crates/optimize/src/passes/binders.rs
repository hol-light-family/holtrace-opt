//! Gives equal terms the same bound names.
//!
//! The rules compare terms up to bound names. From `|- (!x. P x) = q` and
//! `|- !y. P y`, EQ_MP proves `|- q`. But the file has both terms, with all
//! parts that mention the variable, and a checker walks both to see that they
//! are equal. If they are one object, it sees that at once.
//!
//! So each class of equal abstractions gets one name. These places take it:
//! - the terms of REFL and ASSUME,
//! - the values of INST,
//! - in `(\x. b) x`, the term of a BETA, the abstractions inside `b`.
//!
//! Other names can't change: those in axioms and definitions, and the
//! variables of BETA and ABS, which are free in other lines. A class that has
//! such a name takes it. If not, it takes the first one that it has in a
//! statement of the new proof, because all instances of a lemma have the
//! bound names of the lemma.
//!
//! It helps every proof, and most of all those with large terms below
//! binders, as in decoders of machine code. `group`, `patterns` and `rename`
//! look for equal terms and find more after it.
//!
//! Sound because each inference is run again. Named theorems get their own
//! names back at the end, see [`restate`](crate::outline::restate). Cost: one
//! substitution for each class that takes another name.

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::util::{FastMap, FastSet};
use inspect::{Proof, Result, Rule, Term, Thm, Tm};

pub struct Binders;

impl Pass for Binders {
    fn name(&self) -> &'static str {
        "binders"
    }
    fn about(&self) -> &'static str {
        "gives equal terms the same bound names; fewer bytes, and less work for checkers that compare terms"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let mut forms = Forms::default();
        forms.find_fixed_names(p);
        let (new, counts) = Rebuild::new(p).finish(&mut forms, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

/// One form for all terms that are equal up to bound names. A class of such
/// terms has the number of its nameless term.
#[derive(Default)]
struct Forms {
    /// the bound variable for each class of abstractions
    names: FastMap<Tm, Tm>,
    /// the form of each class that a line needed
    chosen: FastMap<Tm, Tm>,
    /// terms with all their names in the table
    seen: FastSet<Tm>,
}

impl Forms {
    /// First the names in terms that the file has in any case.
    fn find_fixed_names(&mut self, p: &mut Proof) {
        let of_rule = |p: &Proof, rule| (0..p.len()).filter(|&i| p.rule(i) == rule).collect::<Vec<Thm>>();
        for rule in [Rule::Axiom, Rule::Define, Rule::TypeDef, Rule::TypeDefRep, Rule::Given] {
            for i in of_rule(p, rule) {
                self.learn(p, p.concl(i));
            }
        }
        for i in of_rule(p, Rule::Beta) {
            if let Term::App { fun, .. } = p.term(p.arg(i, 0)) {
                self.name(p, fun);
            }
        }
        for i in of_rule(p, Rule::Abs) {
            if let Some((l, r)) = p.dest_eq(p.concl(i)) {
                self.name(p, l);
                self.name(p, r);
            }
        }
    }

    /// Uses the name of this abstraction for its class if there is none yet.
    fn name(&mut self, p: &mut Proof, t: Tm) {
        if let Term::Abs { var, .. } = p.term(t) {
            self.names.entry(p.alpha(t)).or_insert(var);
        }
    }

    /// The same for all abstractions in a term.
    fn learn(&mut self, p: &mut Proof, t: Tm) {
        let mut todo = vec![t];
        while let Some(t) = todo.pop() {
            if p.alpha(t) == t || !self.seen.insert(t) {
                continue;
            }
            self.name(p, t);
            match p.term(t) {
                Term::App { fun, arg } => todo.extend([arg, fun]),
                Term::Abs { body, .. } => todo.push(body),
                _ => {}
            }
        }
    }

    /// The form of the class of `t`.
    fn of(&mut self, p: &mut Proof, t: Tm) -> Tm {
        let class = p.alpha(t);
        if class == t {
            return t;
        }
        if let Some(&form) = self.chosen.get(&class) {
            return form;
        }
        let form = match p.term(t) {
            Term::App { fun, arg } => {
                let (f, x) = (self.of(p, fun), self.of(p, arg));
                p.app(f, x)
            }
            Term::Abs { var, body } => {
                // not free in the body, because a term of this class has it
                let name = *self.names.entry(class).or_insert(var);
                let body = if name == var { body } else { p.subst(&[(var, name)], body) };
                let body = self.of(p, body);
                p.abs(name, body)
            }
            _ => t,
        };
        self.chosen.insert(class, form);
        form
    }
}

impl Rewrite for Forms {
    fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        let new = match r.p.rule(i) {
            rule @ (Rule::Refl | Rule::Assume) => {
                let t = self.of(r.p, r.p.arg(i, 0));
                r.infer(rule, &[t])?
            }
            Rule::Beta => {
                let Term::App { fun, arg } = r.p.term(r.p.arg(i, 0)) else { return Ok(None) };
                let Term::Abs { var, body } = r.p.term(fun) else { return Ok(None) };
                let body = self.of(r.p, body);
                let fun = r.p.abs(var, body);
                let t = r.p.app(fun, arg);
                r.infer(Rule::Beta, &[t])?
            }
            Rule::Inst => {
                let th = r.image(self, r.p.premises(i)[0])?;
                let pairs: Vec<(Tm, Tm)> = r.p.pairs(i).into_iter().map(|(v, t)| (v, self.of(r.p, t))).collect();
                r.inst(th, &pairs)?
            }
            _ => r.copy(self, i)?,
        };
        self.learn(r.p, r.p.concl(new));
        Ok(Some(new))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outline::restate_all;
    use crate::pipeline::State;
    use crate::random::Random;
    use crate::testing::{assume_eq, fuzz, random_proof, run_on};

    #[test]
    fn random_proofs_keep_their_theorems() {
        fuzz(&Binders, 0..1000, 150, 0);
    }

    /// Gives every second bound variable another name.
    struct Mix(Random);

    impl Mix {
        fn term(&mut self, p: &mut Proof, t: Tm) -> Tm {
            match p.term(t) {
                Term::App { fun, arg } => {
                    let (f, x) = (self.term(p, fun), self.term(p, arg));
                    p.app(f, x)
                }
                Term::Abs { var, body } => {
                    let new = p.primed(var);
                    let (name, body) = match self.0.coin() && !p.is_free(new, body) {
                        true => (new, p.subst(&[(var, new)], body)),
                        false => (var, body),
                    };
                    let body = self.term(p, body);
                    p.abs(name, body)
                }
                _ => t,
            }
        }
    }

    impl Rewrite for Mix {
        fn rewrite(&mut self, r: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
            let rule = r.p.rule(i);
            if !matches!(rule, Rule::Refl | Rule::Assume) {
                return Ok(None);
            }
            let t = self.term(r.p, r.p.arg(i, 0));
            r.infer(rule, &[t]).map(Some)
        }
    }

    #[test]
    fn checkers_walk_fewer_terms() {
        let (mut before, mut after) = (0, 0);
        for seed in 0..300 {
            let (p, o) = random_proof(seed, 150);
            let mut s = State::new(&p, &o).unwrap();
            let (mut mixed, _) = Rebuild::new(&mut s.proof).finish(&mut Mix(Random::new(seed)), &s.outline).unwrap();
            restate_all(&mut s.proof, &s.outline, &mut mixed).unwrap();
            let mut s = State::new(&s.proof, &mixed).unwrap();
            before += s.size.compared;
            after += s.apply(&Binders, &mut Context::new(&Binders)).unwrap().size.compared;
        }
        assert!(after < before / 4, "{before} -> {after}");
    }

    fn abstractions(s: &State) -> Vec<String> {
        let all = (0..s.proof.term_count() as Tm).filter(|&t| matches!(s.proof.term(t), Term::Abs { .. }));
        all.map(|t| s.proof.show(t, 100)).collect()
    }

    /// `\v. v = c`
    fn is(p: &mut Proof, v: Tm, c: Tm) -> Tm {
        let t = p.eq(v, c);
        p.abs(v, t)
    }

    /// From `f = (\x. x = z)` and `(\y. y = z) = g`: `f = g`.
    #[test]
    fn a_term_is_written_once() {
        let (before, after) = run_on(&Binders, |p, [x, y, z]| {
            let (s, t) = (is(p, x, z), is(p, y, z));
            let [f, g] = ["f", "g"].map(|n| {
                let n = p.name(n);
                p.var(n, p.type_of(s))
            });
            let (a, b) = (assume_eq(p, f, s)?, assume_eq(p, t, g)?);
            Ok(vec![p.trans(a, b)?])
        });
        assert_eq!((abstractions(&before).len(), abstractions(&after).len()), (2, 1));
        assert!(before.size.compared > 0);
        assert_eq!(after.size.compared, 0);
    }

    /// `f = (\x. x = z)` comes first, but BETA needs the name y.
    #[test]
    fn the_variable_of_beta_stays() {
        let (before, after) = run_on(&Binders, |p, [x, y, z]| {
            let (s, t) = (is(p, x, z), is(p, y, z));
            let f = p.name("f");
            let f = p.var(f, p.type_of(s));
            let (a, same) = (assume_eq(p, f, s)?, p.refl(x)?);
            // f x = (\x. x = z) x
            let a = p.mk_comb(a, same)?;
            let redex = p.app(t, y);
            let b = p.beta(redex)?;
            let b = p.inst(b, &[(y, x)])?;
            Ok(vec![p.trans(a, b)?])
        });
        assert_eq!((abstractions(&before).len(), abstractions(&after).len()), (2, 1));
        assert!(abstractions(&after)[0].contains("\\y."), "{:?}", abstractions(&after));
    }

    /// BETA `(\x. \y. y = x) x` can use z inside, as ABS does for
    /// `(\z. (\w. z = x) w) = (\z. z = x)`.
    #[test]
    fn names_inside_the_function_of_beta_change() {
        let (before, after) = run_on(&Binders, |p, [x, y, z]| {
            let inner = is(p, y, x);
            let f = p.abs(x, inner);
            let redex = p.app(f, x);
            let b = p.beta(redex)?;
            let w = p.name("w");
            let w = p.var(w, p.type_of(x));
            let t = p.eq(z, x);
            let f = p.abs(w, t);
            let redex = p.app(f, w);
            let a = p.beta(redex)?;
            Ok(vec![b, p.mk_abs(z, a)?])
        });
        let with_y = |s| abstractions(s).iter().filter(|t| t.contains("\\y.")).count();
        assert_eq!((with_y(&before), with_y(&after)), (2, 0), "{:?}", abstractions(&after));
    }

    /// The definition of `id` says `\x. x`, and so does each other line then.
    #[test]
    fn the_names_of_definitions_come_first() {
        let (_, after) = run_on(&Binders, |p, [x, y, z]| {
            let (id, body) = (p.name("id"), p.abs(x, x));
            let id = p.var(id, p.type_of(body));
            let eq = p.eq(id, body);
            let def = p.define(eq)?;
            let f = p.abs(y, y);
            let redex = p.app(f, y);
            let b = p.beta(redex)?;
            let g = p.name("g");
            let g = p.var(g, p.type_of(f));
            let other = p.abs(z, z);
            Ok(vec![def, b, assume_eq(p, g, other)?])
        });
        assert!(abstractions(&after).iter().all(|t| !t.contains("\\z.")), "{:?}", abstractions(&after));
    }
}
