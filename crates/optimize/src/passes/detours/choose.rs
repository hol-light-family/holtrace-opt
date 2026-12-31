//! `CHOOSE`: from `|- !x. P x ==> q` and `|- ?x. P x` to `|- q`.

use super::{Derived, Form, Node, Part, Rewriter};
use crate::analysis::Shape;
use crate::rebuild::Rebuild;
use inspect::{Proof, Result, Term, Thm, Tm};

/// `[(?) P] |- P ((@) P)`, the way from `CHOOSE` to the choice operator.
#[derive(Clone, Copy)]
pub(super) struct ChoiceFact {
    form: Form,
    pred: Tm,
    select: Tm,
}

impl Rewriter {
    /// The form of `CHOOSE`, theorem `i`, from `all: |- !x. P x ==> q` and
    /// `exists: |- ?x. P x`; without the second, that is a hypothesis of
    /// the result.
    pub(super) fn choose(&mut self, r: &mut Rebuild, i: Thm, all: Thm, exists: Option<Thm>) -> Result<Form> {
        if let Some((t, fact)) = exists.and_then(|th| self.known_witness(r, th)) {
            return self.with_witness(r, all, t, fact);
        }
        if let Some((t, fact)) = self.chosen_witness(r, i, exists)? {
            return self.with_witness(r, all, t, fact);
        }
        // MP (MP lemma all) exists
        let f = self.part(r, Part::Consequence, r.p.arg(i, 1))?;
        Ok(match exists {
            Some(th) => self.cut(f, th),
            None => f,
        })
    }

    /// From `all: |- !x. P x ==> q` and `fact: |- P t`: q.
    fn with_witness(&mut self, r: &mut Rebuild, all: Thm, t: Tm, fact: Form) -> Result<Form> {
        let f = self.form(r, all);
        let f = self.specialise(r, f, t)?;
        let f = self.eliminate(r, Part::Consequence, f)?.form;
        Ok(self.forms.add(Node::Cut(f, fact)))
    }

    /// If `th: |- ?x. P x` comes from `|- P t` by `EXISTS`, and perhaps some
    /// steps: t, and `|- P t` after these steps.
    fn known_witness(&mut self, r: &mut Rebuild, th: Thm) -> Option<(Tm, Form)> {
        let f = self.form(r, th);
        let &Node::Original(i) = self.forms.node(self.forms.core(f)) else { return None };
        let Derived::Exists { fact, lemma } = self.derived[i as usize] else { return None };
        let &[pt] = r.p.hyps(r.p.hyps_id(lemma)) else { return None };
        let Term::App { arg, .. } = r.p.term(pt) else { return None };
        let t = r.p.named(arg);
        let t = self.forms.outside(r.p, f, t);
        let fact = self.form(r, fact);
        Some((t, self.forms.around(fact, f)))
    }

    /// The witness `(@) P` with the fact `P ((@) P)`; None without the axiom
    /// of choice.
    fn chosen_witness(&mut self, r: &mut Rebuild, i: Thm, exists: Option<Thm>) -> Result<Option<(Tm, Form)>> {
        let Some(choice) = self.choice_fact(r)? else { return Ok(None) };
        // |- (?) P ==> q
        let imp = r.p.concl(r.p.arg(i, 1));
        let (ex, _) = r.p.dest_binary(imp, self.logic.implies).ok_or("CHOOSE: no implication")?;
        let pred = r.p.dest_unary(ex, self.logic.exists).ok_or("CHOOSE: no existential fact")?;
        r.counts.add("CHOOSE by the choice operator");
        let mut types = vec![];
        r.p.type_match(r.p.type_of(choice.pred), r.p.type_of(pred), &mut types);
        let fact = self.forms.inst_type(choice.form, types.clone());
        let mut fact = self.forms.inst(fact, vec![(r.p.subst_types(&types, choice.pred), pred)]);
        if let Some(th) = exists {
            fact = self.cut(fact, th);
        }
        let select = r.p.subst_types(&types, choice.select);
        Ok(Some((r.p.app(select, pred), fact)))
    }

    /// `[(?) P] |- P ((@) P)`, from the axiom `!P x. P x ==> P ((@) P)` and
    /// the lemma of `CHOOSE`.
    fn choice_fact(&mut self, r: &mut Rebuild) -> Result<Option<ChoiceFact>> {
        if self.choice.is_none() {
            let (Some(axiom), Some(choose)) = (self.lemmas.get(Shape::Select), self.lemmas.get(Shape::Choose)) else { return Ok(None) };
            let (axiom, choose, pred, q) = (axiom.thm, choose.thm, choose.vars[0], choose.vars[1]);
            if axiom >= self.current || choose >= self.current {
                return Ok(None);
            }
            // [!x. P x ==> q; (?) P] |- q
            let f = self.part(r, Part::Consequence, choose)?;
            let f = self.eliminate(r, Part::Consequence, f)?.form;
            // |- !x. P x ==> P ((@) P)
            let all = self.whole(axiom);
            let bound = self.generic_variable(r, all)?;
            let mut types = vec![];
            r.p.type_match(r.p.type_of(bound), r.p.type_of(pred), &mut types);
            let all = self.forms.inst_type(all, types);
            let all = self.specialise(r, all, pred)?;
            let c = self.forms.concl(r.p, &self.logic, all).ok_or("the axiom of choice looks different")?;
            let select = chosen(r.p, c).ok_or("the axiom of choice looks different")?;
            let goal = r.p.app(select, pred);
            let goal = r.p.app(pred, goal);
            let form = self.forms.inst(f, vec![(q, goal)]);
            let form = self.forms.add(Node::Cut(form, all));
            self.choice = Some(ChoiceFact { form, pred, select });
        }
        Ok(self.choice)
    }
}

/// From `!x. P x ==> P ((@) P)`: `(@)`.
fn chosen(p: &Proof, t: Tm) -> Option<Tm> {
    let Term::App { arg, .. } = p.term(t) else { return None };
    let Term::Abs { body, .. } = p.term(arg) else { return None };
    let Term::App { arg, .. } = p.term(body) else { return None };
    let Term::App { arg, .. } = p.term(arg) else { return None };
    let Term::App { fun, .. } = p.term(arg) else { return None };
    Some(fun)
}
