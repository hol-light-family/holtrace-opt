//! Eliminations through `EQ_MP`.
//!
//! Rewriting turns `|- p ==> q` into `|- p ==> r` by `EQ_MP` with an
//! equation that is put together from `|- q = r` by congruences. To take the
//! implication apart, it is enough to take it apart before, and to rewrite
//! the part with `|- q = r`.

use super::{is_name_free, Derived, Form, Node, Part, Piece, Rewriter};
use crate::analysis::Conv;
use crate::rebuild::Rebuild;
use inspect::{Result, Rule, Thm, Tm};

/// Equations between the parts of formulas.
struct Parts {
    /// "true": with the sides exchanged
    equations: Vec<(Form, bool)>,
    /// for [`Part::Body`]: the variable of all equations
    var: Option<Tm>,
    /// the theorem whose part is wanted; it must not mention the variable
    of: Form,
}

impl Rewriter {
    /// The part of `f`, if that is `EQ_MP` with equations that split into
    /// equations between parts.
    pub(super) fn through(&mut self, r: &mut Rebuild, part: Part, f: Form) -> Result<Option<Piece>> {
        let (th, equations) = match self.forms.node(f) {
            &Node::Original(i) => match self.derived[i as usize] {
                Derived::Convert { eq, th } => (self.form(r, th), vec![(self.form(r, eq), false)]),
                _ => return Ok(None),
            },
            Node::Convert(th, equations) => (*th, equations.clone()),
            _ => return Ok(None),
        };
        let mut parts = Parts { equations: vec![], var: None, of: f };
        for (eq, flipped) in equations {
            if !self.split(r, part, eq, flipped, &mut parts) {
                return Ok(None);
            }
        }
        let x = if part == Part::Body {
            let var = match parts.var {
                Some(v) => v,
                None => self.generic_variable(r, f)?,
            };
            Piece { form: self.specialise(r, th, var)?, var, cancelled: true, outside: 0 }
        } else {
            self.eliminate(r, part, th)?
        };
        r.counts.add("eliminations through EQ_MP");
        if parts.equations.is_empty() {
            return Ok(Some(x));
        }
        Ok(Some(Piece { form: self.forms.add(Node::Convert(x.form, parts.equations)), var: x.var, cancelled: true, outside: 0 }))
    }

    /// Adds the equations between the parts of the two sides of `eq`. False
    /// if this equation is not made by congruences of the connective.
    fn split(&mut self, r: &mut Rebuild, part: Part, eq: Form, flipped: bool, parts: &mut Parts) -> bool {
        let &Node::Original(i) = self.forms.node(self.forms.core(eq)) else { return false };
        if self.trivial.get(i) {
            return true;
        }
        let Some((a, b)) = r.p.dest_eq(r.p.concl(i)) else { return false };
        if !part.shows(r.p, &self.logic, a) || !part.shows(r.p, &self.logic, b) {
            return false;
        }
        match r.p.rule(i) {
            Rule::Trans => {
                let (a, b) = (r.p.arg(i, 0), r.p.arg(i, 1));
                let (a, b) = if flipped { (b, a) } else { (a, b) };
                [a, b].into_iter().all(|e| {
                    let e = self.under(r, e, eq);
                    self.split(r, part, e, flipped, parts)
                })
            }
            Rule::EqMp => {
                let Some(conv) = Conv::dest(r.p, &self.trivial, i) else { return false };
                conv.chain(flipped).into_iter().all(|e| {
                    let form = self.under(r, e.thm, eq);
                    self.split(r, part, form, e.flipped, parts)
                })
            }
            Rule::Comb => self.split_congruence(r, part, i, eq, flipped, parts),
            _ => false,
        }
    }

    /// The same for `MK_COMB f x`, theorem `i`, the core of `eq`.
    fn split_congruence(&mut self, r: &mut Rebuild, part: Part, i: Thm, eq: Form, flipped: bool, parts: &mut Parts) -> bool {
        let (f, x) = (r.p.arg(i, 0), r.p.arg(i, 1));
        let same = self.trivial.get(f);
        match part {
            Part::Right => {}
            // the hypothesis of the result must not change
            Part::Consequence if same => {}
            Part::Left if same => return true,
            Part::Left => {
                // f: (/\) p = (/\) p'
                let g = self.form(r, f);
                let &Node::Original(j) = self.forms.node(self.forms.core(g)) else { return false };
                if r.p.rule(j) != Rule::Comb || !self.trivial.get(r.p.arg(j, 0)) {
                    return false;
                }
                let e = self.under(r, r.p.arg(j, 1), g);
                parts.equations.push((self.forms.around(e, eq), flipped));
                return true;
            }
            Part::Body if same => {
                let e = self.under(r, x, eq);
                return self.split_abstractions(r, e, flipped, parts);
            }
            _ => return false,
        }
        if !self.trivial.get(x) {
            parts.equations.push((self.under(r, x, eq), flipped));
        }
        true
    }

    /// The same for an equation between predicates, `(\x. a) = (\x. b)`.
    fn split_abstractions(&mut self, r: &mut Rebuild, eq: Form, flipped: bool, parts: &mut Parts) -> bool {
        let &Node::Original(i) = self.forms.node(self.forms.core(eq)) else { return false };
        if self.trivial.get(i) {
            return true;
        }
        match r.p.rule(i) {
            Rule::Trans => {
                let (a, b) = (r.p.arg(i, 0), r.p.arg(i, 1));
                let (a, b) = if flipped { (b, a) } else { (a, b) };
                [a, b].into_iter().all(|e| {
                    let e = self.under(r, e, eq);
                    self.split_abstractions(r, e, flipped, parts)
                })
            }
            Rule::Abs => {
                let (x, th) = (r.p.arg(i, 0), r.p.arg(i, 1));
                let Some(x) = self.still_generic(r, eq, x) else { return false };
                if self.trivial.get(th) {
                    return true;
                }
                let e = self.under(r, th, eq);
                let var = match parts.var {
                    Some(v) => v,
                    None => self.variant(r, x, parts.of),
                };
                parts.var = Some(var);
                if r.p.type_of(var) != r.p.type_of(x) {
                    return false;
                }
                parts.equations.push((self.forms.inst(e, vec![(x, var)]), flipped));
                true
            }
            _ => false,
        }
    }

    /// The variable `x` of an `ABS`, the core of `f`, after the steps of
    /// `f`. None if one of them would treat x in a special way when it is
    /// applied to the body.
    fn still_generic(&self, r: &mut Rebuild, f: Form, x: Tm) -> Option<Tm> {
        let Some(g) = self.forms.inner(f) else { return Some(x) };
        let x = self.still_generic(r, g, x)?;
        match self.forms.node(f) {
            Node::Inst(_, pairs) => pairs.iter().all(|p| p.0 != x && !is_name_free(r.p, x, p.1)).then_some(x),
            Node::InstType(_, pairs) => (!self.forms.mentions(r.p, g, x)).then(|| r.p.subst_types(pairs, x)),
            &Node::Cut(_, lemma) => (!self.forms.assumes(r.p, lemma, x)).then_some(x),
            _ => unreachable!("not a step"),
        }
    }

    /// The original theorem `i` with the steps of `f` around it.
    fn under(&mut self, r: &mut Rebuild, i: Thm, f: Form) -> Form {
        let e = self.form(r, i);
        self.forms.around(e, f)
    }
}
