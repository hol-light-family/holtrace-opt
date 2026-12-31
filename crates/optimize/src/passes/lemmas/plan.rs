//! The plan of a shorter proof, and how to carry it out.
//!
//! A plan is a graph of *forms*. A form is one instance of the general
//! theorem of a class that the new proof has a line for, together with the
//! way to prove it.

use super::classes::*;
use super::rules::{dest_redex, Rules};
use super::tools::*;
use inspect::util::{chain, IdTable, NONE};
use inspect::{Proof, Result, Rule, Thm, Tm};

pub type FormId = u32;

#[derive(Clone, Copy, Debug)]
pub enum How {
    Pending,
    /// by the rule of the class; `binder` is the variable of ABS
    Rule {
        premises: [FormId; 2],
        binder: Tm,
    },
    /// by INST; the slice lists variable, value, variable, value, ..
    Inst {
        of: FormId,
        pairs: Slice,
    },
    /// it is the same theorem as another form
    Same(FormId),
}

#[derive(Clone, Copy, Debug)]
pub struct Form {
    pub class: ClassId,
    /// values of the class's metavariables
    values: Slice,
    /// the next form of the same class, NONE at the end
    next: FormId,
    pub how: How,
}

pub struct Plan {
    forms: Vec<Form>,
    values: Arena,
    pub pairs: Arena,
    first_of: Vec<FormId>,
    ids: IdTable,
}

impl Plan {
    pub fn new(classes: u32) -> Self {
        Plan {
            forms: vec![],
            values: Arena::default(),
            pairs: Arena::default(),
            first_of: vec![NONE; classes as usize],
            ids: IdTable::default(),
        }
    }

    pub fn count(&self) -> usize {
        self.forms.len()
    }
    #[inline]
    pub fn form(&self, f: FormId) -> &Form {
        &self.forms[f as usize]
    }
    #[inline]
    pub fn form_mut(&mut self, f: FormId) -> &mut Form {
        &mut self.forms[f as usize]
    }
    #[inline]
    pub fn values(&self, f: FormId) -> &[Tm] {
        self.values.get(self.form(f).values)
    }
    pub fn is_pending(&self, f: FormId) -> bool {
        matches!(self.form(f).how, How::Pending)
    }

    fn hash(class: ClassId, values: &[Tm]) -> u64 {
        values.iter().fold(chain(0x1234, class as u64), |h, &x| chain(h, x as u64))
    }

    fn find_hash(&self, h: u64, class: ClassId, values: &[Tm]) -> Option<FormId> {
        self.ids.find(h, |f| self.form(f).class == class && self.values(f) == values)
    }

    /// The form of a class with these values.
    pub fn find(&self, class: ClassId, values: &[Tm]) -> Option<FormId> {
        self.find_hash(Self::hash(class, values), class, values)
    }

    /// The form of a class with these values, new if there is none.
    pub fn form_for(&mut self, class: ClassId, values: &[Tm]) -> FormId {
        let h = Self::hash(class, values);
        if let Some(f) = self.find_hash(h, class, values) {
            return f;
        }
        let f = self.forms.len() as FormId;
        let first = std::mem::replace(&mut self.first_of[class as usize], f);
        let values = self.values.add(values);
        self.forms.push(Form { class, values, next: first, how: How::Pending });
        self.ids.insert(h, f);
        f
    }

    /// The forms of a class that have no proof yet, the latest first.
    pub fn pending(&self, class: ClassId) -> Vec<FormId> {
        let some = |f: FormId| (f != NONE).then_some(f);
        std::iter::successors(some(self.first_of[class as usize]), |&f| some(self.form(f).next)).filter(|&f| self.is_pending(f)).collect()
    }

    /// The forms that a proof uses directly.
    fn uses(&self, f: FormId) -> [FormId; 2] {
        match self.form(f).how {
            How::Rule { premises, .. } => premises,
            How::Inst { of, .. } | How::Same(of) => [of, NONE],
            How::Pending => [NONE; 2],
        }
    }
}

/// Runs the inferences of a plan.
pub struct Builder<'a> {
    pub p: &'a mut Proof,
    r: &'a mut Rules,
    classes: &'a Classes,
    plan: &'a Plan,
    done: Vec<Thm>,
    /// lines that only this form needs, roughly
    size: Vec<f32>,
    /// all lines in the order in which they should be written
    pub order: Vec<Thm>,
}

impl<'a> Builder<'a> {
    pub fn new(p: &'a mut Proof, r: &'a mut Rules, classes: &'a Classes, plan: &'a Plan) -> Self {
        let n = plan.count();
        let mut users = vec![0u32; n];
        for f in 0..n as FormId {
            for u in plan.uses(f).into_iter().filter(|&u| u != NONE) {
                users[u as usize] += 1;
            }
        }
        let mut b = Builder { p, r, classes, plan, done: vec![NONE; n], size: vec![-1.0; n], order: vec![] };
        for f in 0..n as FormId {
            b.measure(f, &users);
        }
        b
    }

    fn measure(&mut self, f: FormId, users: &[u32]) -> f32 {
        if self.size[f as usize] < 0.0 {
            self.size[f as usize] = 1.0;
            let mut s = 1.0;
            for u in self.plan.uses(f).into_iter().filter(|&u| u != NONE) {
                s += if users[u as usize] > 1 { 1.0 } else { self.measure(u, users) };
            }
            self.size[f as usize] = s;
        }
        self.size[f as usize]
    }

    fn infer(&mut self, rule: Rule, args: &[u32]) -> Result<Thm> {
        let i = self.p.infer(rule, args)?;
        self.order.push(i);
        Ok(i)
    }

    /// Uses a line of the old proof as it is.
    fn keep(&mut self, i: Thm) -> Thm {
        self.order.push(i);
        i
    }

    pub fn theorem(&mut self, f: FormId) -> Result<Thm> {
        if self.done[f as usize] != NONE {
            return Ok(self.done[f as usize]);
        }
        let form = *self.plan.form(f);
        let i = match form.how {
            How::Pending => return Err("a form without a proof".into()),
            How::Same(g) => self.theorem(g)?,
            How::Inst { of, pairs } => {
                let mut args = vec![self.theorem(of)?];
                args.extend(self.plan.pairs.get(pairs).iter().map(|&x| self.p.named(x)));
                self.infer(Rule::Inst, &args)?
            }
            How::Rule { premises, binder } => {
                let premises = self.premises(premises)?;
                if self.classes.is_schematic(form.class) {
                    self.general_step(f, premises, binder)?
                } else {
                    self.old_step(self.classes.class(form.class).example, premises)?
                }
            }
        };
        self.done[f as usize] = i;
        Ok(i)
    }

    /// Proves the premises, the larger proof first: then the result of the
    /// smaller one is close to its use, and a short reference is enough.
    fn premises(&mut self, [a, b]: [FormId; 2]) -> Result<[Thm; 2]> {
        if a == NONE {
            return Ok([NONE; 2]);
        }
        if b == NONE {
            return Ok([self.theorem(a)?, NONE]);
        }
        if self.size[b as usize] > self.size[a as usize] {
            let y = self.theorem(b)?;
            Ok([self.theorem(a)?, y])
        } else {
            Ok([self.theorem(a)?, self.theorem(b)?])
        }
    }

    /// The line `i` of the old proof with new premises.
    fn old_step(&mut self, i: Thm, premises: [Thm; 2]) -> Result<Thm> {
        let rule = self.p.rule(i);
        let same = self.p.premises(i).iter().zip(premises).all(|(&a, b)| a == b);
        if same || rule.is_fixed() {
            return Ok(self.keep(i));
        }
        let mut args = self.p.args(i).to_vec();
        match rule {
            Rule::Abs => args[1] = premises[0],
            Rule::Inst | Rule::InstType => args[0] = premises[0],
            _ => args.copy_from_slice(&premises),
        }
        self.infer(rule, &args)
    }

    fn general_step(&mut self, f: FormId, premises: [Thm; 2], binder: Tm) -> Result<Thm> {
        let c = self.plan.form(f).class;
        let class = self.classes.class(c);
        let values = self.plan.values(f);
        match class.rule {
            Rule::Refl | Rule::Assume => {
                let t = self.p.named(values[0]);
                self.infer(class.rule, &[t])
            }
            Rule::Beta => {
                // `(\v. b) v`, where v itself is the bound variable
                self.r.subst.start_with(self.p, self.classes.vars(c), values);
                let (l, _) = self.p.dest_eq(class.general).ok_or("BETA: no equation")?;
                let l = self.r.subst.apply(self.p, l);
                let (_, body, v) = dest_redex(self.p, l);
                let body = self.p.open(body, v);
                let body = self.p.named(body);
                let lam = self.p.abs(v, body);
                let redex = self.p.app(lam, v);
                self.infer(Rule::Beta, &[redex])
            }
            Rule::InstType => {
                let mut args = self.p.args(class.example).to_vec();
                args[0] = premises[0];
                self.infer(Rule::InstType, &args)
            }
            Rule::Abs => self.infer(Rule::Abs, &[binder, premises[0]]),
            rule => self.infer(rule, &premises),
        }
    }
}
