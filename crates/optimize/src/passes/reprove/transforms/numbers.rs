//! Closed numbers, and terms in which they are evaluated.
//!
//! The index of a summand can be any function of the summation variable, such
//! as `2 * bitreverse7 j + 5 MOD 2`. Sums and products are evaluated here. For
//! other functions the old proof has equations like `bitreverse7 3 = 96`, if
//! it had to know their values.

use super::constants::{Constants, Rules};
use crate::passes::reprove::congruence::language::{app, binary, Language};
use crate::passes::reprove::numerals::Numerals;
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Result, Rule, Term, Thm, Tm, Ty, NO_HYPS};

pub struct Numbers {
    l: Language,
    c: Constants,
    /// closed terms and equations that give them a numeral, the oldest ones
    given: FastMap<Tm, (Tm, Thm)>,
    /// values of closed terms
    values: FastMap<Tm, Option<Tm>>,
    normal: FastMap<Tm, Equation>,
    /// `(f o g) x = f (g x)` for any types, and for the types of a constant
    apply: Thm,
    instances: FastMap<Tm, Composition>,
}

#[derive(Clone, Copy)]
struct Composition {
    thm: Thm,
    f: Tm,
    g: Tm,
    x: Tm,
}

impl Numbers {
    pub fn new(s: &Steps, l: &Language, c: &Constants, rules: &Rules) -> Numbers {
        let mut given = FastMap::default();
        for i in 0..s.old {
            if s.hyps_id(i) != NO_HYPS || s.rule(i) == Rule::Refl {
                continue;
            }
            let Some((a, b)) = s.dest_eq(s.concl(i)) else { continue };
            let of_interest = s.type_of(a) == c.num
                && l.digits.of_numeral(s, b).is_some()
                && !s.has_vars(a)
                && l.digits.of_numeral(s, a).is_none()
                && binary(s, c.plus, a).is_none()
                && binary(s, c.times, a).is_none();
            if of_interest {
                given.entry(a).or_insert((b, i));
            }
        }
        Numbers {
            l: *l,
            c: c.clone(),
            given,
            values: FastMap::default(),
            normal: FastMap::default(),
            apply: rules.get("O_APPLY"),
            instances: FastMap::default(),
        }
    }

    /// The numeral that a closed term of type num equals. This makes no
    /// inferences.
    pub fn value(&mut self, s: &mut Steps, t: Tm) -> Option<Tm> {
        if s.type_of(t) != self.c.num || s.has_vars(t) {
            return None;
        }
        if self.l.digits.of_numeral(s, t).is_some() {
            return Some(t);
        }
        if let Some(&v) = self.values.get(&t) {
            return v;
        }
        let v = self.new_value(s, t);
        self.values.insert(t, v);
        v
    }

    fn new_value(&mut self, s: &mut Steps, t: Tm) -> Option<Tm> {
        if let Some(&(v, _)) = self.given.get(&t) {
            return Some(v);
        }
        let digits = self.l.digits;
        for (op, sum) in [(self.c.plus, true), (self.c.times, false)] {
            if let Some((x, y)) = binary(s, op, t) {
                let (x, y) = (self.value(s, x)?, self.value(s, y)?);
                let (x, y) = (digits.small_value(s, x)?, digits.small_value(s, y)?);
                let v = if sum { x.checked_add(y)? } else { x.checked_mul(y)? };
                return (v >> 62 == 0).then(|| digits.numeral(s, v));
            }
        }
        let u = self.with_values(s, t)?;
        self.value(s, u)
    }

    /// `f x y` with the values of x and y, if that is another term.
    fn with_values(&mut self, s: &mut Steps, t: Tm) -> Option<Tm> {
        fn change(n: &mut Numbers, s: &mut Steps, t: Tm) -> Tm {
            let Some((f, x)) = app(s, t) else { return t };
            let x = n.value(s, x).unwrap_or(x);
            let f = change(n, s, f);
            s.app(f, x)
        }
        let u = change(self, s, t);
        (u != t).then_some(u)
    }

    /// `t = v` for the numeral v.
    fn evaluate(&mut self, s: &mut Steps, numerals: &mut Numerals, t: Tm) -> Result<Equation> {
        if self.l.digits.of_numeral(s, t).is_some() {
            return Ok(Equation::same(t));
        }
        if let Some(&(_, eq)) = self.given.get(&t) {
            return s.equation(eq);
        }
        for op in [self.c.plus, self.c.times] {
            if let Some((x, y)) = binary(s, op, t) {
                let (a, b) = (self.normal(s, numerals, x)?, self.normal(s, numerals, y)?);
                let e = s.binary(op, a, b)?;
                let v = if op == self.c.plus { numerals.sum(s, a.to, b.to)? } else { numerals.product(s, a.to, b.to)? };
                return s.trans(e, v);
            }
        }
        let e = self.arguments(s, numerals, t)?;
        if e.to == t {
            return Err("no value".into());
        }
        let v = self.normal(s, numerals, e.to)?;
        s.trans(e, v)
    }

    /// `f x y = f v w` for the values v and w of x and y.
    fn arguments(&mut self, s: &mut Steps, numerals: &mut Numerals, t: Tm) -> Result<Equation> {
        let Some((f, x)) = app(s, t) else { return Ok(Equation::same(t)) };
        let f = self.arguments(s, numerals, f)?;
        let x = if self.value(s, x).is_some() { self.normal(s, numerals, x)? } else { Equation::same(x) };
        combine(s, f, x)
    }

    /// `t = t'`, where t' has numerals for closed numbers and no applied
    /// compositions.
    pub fn normal(&mut self, s: &mut Steps, numerals: &mut Numerals, t: Tm) -> Result<Equation> {
        if let Some(&e) = self.normal.get(&t) {
            return Ok(e);
        }
        let e = if self.value(s, t).is_some() {
            self.evaluate(s, numerals, t)?
        } else if let Some(e) = self.apply(s, t)? {
            let rest = self.normal(s, numerals, e.to)?;
            s.trans(e, rest)?
        } else if let Some((f, x)) = app(s, t) {
            let (f, x) = (self.normal(s, numerals, f)?, self.normal(s, numerals, x)?);
            combine(s, f, x)?
        } else {
            Equation::same(t)
        };
        self.normal.insert(t, e);
        Ok(e)
    }

    /// `(f o g) x = f (g x)`.
    pub fn apply(&mut self, s: &mut Steps, t: Tm) -> Result<Option<Equation>> {
        let Some((o, f, g, x)) = self.c.dest_composed(s, t) else { return Ok(None) };
        let c = match self.instances.get(&o) {
            Some(&c) => c,
            None => {
                let shared = s.set_sharing(true);
                let c = self.instance(s, s.type_of(o));
                s.set_sharing(shared);
                *self.instances.entry(o).or_insert(c?)
            }
        };
        let th = s.use_rule(c.thm, &[(c.f, f), (c.g, g), (c.x, x)], &[])?;
        s.equation(th).map(Some)
    }

    fn instance(&self, s: &mut Steps, ty: Ty) -> Result<Composition> {
        const FORM: &str = "the law about compositions has another form";
        let split = |s: &Steps, th: Thm| {
            let (t, _) = s.dest_eq(s.concl(th)).ok_or(FORM)?;
            self.c.dest_composed(s, t).ok_or(FORM)
        };
        let (o, ..) = split(s, self.apply)?;
        let mut types = vec![];
        if !s.type_match(s.type_of(o), ty, &mut types) {
            return Err(FORM.into());
        }
        let args: Vec<u32> = std::iter::once(self.apply).chain(types.into_iter().flat_map(|(a, b)| [a, b])).collect();
        let thm = s.infer(Rule::InstType, &args)?;
        let (_, f, g, x) = split(s, thm)?;
        Ok(Composition { thm, f, g, x })
    }
}

/// From f = g and x = y: f x = g y.
pub fn combine(s: &mut Steps, f: Equation, x: Equation) -> Result<Equation> {
    let (from, to) = (s.app(f.from, x.from), s.app(f.to, x.to));
    if f.thm.is_none() && x.thm.is_none() {
        return Ok(Equation::same(from));
    }
    let f = match f.thm {
        Some(th) => th,
        None => s.refl(f.from)?,
    };
    let x = match x.thm {
        Some(th) => th,
        None => s.refl(x.from)?,
    };
    Ok(Equation { from, to, thm: Some(s.infer(Rule::Comb, &[f, x])?) })
}

/// `(\v. b) v = b`
pub fn beta(s: &mut Steps, f: Tm) -> Result<Equation> {
    let Term::Abs { var, .. } = s.term(f) else { return Err("not a function".into()) };
    let t = s.app(f, var);
    let th = s.infer(Rule::Beta, &[t])?;
    s.equation(th)
}
