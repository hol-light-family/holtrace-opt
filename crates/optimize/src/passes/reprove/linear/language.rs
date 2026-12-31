//! Formulas, split at their connectives, down to relations between numbers.

use crate::passes::reprove::congruence::language::{app, unary};
use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::steps::Steps;
use inspect::util::FastMap;
use inspect::{Result, Terms, Tm};

/// A formula or, if not `positive`, its negation. The theorem that belongs to
/// it says `t` or `~t`. A formula with the positive sign is no negation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Signed {
    pub t: Tm,
    pub positive: bool,
}

impl Signed {
    pub fn yes(t: Tm) -> Signed {
        Signed { t, positive: true }
    }
    pub fn no(t: Tm) -> Signed {
        Signed { t, positive: false }
    }
}

/// The relation of two numbers `left`, `right` of the same type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Atom {
    /// its place in the list of number types
    pub ring: usize,
    pub relation: Relation,
    pub left: Tm,
    pub right: Tm,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Relation {
    /// `left <= right`
    AtMost,
    /// `left < right`
    Less,
    Equal,
    Different,
}

/// A name of a law, see `laws.ml`.
pub type Law = &'static str;

/// What a signed formula says.
#[derive(Clone, Debug)]
pub enum View {
    True,
    False,
    /// The law gives the same formula in another form.
    Same(Law, Signed),
    /// Both formulas hold. Each comes with the law that gives it.
    Both([(Law, Signed); 2]),
    /// For each pair, one of the two formulas holds. The law gives it if the
    /// other one does not.
    Either(Vec<[(Law, Signed); 2]>),
    /// The law, if there is one, turns the formula into this relation.
    Atom(Option<Law>, Atom),
    Other,
}

/// The connectives, and the relations of the number types.
pub struct Language {
    not: Tm,
    and: Tm,
    or: Tm,
    imp: Tm,
    iff: Tm,
    pub truth: Tm,
    pub falsity: Tm,
    relations: Vec<Relations>,
    /// what the operators of all relations mean
    operators: FastMap<Tm, (usize, Operator)>,
}

/// The relations `<=` and `<` of a number type.
#[derive(Clone, Copy)]
pub struct Relations {
    pub at_most: Tm,
    pub less: Tm,
    /// x < y is x + 1 <= y
    pub whole: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Operator {
    AtMost,
    Less,
    AtLeast,
    Greater,
    Equal,
}

const FORM: &str = "a law about formulas has another form";

/// The operator of `op x y`.
fn operator(k: &Terms, t: Tm) -> Option<Tm> {
    app(k, app(k, t)?.0).map(|x| x.0)
}

impl Language {
    /// Reads the constants from the laws of the number types with the names
    /// `prefixes`.
    pub fn new(laws: &Laws, s: &mut Steps, prefixes: &[&str]) -> Result<Language> {
        let t = laws.statement(s, "B_NOT_NOT")?; // ~~p = p
        let not = s.dest_eq(t).and_then(|x| app(s, x.0)).ok_or(FORM)?.0;
        let t = laws.statement(s, "B_AND")?; // p /\ q
        let and = operator(s, t).ok_or(FORM)?;
        let t = laws.statement(s, "B_IMP")?; // (p /\ q <=> p) <=> (p ==> q)
        let iff = operator(s, t).ok_or(FORM)?;
        let imp = s.dest_eq(t).and_then(|x| operator(s, x.1)).ok_or(FORM)?;
        let falsity = laws.statement(s, "B_CLASH")?;
        let truth = laws.statement(s, "B_TRUE")?;
        let t = laws.statement(s, "B_OR")?; // p \/ q
        let or = operator(s, t).ok_or(FORM)?;
        let mut l = Language { not, and, or, imp, iff, truth, falsity, relations: vec![], operators: FastMap::default() };
        for (ring, prefix) in prefixes.iter().enumerate() {
            let mut relation = |name: &str, side: fn((Tm, Tm)) -> Tm| -> Result<Tm> {
                let t = laws.statement(s, &format!("{prefix}_{name}"))?;
                Ok(s.dest_eq(t).and_then(|x| operator(s, side(x))).ok_or(FORM)?)
            };
            let at_most = relation("NOT_LT", |x| x.1)?; // ~(x < y) <=> y <= x
            let less = relation("NOT_LE", |x| x.1)?; // ~(x <= y) <=> y < x

            // a proof can do without the others
            let at_least = relation("GE", |x| x.0).ok(); // x >= y <=> y <= x
            let greater = relation("GT", |x| x.0).ok(); // x > y <=> y < x
            let t = laws.statement(s, &format!("{prefix}_ANTI"))?; // x = y
            let equal = operator(s, t).ok_or(FORM)?;
            // x < y <=> x + 1 <= y, or a rule for x <= y
            let t = laws.statement(s, &format!("{prefix}_LT_LE"))?;
            let whole = s.dest_eq(t).is_some();
            l.relations.push(Relations { at_most, less, whole });
            let operators = [
                (Some(at_most), Operator::AtMost),
                (Some(less), Operator::Less),
                (at_least, Operator::AtLeast),
                (greater, Operator::Greater),
                (Some(equal), Operator::Equal),
            ];
            l.operators.extend(operators.into_iter().filter_map(|(t, op)| Some((t?, (ring, op)))));
        }
        Ok(l)
    }

    pub fn relations(&self, ring: usize) -> Relations {
        self.relations[ring]
    }

    /// `~t`.
    pub fn negation(&self, s: &mut Steps, t: Tm) -> Tm {
        s.app(self.not, t)
    }

    /// The formula of the theorem that belongs to a signed formula.
    pub fn formula(&self, s: &mut Steps, f: Signed) -> Tm {
        if f.positive {
            f.t
        } else {
            self.negation(s, f.t)
        }
    }

    /// The signed formula of a theorem.
    pub fn signed(&self, k: &Terms, t: Tm) -> Signed {
        unary(k, self.not, t).map_or(Signed::yes(t), Signed::no)
    }

    /// The negation, or of a negation what it negates.
    pub fn opposite(&self, k: &Terms, f: Signed) -> Signed {
        if f.positive {
            Signed::no(f.t)
        } else {
            self.signed(k, f.t)
        }
    }

    /// Splits the outermost connective or relation.
    pub fn view(&self, k: &Terms, f: Signed) -> View {
        let Signed { t, positive } = f;
        if t == self.truth || t == self.falsity {
            return if positive == (t == self.truth) { View::True } else { View::False };
        }
        if let Some(a) = unary(k, self.not, t) {
            return View::Same("B_NOT_NOT", self.signed(k, a));
        }
        let Some((op, l, r)) = app(k, t).and_then(|(f, r)| app(k, f).map(|(op, l)| (op, l, r))) else { return View::Other };
        let yes = |t| self.signed(k, t);
        let no = Signed::no;
        match (op, positive) {
            _ if op == self.and && positive => View::Both([("B_AND_1", yes(l)), ("B_AND_2", yes(r))]),
            _ if op == self.and => View::Either(vec![[("B_NOT_AND_1", no(l)), ("B_NOT_AND_2", no(r))]]),
            _ if op == self.or && positive => View::Either(vec![[("B_OR_1", yes(l)), ("B_OR_2", yes(r))]]),
            _ if op == self.or => View::Both([("B_NOT_OR_1", no(l)), ("B_NOT_OR_2", no(r))]),
            _ if op == self.imp && positive => View::Either(vec![[("B_IMP_1", no(l)), ("B_IMP_2", yes(r))]]),
            _ if op == self.imp => View::Both([("B_NOT_IMP_1", yes(l)), ("B_NOT_IMP_2", no(r))]),
            _ if op == self.iff && positive => {
                View::Either(vec![[("B_IFF_1", no(l)), ("B_IFF_2", yes(r))], [("B_IFF_3", yes(l)), ("B_IFF_4", no(r))]])
            }
            _ if op == self.iff => {
                View::Either(vec![[("B_NOT_IFF_1", yes(l)), ("B_NOT_IFF_2", yes(r))], [("B_NOT_IFF_3", no(l)), ("B_NOT_IFF_4", no(r))]])
            }
            _ => self.atom(op, l, r, positive),
        }
    }

    fn atom(&self, op: Tm, l: Tm, r: Tm, positive: bool) -> View {
        let Some(&(ring, op)) = self.operators.get(&op) else { return View::Other };
        let atom = |relation, left, right| Atom { ring, relation, left, right };
        let (law, atom) = match (op, positive) {
            (Operator::AtMost, true) => (None, atom(Relation::AtMost, l, r)),
            (Operator::Less, true) => (None, atom(Relation::Less, l, r)),
            (Operator::AtLeast, true) => (Some("GE"), atom(Relation::AtMost, r, l)),
            (Operator::Greater, true) => (Some("GT"), atom(Relation::Less, r, l)),
            (Operator::Equal, true) => (None, atom(Relation::Equal, l, r)),
            (Operator::AtMost, false) => (Some("NOT_LE"), atom(Relation::Less, r, l)),
            (Operator::Less, false) => (Some("NOT_LT"), atom(Relation::AtMost, r, l)),
            (Operator::AtLeast, false) => (Some("NOT_GE"), atom(Relation::Less, l, r)),
            (Operator::Greater, false) => (Some("NOT_GT"), atom(Relation::AtMost, l, r)),
            (Operator::Equal, false) => (None, atom(Relation::Different, l, r)),
        };
        View::Atom(law, atom)
    }

    /// `l < r` or `r < l`, for two different numbers.
    pub fn sides(&self, s: &mut Steps, a: Atom) -> [(Law, Signed); 2] {
        let less = self.relations[a.ring].less;
        let mut less = |l, r| {
            let t = s.app(less, l);
            Signed::yes(s.app(t, r))
        };
        [("NE_1", less(a.left, a.right)), ("NE_2", less(a.right, a.left))]
    }
}
