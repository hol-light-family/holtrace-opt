//! The constants that sums are written with, and the laws about them.

use crate::passes::reprove::congruence::language::{app, binary, Language};
use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::steps::Steps;
use inspect::util::FastMap;
use inspect::{Name, Proof, Result, Term, Terms, Thm, Tm, Ty};

/// Read from the statements of the laws.
#[derive(Clone)]
pub struct Constants {
    pub num: Ty,
    /// functions from num to int and to num
    pub int_fun: Ty,
    pub num_fun: Ty,
    /// `isum`
    pub sum: Tm,
    /// `..`
    pub range: Tm,
    /// `+` and `*` of the natural numbers
    pub plus: Tm,
    pub times: Tm,
    /// `o` for functions of the types above
    pub compose: Tm,
    pub compose_name: Name,
    /// the bound variable of the sums in the laws
    pub index: Tm,
}

impl Constants {
    pub fn new(laws: &Laws, s: &mut Steps, l: &Language) -> Result<Constants> {
        const FORM: &str = "a law about sums has another form";
        let split = |s: &Steps, t: Tm| app(s, t).ok_or(FORM);
        // (.. == isum (0..1) (\i. g i * ..)) (mod n)
        let t = laws.statement(s, "S_PAIR")?;
        let (_, t, _) = l.dest_congruence(s, t).ok_or(FORM)?;
        let (sum, range) = split(s, split(s, t)?.0)?;
        let (range, last) = split(s, range)?;
        let (range, _) = split(s, range)?;
        // (a == isum (0..k) (\i. (g o BIT0) i * ..)) (mod n) ==> ..
        let t = laws.statement(s, "S_NODE")?;
        let t = split(s, split(s, t)?.0)?.1;
        let (_, t, _) = l.dest_congruence(s, t).ok_or(FORM)?;
        let Term::Abs { var: index, body } = s.term(split(s, t)?.1) else { return Err(FORM.into()) };
        let (t, _) = binary(s, l.mul, body).ok_or(FORM)?;
        let (compose, _) = split(s, split(s, split(s, t)?.0)?.0)?;
        let Term::Const { name, .. } = s.term(compose) else { return Err(FORM.into()) };
        // x + y = e + f * j
        let t = laws.statement(s, "N_ADD")?;
        let (t, sum_of) = s.dest_eq(t).ok_or(FORM)?;
        let (plus, _) = split(s, split(s, t)?.0)?;
        let (times, _) = split(s, split(s, split(s, sum_of)?.1)?.0)?;
        let num = s.type_of(last);
        let (int_fun, num_fun) = (s.fun_ty(num, l.int), s.fun_ty(num, num));
        Ok(Constants { num, int_fun, num_fun, sum, range, plus, times, compose, compose_name: name, index })
    }

    /// `f o g` for a function g from num to num.
    pub fn compose(&self, k: &mut Proof, f: Tm, g: Tm) -> Tm {
        let t = k.app(self.compose, f);
        k.app(t, g)
    }

    /// Splits `(f o g) x` for functions of any types into the constant, f, g
    /// and x.
    pub fn dest_composed(&self, k: &Terms, t: Tm) -> Option<(Tm, Tm, Tm, Tm)> {
        let (t, x) = app(k, t)?;
        let (t, g) = app(k, t)?;
        let (o, f) = app(k, t)?;
        k.is_const(o, self.compose_name).then_some((o, f, g, x))
    }
}

const NAMES: &[&str] = &[
    "B_EQ_TRUE",
    "B_IMP_2",
    "O_APPLY",
    "D_NUMERAL",
    "D_ZERO",
    "N_VAR",
    "N_CONST",
    "N_ADD",
    "N_MUL",
    "N_LMUL",
    "W_POW",
    "W_MUL",
    "W_RMUL",
    "W_TERM",
    "W_RTERM",
    "S_TERMS",
    "S_SCALE",
    "S_PAIR",
    "S_NODE",
];

/// The laws by name.
#[derive(Clone)]
pub struct Rules(FastMap<&'static str, Thm>);

impl Rules {
    pub fn new(laws: &Laws, s: &mut Steps) -> Result<Rules> {
        NAMES.iter().map(|&n| Ok((n, laws.get(s, n)?))).collect::<Result<_>>().map(Rules)
    }

    pub fn get(&self, name: &str) -> Thm {
        self.0[name]
    }
}
