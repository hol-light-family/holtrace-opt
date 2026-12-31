use super::laws::Laws;
use super::numerals::{Numerals, Op};
use super::steps::{Equation, Steps};
use super::{AnyTheory, Theory};
use crate::pass::Counts;
use inspect::util::FastMap;
use inspect::{Result, Term, Thm, Tm, NO_HYPS};
use std::collections::BTreeMap;

pub fn open(s: &mut Steps, laws: &Laws, _: &[Thm]) -> Result<Option<Box<dyn AnyTheory>>> {
    let sharing = s.set_sharing(true);
    let numerals = Numerals::new(laws, s);
    let nearby = Nearby::load(s, laws);
    s.set_sharing(sharing);
    Ok(numerals.ok().map(|n| {
        let n = n.with_sum_cache();
        let earlier = nearby.map(|plan| Earlier::new(s, &n, plan));
        Box::new(BareNumerals { n, closed: FastMap::default(), tried: [0; 5], proved: [0; 5], earlier, reused: 0 }) as Box<dyn AnyTheory>
    }))
}

struct BareNumerals {
    n: Numerals,
    closed: FastMap<Tm, bool>,
    tried: [u64; 5],
    proved: [u64; 5],
    earlier: Option<Earlier>,
    reused: u64,
}

#[derive(Clone, Copy)]
enum Operation {
    Add,
    AddSuc,
    Suc,
    Mul,
    Pow,
}
struct Goal {
    op: Operation,
    x: Tm,
    y: Tm,
}

#[derive(Clone, Copy)]
struct Nearby {
    op: Tm,
    law: Thm,
    vars: [Tm; 4],
}
impl Nearby {
    fn load(s: &mut Steps, laws: &Laws) -> Option<Self> {
        let law = laws.get(s, "num_pow_add").ok()?;
        let (_, r) = s.dest_eq(s.concl(law))?;
        let Term::App { fun, .. } = s.term(r) else {
            return None;
        };
        let Term::App { fun: op, arg: x } = s.term(fun) else {
            return None;
        };
        let ty = s.type_of(x);
        let vars = ["x", "m", "n", "p"].map(|n| {
            let a = s.name(n);
            s.var(a, ty)
        });
        Some(Nearby { op, law, vars })
    }
}
struct Earlier {
    plan: Nearby,
    by_base: FastMap<Tm, BTreeMap<u64, (Tm, Thm)>>,
}
fn small(n: &Numerals, s: &Steps, mut t: Tm) -> Option<u64> {
    let mut out = 0;
    for bit in 0..64 {
        if t == n.digits.zero {
            return Some(out);
        }
        let (d, r) = n.digits.split(s, t)?;
        out |= u64::from(d) << bit;
        t = r;
    }
    (t == n.digits.zero).then_some(out)
}
impl Earlier {
    fn new(s: &Steps, n: &Numerals, plan: Nearby) -> Self {
        let mut by_base = FastMap::<Tm, BTreeMap<u64, (Tm, Thm)>>::default();
        for i in 0..s.old {
            if s.hyps_id(i) != NO_HYPS {
                continue;
            }
            let Some((l, r)) = s.dest_eq(s.concl(i)) else {
                continue;
            };
            let Term::App { fun, arg: e } = s.term(l) else {
                continue;
            };
            let Term::App { fun, arg: x } = s.term(fun) else {
                continue;
            };
            if fun != plan.op || r != n.digits.zero && n.digits.split(s, r).is_none() {
                continue;
            }
            let Some(exp) = small(n, s, e) else {
                continue;
            };
            by_base.entry(x).or_default().entry(exp).or_insert((e, i));
        }
        Earlier { plan, by_base }
    }
    fn find(&self, s: &Steps, x: Tm, exp: u64) -> Option<((Tm, Thm), (Tm, Thm))> {
        let base = self.by_base.get(&x)?;
        for (&e, &left) in base.range(1..exp / 2 + 1) {
            if left.1 >= s.goal() {
                continue;
            }
            if let Some(&right) = base.get(&(exp - e)).filter(|&&(_, i)| i < s.goal()) {
                return Some((left, right));
            }
        }
        None
    }
}

impl BareNumerals {
    fn try_power(&mut self, s: &mut Steps, x: Tm, n: Tm) -> Result<Equation> {
        let e = small(&self.n, s, n);
        if let Some((plan, ((a, ta), (b, tb)))) = e.and_then(|e| self.earlier.as_ref().and_then(|m| Some((m.plan, m.find(s, x, e)?)))) {
            self.reused += 1;
            let power_a = s.equation(ta)?;
            let power_b = s.equation(tb)?;
            let sum = self.n.add(s, a, b)?;
            let [v_x, v_m, v_n, v_p] = plan.vars;
            let together = s.apply(plan.law, &[(v_x, Some(x)), (v_m, Some(a)), (v_n, Some(b)), (v_p, Some(n))], &[sum])?;
            let to_prod = s.sym(together)?;
            let prod = s.binary(self.n.mul, power_a, power_b)?;
            let z = self.n.multiply(s, power_a.to, power_b.to)?;
            return s.chain(&[to_prod, prod, z]);
        }
        Err("no pair of earlier powers".into())
    }

    fn digits(&mut self, s: &Steps, t: Tm) -> bool {
        if self.closed.contains_key(&t) {
            return self.closed[&t];
        }
        let mut path = vec![];
        let mut rest = t;
        while rest != self.n.digits.zero && !self.closed.contains_key(&rest) {
            let Some((_, next)) = self.n.digits.split(s, rest) else {
                self.closed.insert(rest, false);
                break;
            };
            path.push(rest);
            rest = next;
        }
        let is_digit = rest == self.n.digits.zero || self.closed[&rest];
        for id in path {
            self.closed.insert(id, is_digit);
        }
        is_digit
    }
}

impl Theory for BareNumerals {
    type Goal = Goal;
    const TRIED: &'static str = "bare numeral equations tried";
    const PROVED: &'static str = "bare numeral equations replaced";

    fn goal(&mut self, s: &mut Steps, i: Thm) -> Option<Goal> {
        let (l, r) = s.dest_eq(s.concl(i))?;
        if s.type_of(r) != self.n.ty || l == r {
            return None;
        }
        let Term::App { fun, arg } = s.term(l) else { return None };
        let zero = self.n.digits.zero;
        let (op, f, y) = if fun == self.n.suc {
            match s.term(arg) {
                Term::App { fun, arg } if matches!(s.term(fun), Term::App { fun: add, .. } if add == self.n.add) => {
                    (Some(Operation::AddSuc), fun, arg)
                }
                _ => return (self.digits(s, arg) && self.digits(s, r)).then_some(Goal { op: Operation::Suc, x: arg, y: zero }),
            }
        } else {
            (None, fun, arg)
        };
        let Term::App { fun, arg: x } = s.term(f) else { return None };
        let op = if fun == self.n.add {
            op.unwrap_or(Operation::Add)
        } else if fun == self.n.mul && op.is_none() {
            Operation::Mul
        } else if self.earlier.as_ref().is_some_and(|p| p.plan.op == fun) && op.is_none() {
            if !self.digits(s, y) || !self.digits(s, x) || !self.digits(s, r) {
                return None;
            }
            return Some(Goal { op: Operation::Pow, x, y });
        } else {
            return None;
        };
        (self.digits(s, x) && self.digits(s, y) && self.digits(s, r)).then_some(Goal { op, x, y })
    }

    fn prove(&mut self, s: &mut Steps, g: &Goal) -> Result<Thm> {
        self.tried[g.op as usize] += 1;
        let e = match g.op {
            Operation::Add => self.n.add(s, g.x, g.y)?,
            Operation::Suc => self.n.evaluate(s, Op::Suc, g.x, g.y)?,
            Operation::AddSuc => self.n.evaluate(s, Op::AddSuc, g.x, g.y)?,
            Operation::Mul => self.n.multiply(s, g.x, g.y)?,
            Operation::Pow => self.try_power(s, g.x, g.y)?,
        };
        self.proved[g.op as usize] += 1;
        e.thm.ok_or("no evaluation theorem".into())
    }

    fn report(&self, counts: &mut Counts) {
        counts.add_many("bare arithmetic evaluations", self.proved.iter().sum());
        counts.add_many("reused earlier powers", self.reused);
    }
}
