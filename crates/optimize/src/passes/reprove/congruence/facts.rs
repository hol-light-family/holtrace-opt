//! Congruences between literals.

use super::language::{binary, unary, Language, Reader};
use super::Tools;
use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::numerals::Numerals;
use crate::passes::reprove::steps::Steps;
use inspect::util::FastMap;
use inspect::{Result, Thm, Tm};

/// Subgroups with more elements than this are not tabulated.
const LARGEST_TABLE: usize = 4096;

/// The recorded laws that the theory uses, by name.
#[derive(Clone)]
pub struct Rules {
    pub thms: FastMap<&'static str, Thm>,
}

pub const NAMES: &[&str] = &[
    "C_REFL", "C_TRANS", "C_SYM", "C_ADD", "C_SCALE", "C_LEAF", "C_SUBST", "C_EQ", "C_VAR", "C_VAR1", "C_PROD", "C_REM", "E_COMM",
    "E_ASSOC", "E_NEG", "E_NEGM", "E_SUB", "A_COMM", "A_AC4", "A_ACL", "A_ACR", "A_BCL", "A_BCR", "L_MUL", "L_MUL0", "L_RED", "L_NEG",
    "L_NEGC", "P_ONE", "P_ADD", "P_MUL", "B_AND", "B_AND_1", "B_AND_2", "C_GIVEN", "C_REMC", "P_PER", "P_NUM", "P_ZERO", "P_COS", "P_LEFT",
    "C_COMM",
];

impl Rules {
    pub fn new(laws: &Laws, s: &mut Steps) -> Result<Rules> {
        let thms = NAMES.iter().map(|&n| Ok((n, laws.get(s, n)?))).collect::<Result<_>>()?;
        Ok(Rules { thms })
    }
    pub fn get(&self, name: &str) -> Thm {
        self.thms[name]
    }
}

/// Variables of the recorded laws.
#[derive(Clone)]
pub struct Names {
    int: FastMap<&'static str, Tm>,
    num: FastMap<&'static str, Tm>,
    bool: FastMap<&'static str, Tm>,
}

impl Names {
    pub fn new(s: &mut Steps, l: &Language, num: inspect::Ty) -> Names {
        let bool = s.bool_ty;
        let mut make = |ty, names: &[&'static str]| {
            names
                .iter()
                .map(|&n| {
                    let name = s.name(n);
                    (n, s.var(name, ty))
                })
                .collect()
        };
        Names {
            int: make(l.int, &["a", "b", "c", "d", "s", "x", "y", "z", "n", "g", "h"]),
            bool: make(bool, &["p", "q"]),
            num: make(num, &["a", "b", "c", "d", "e", "i", "j", "k", "m", "n", "p", "q", "r", "z", "g"]),
        }
    }
    pub fn int(&self, n: &str) -> Tm {
        self.int[n]
    }
    pub fn num(&self, n: &str) -> Tm {
        self.num[n]
    }
    pub fn bool(&self, n: &str) -> Tm {
        self.bool[n]
    }
}

/// Powers of one number modulo n, which contain most of the factors.
pub struct Table {
    /// the digits of the generator
    base: Tm,
    exponents: FastMap<u64, u64>,
    values: Vec<u64>,
    /// `g pow i == value`, made in this order
    thms: Vec<Thm>,
    /// P_ADD for one factor
    rows: FastMap<u64, Thm>,
    /// P_PER for the order of the group, and the same for natural numbers
    period: Option<[Thm; 2]>,
    /// the coset of a number outside of the group, and its exponent
    places: FastMap<u64, (usize, u64)>,
    cosets: Vec<Coset>,
}

/// The numbers `first * g pow i`, for i from 1 to the order of g.
struct Coset {
    first: u64,
    /// products with an element of the group so far
    products: usize,
    /// `first * g pow i == value`
    thms: FastMap<u64, Thm>,
    /// P_COS for one factor from the group, for both orders of the factors
    rows: FastMap<u64, [Thm; 2]>,
}

impl Table {
    /// The cyclic subgroup that contains most of the factors, or the powers of
    /// `base`. The theorems of the table are proved when they are needed.
    pub fn plan(r: &Reader, s: &mut Steps, factors: &[u64], base: Option<u64>) -> Option<Table> {
        let powers = |g: u64| {
            let mut v = vec![1 % r.n];
            let mut x = g;
            while x != v[0] {
                v.push(x);
                x = r.times(x, g);
                if v.len() > LARGEST_TABLE || x == 0 {
                    return None;
                }
            }
            Some(v)
        };
        let g = match base {
            Some(b) => b,
            None => Table::best_generator(factors, &powers)?,
        };
        let values = powers(g)?;
        let exponents = values.iter().enumerate().map(|(i, &v)| (v, i as u64)).collect();
        Some(Table {
            base: r.l.number(s, g),
            exponents,
            values,
            thms: vec![],
            rows: FastMap::default(),
            period: None,
            places: FastMap::default(),
            cosets: vec![],
        })
    }

    fn best_generator(factors: &[u64], powers: &dyn Fn(u64) -> Option<Vec<u64>>) -> Option<u64> {
        let mut best: Option<(usize, u64)> = None;
        let mut covered = inspect::util::FastMap::<u64, usize>::default();
        for &g in factors {
            if g < 2 || covered.contains_key(&g) {
                continue;
            }
            let Some(v) = powers(g) else { continue };
            let inside: std::collections::HashSet<u64> = v.iter().copied().collect();
            let count = factors.iter().filter(|x| inside.contains(x)).count();
            for x in v {
                covered.insert(x, count);
            }
            if best.is_none_or(|b| b.0 < count) {
                best = Some((count, g));
            }
        }
        let (count, g) = best?;
        if 2 * count < factors.len() {
            return None;
        }
        let group = powers(g)?;
        // the generator with the fewest digits 1 is the cheapest factor
        let order = group.len();
        (1..order).filter(|&i| gcd(i, order) == 1).map(|i| group[i]).min_by_key(|x| (x.count_ones(), *x))
    }
}

/// Products in a coset that are proved directly before it gets a table.
const FIRST_PRODUCTS: usize = 16;

pub struct Facts {
    pub rules: Rules,
    pub names: Names,
    pub numerals: Numerals,
    pub l: Language,
    pub n: u64,
    pub modulus: Tm,
    /// digits of n
    digits: Tm,
    products: FastMap<(u64, u64), Thm>,
    scalars: FastMap<Tm, Thm>,
    table: Option<Table>,
    /// products proved without the table
    pub direct: usize,
    pub by_table: usize,
}

impl Facts {
    /// For the modulus of `r`, with a plan for a table of powers.
    pub fn new(t: Tools, s: &mut Steps, r: &Reader, table: Option<Table>) -> Facts {
        let Tools { rules, names, numerals, l } = t;
        Facts {
            rules,
            names,
            numerals,
            l,
            n: r.n,
            modulus: r.modulus,
            digits: l.number(s, r.n),
            products: FastMap::default(),
            scalars: FastMap::default(),
            table,
            direct: 0,
            by_table: 0,
        }
    }

    fn times(&self, a: u64, b: u64) -> u64 {
        (a as u128 * b as u128 % self.n as u128) as u64
    }

    /// `n` replaced by the modulus, and the pairs given.
    pub fn law(&self, s: &mut Steps, name: &str, pairs: &[(&str, Tm)], premises: &[Thm]) -> Result<Thm> {
        let mut v: Vec<(Tm, Tm)> = pairs.iter().map(|&(x, t)| (self.names.int(x), t)).collect();
        if name.starts_with('C') {
            v.push((self.names.int("n"), self.modulus));
        }
        s.use_rule(self.rules.get(name), &v, premises)
    }

    /// `&a * &b == &c`, and c, for a and b below n.
    pub fn product(&mut self, s: &mut Steps, a: u64, b: u64) -> Result<(u64, Thm)> {
        let c = self.times(a, b);
        if let Some(&th) = self.products.get(&(a, b)) {
            return Ok((c, th));
        }
        let shared = s.set_sharing(true);
        let th = self.new_product(s, a, b);
        s.set_sharing(shared);
        self.products.insert((a, b), th.clone()?);
        Ok((c, th?))
    }

    fn new_product(&mut self, s: &mut Steps, a: u64, b: u64) -> Result<Thm> {
        if let Some(t) = &self.table {
            if self.direct >= t.values.len() / 8 {
                if let (Some(&i), Some(&j)) = (t.exponents.get(&a), t.exponents.get(&b)) {
                    if i > 0 && j > 0 {
                        self.by_table += 1;
                        return self.product_by_table(s, a, b, i, j);
                    }
                }
            }
        }
        for (x, y, swapped) in [(a, b, false), (b, a, true)] {
            if let Some((i, coset, j)) = self.place(x, y) {
                self.by_table += 1;
                return self.product_in_coset(s, (x, i), (y, coset, j), swapped);
            }
        }
        self.direct += 1;
        self.direct_product(s, a, b)
    }

    /// The exponent of a, and the coset of b and the exponent in it, if a is
    /// in the group, b is not, and its coset has a table.
    fn place(&mut self, a: u64, b: u64) -> Option<(u64, usize, u64)> {
        let t = self.table.as_mut()?;
        let i = *t.exponents.get(&a).filter(|&&i| i > 0)?;
        if t.exponents.contains_key(&b) {
            return None;
        }
        if !t.places.contains_key(&b) {
            for (i, &v) in t.values.iter().enumerate() {
                let i = if i == 0 { t.values.len() } else { i } as u64;
                t.places.insert((v as u128 * b as u128 % self.n as u128) as u64, (t.cosets.len(), i));
            }
            t.cosets.push(Coset { first: b, products: 0, thms: FastMap::default(), rows: FastMap::default() });
        }
        let &(coset, j) = t.places.get(&b)?;
        t.cosets[coset].products += 1;
        (t.cosets[coset].products > FIRST_PRODUCTS).then_some((i, coset, j))
    }

    /// `first * g pow i == value` in a coset.
    fn in_coset(&mut self, s: &mut Steps, coset: usize, i: u64) -> Result<Thm> {
        let t = self.table.as_ref().ok_or("no table")?;
        if let Some(&th) = t.cosets[coset].thms.get(&i) {
            return Ok(th);
        }
        let (first, u) = (t.cosets[coset].first, t.values[(i % t.values.len() as u64) as usize]);
        let p = self.power(s, i)?;
        let q = match self.products.get(&(first, u)) {
            Some(&th) => th,
            None => self.direct_product(s, first, u)?,
        };
        self.products.insert((first, u), q);
        let g = self.power_term(s, i);
        let (h, y, z) = (self.l.make_literal(s, first), self.l.make_literal(s, u), self.l.make_literal(s, self.times(first, u)));
        let pairs = [("b", g), ("y", y), ("h", h), ("z", z), ("n", self.modulus)].map(|(x, t)| (self.names.int(x), t));
        let th = s.use_rule(self.rules.get("P_LEFT"), &pairs, &[p, q])?;
        self.table.as_mut().ok_or("no table")?.cosets[coset].thms.insert(i, th);
        Ok(th)
    }

    /// `&g pow i`
    fn power_term(&self, s: &mut Steps, i: u64) -> Tm {
        let base = self.table.as_ref().map_or(0, |t| t.base);
        let g = s.app(self.l.digits.numeral, base);
        let g = s.app(self.l.of_num, g);
        let e = self.l.number(s, i);
        let e = s.app(self.l.digits.numeral, e);
        self.l.binary(s, self.l.pow, g, e)
    }

    /// `&a * &b == &c`, or `&b * &a == &c` if swapped, for a = g^i and b at
    /// the place j of a coset.
    fn product_in_coset(&mut self, s: &mut Steps, (a, i): (u64, u64), (b, coset, j): (u64, usize, u64), swapped: bool) -> Result<Thm> {
        let t = self.table.as_ref().ok_or("no table")?;
        let (first, base) = (t.cosets[coset].first, t.base);
        let row = match t.cosets[coset].rows.get(&a) {
            Some(&rows) => rows,
            None => {
                let p = self.power(s, i)?;
                let g = s.app(self.l.digits.numeral, base);
                let g = s.app(self.l.of_num, g);
                let (x, at, h) = (self.l.number(s, i), self.l.make_literal(s, a), self.l.make_literal(s, first));
                let n = |x: &str| self.names.int(x);
                let pairs = [(self.names.num("i"), x), (n("g"), g), (n("a"), at), (n("h"), h), (n("n"), self.modulus)];
                let th = s.use_rule(self.rules.get("P_COS"), &pairs, &[p])?;
                let (b, c) = (n("b"), n("c"));
                let back = [(n("x"), at), (n("y"), b), (n("z"), c), (n("n"), self.modulus)];
                let back = s.use_rule(self.rules.get("C_COMM"), &back, &[th])?;
                self.table.as_mut().ok_or("no table")?.cosets[coset].rows.insert(a, [th, back]);
                [th, back]
            }
        };
        let (q, r) = (self.in_coset(s, coset, j)?, self.in_coset(s, coset, i + j)?);
        let (x, y, z) = (self.l.number(s, i), self.l.number(s, j), self.l.number(s, i + j));
        let e = self.numerals.add(s, x, y)?.thm.ok_or("no theorem")?;
        let (bt, ct) = (self.l.make_literal(s, b), self.l.make_literal(s, self.times(a, b)));
        let pairs = [(self.names.num("j"), y), (self.names.num("k"), z), (self.names.int("b"), bt), (self.names.int("c"), ct)];
        s.use_rule(row[swapped as usize], &pairs, &[e, q, r])
    }

    /// By a * b = p, q * n = m and m + c = p.
    fn direct_product(&mut self, s: &mut Steps, a: u64, b: u64) -> Result<Thm> {
        let (x, y) = (self.l.number(s, a), self.l.number(s, b));
        // the factor with fewer digits 1 goes to the right
        let p = if a.count_ones() < b.count_ones() {
            let e = self.numerals.multiply(s, y, x)?;
            self.numerals.commute(s, e, x, y)?
        } else {
            self.numerals.multiply(s, x, y)?
        };
        let product = a as u128 * b as u128;
        let (q, c) = ((product / self.n as u128) as u64, (product % self.n as u128) as u64);
        let d = self.l.number(s, c);
        let v = |n: &str| self.names.num(n);
        let mut pairs = vec![(v("z"), x), (v("c"), y), (v("d"), d), (v("n"), self.digits)];
        if q == 0 {
            return s.use_rule(self.rules.get("L_MUL0"), &pairs, &[p.thm.ok_or("no theorem")?]);
        }
        let qt = self.l.number(s, q);
        let m = self.numerals.multiply(s, self.digits, qt)?;
        let m = self.numerals.commute(s, m, qt, self.digits)?;
        let e = self.numerals.add(s, m.to, d)?;
        pairs.extend([(v("q"), qt), (v("m"), m.to), (v("p"), p.to)]);
        let th = [p.thm, m.thm, e.thm].into_iter().collect::<Option<Vec<_>>>().ok_or("no theorem")?;
        s.use_rule(self.rules.get("L_MUL"), &pairs, &th)
    }

    /// `g pow i == value`.
    fn power(&mut self, s: &mut Steps, i: u64) -> Result<Thm> {
        let base = self.table.as_ref().ok_or("no table")?.base;
        let lit = |s: &mut Steps, l: &Language, t| {
            let t = s.app(l.digits.numeral, t);
            s.app(l.of_num, t)
        };
        let g = lit(s, &self.l, base);
        loop {
            let t = self.table.as_ref().ok_or("no table")?;
            let (len, order) = (t.thms.len() as u64, t.values.len() as u64);
            if i >= 1 && i <= len {
                return Ok(t.thms[i as usize - 1]);
            }
            let new = if len == 0 {
                s.use_rule(self.rules.get("P_ONE"), &[(self.names.int("x"), g), (self.names.int("n"), self.modulus)], &[])?
            } else {
                let (a, b) = (t.values[(len % order) as usize], t.values[1]);
                let (last, first) = (t.thms[len as usize - 1], t.thms[0]);
                let c = self.times(a, b);
                let step = match self.products.get(&(a, b)) {
                    Some(&th) => th,
                    None => self.direct_product(s, a, b)?,
                };
                self.products.insert((a, b), step);
                let (x, y, z) = (self.l.number(s, len), self.l.number(s, 1), self.l.number(s, len + 1));
                let e = self.numerals.add(s, x, y)?.thm.ok_or("no theorem")?;
                let mut lit = |n| self.l.make_literal(s, n);
                let (at, bt, ct) = (lit(a), lit(b), lit(c));
                let (num, int) = (|n: &str| self.names.num(n), |n: &str| self.names.int(n));
                let pairs = [
                    (num("i"), x),
                    (num("j"), y),
                    (num("k"), z),
                    (int("g"), g),
                    (int("a"), at),
                    (int("b"), bt),
                    (int("c"), ct),
                    (int("n"), self.modulus),
                ];
                s.use_rule(self.rules.get("P_MUL"), &pairs, &[e, last, first, step])?
            };
            self.table.as_mut().ok_or("no table")?.thms.push(new);
        }
    }

    /// `g pow e == c` for the base g of the table and any e.
    pub fn power_of_base(&mut self, s: &mut Steps, e: u64) -> Result<Thm> {
        let shared = s.set_sharing(true);
        let th = self.high_power(s, e, false);
        s.set_sharing(shared);
        th
    }

    /// `g pow e == c` for any e, or `&((g EXP e) MOD n) == c`.
    fn high_power(&mut self, s: &mut Steps, e: u64, natural: bool) -> Result<Thm> {
        let t = self.table.as_ref().ok_or("no table")?;
        let (order, base) = (t.values.len() as u64, t.base);
        let c = t.values[(e % order) as usize];
        // e = order * q + r
        let (q, r) = if e == 0 { (0, 0) } else { ((e - 1) / order, (e - 1) % order + 1) };
        let small = if e == 0 {
            let g = s.app(self.l.digits.numeral, base);
            let g = s.app(self.l.of_num, g);
            s.use_rule(self.rules.get("P_ZERO"), &[(self.names.int("x"), g), (self.names.int("n"), self.modulus)], &[])?
        } else {
            self.power(s, r)?
        };
        let ct = self.l.make_literal(s, c);
        let et = self.l.number(s, e);
        let (num, int) = (|f: &Facts, n: &str| f.names.num(n), |f: &Facts, n: &str| f.names.int(n));
        let numbers = [(num(self, "b"), base), (num(self, "n"), self.digits)];
        if q == 0 {
            if !natural {
                return Ok(small);
            }
            let pairs = [numbers[0], numbers[1], (num(self, "e"), et), (int(self, "c"), ct)];
            return s.use_rule(self.rules.get("P_NUM"), &pairs, &[small]);
        }
        let m = self.l.number(s, order);
        let period = match self.table.as_ref().and_then(|t| t.period) {
            Some(p) => p,
            None => {
                let one = self.power(s, order)?;
                let g = s.app(self.l.digits.numeral, base);
                let g = s.app(self.l.of_num, g);
                let pairs = [(num(self, "m"), m), (int(self, "g"), g), (int(self, "n"), self.modulus)];
                let a = s.use_rule(self.rules.get("P_PER"), &pairs, &[one])?;
                let b = s.use_rule(self.rules.get("P_NUM"), &numbers, &[a])?;
                self.table.as_mut().ok_or("no table")?.period = Some([a, b]);
                [a, b]
            }
        };
        let (qt, rt) = (self.l.number(s, q), self.l.number(s, r));
        // the factor with fewer digits 1 goes to the right
        let p = self.numerals.multiply(s, qt, m)?;
        let p = self.numerals.commute(s, p, m, qt)?;
        let a = self.numerals.add(s, p.to, rt)?;
        let pairs = [(num(self, "q"), qt), (num(self, "p"), p.to), (num(self, "r"), rt), (num(self, "e"), et), (int(self, "c"), ct)];
        let premises = [p.thm.ok_or("no theorem")?, a.thm.ok_or("no theorem")?, small];
        s.use_rule(period[natural as usize], &pairs, &premises)
    }

    /// `&a * t == &c` for a below n and a term t made of literals, and c.
    pub fn product_with(&mut self, s: &mut Steps, r: &mut Reader, named: &FastMap<Tm, (Tm, Thm)>, a: u64, t: Tm) -> Result<(u64, Thm)> {
        let b = r.scalar(s, named, t).ok_or("not a literal")?;
        let bt = self.l.make_literal(s, b);
        let (c, th) = self.product(s, a, b)?;
        if bt == t {
            return Ok((c, th));
        }
        let shared = s.set_sharing(true);
        let (at, ct) = (self.l.make_literal(s, a), self.l.make_literal(s, c));
        let e = self.scalar(s, r, named, t)?;
        let refl = self.law(s, "C_REFL", &[("x", at)], &[])?;
        let th = self.law(s, "C_PROD", &[("a", at), ("x", at), ("b", t), ("y", bt), ("z", ct)], &[refl, e, th]);
        s.set_sharing(shared);
        Ok((c, th?))
    }

    fn product_by_table(&mut self, s: &mut Steps, a: u64, b: u64, i: u64, j: u64) -> Result<Thm> {
        let (num, int) = (|f: &Facts, n: &str| f.names.num(n), |f: &Facts, n: &str| f.names.int(n));
        let row = match self.table.as_ref().and_then(|t| t.rows.get(&a)) {
            Some(&th) => th,
            None => {
                let p = self.power(s, i)?;
                let base = self.table.as_ref().ok_or("no table")?.base;
                let g = s.app(self.l.digits.numeral, base);
                let g = s.app(self.l.of_num, g);
                let (x, at) = (self.l.number(s, i), self.l.make_literal(s, a));
                let pairs = [(num(self, "i"), x), (int(self, "g"), g), (int(self, "a"), at), (int(self, "n"), self.modulus)];
                let th = s.use_rule(self.rules.get("P_ADD"), &pairs, &[p])?;
                self.table.as_mut().ok_or("no table")?.rows.insert(a, th);
                th
            }
        };
        let (q, r) = (self.power(s, j)?, self.power(s, i + j)?);
        let (x, y, z) = (self.l.number(s, i), self.l.number(s, j), self.l.number(s, i + j));
        let e = self.numerals.add(s, x, y)?.thm.ok_or("no theorem")?;
        let (bt, ct) = (self.l.make_literal(s, b), self.l.make_literal(s, self.times(a, b)));
        let pairs = [(num(self, "j"), y), (num(self, "k"), z), (int(self, "b"), bt), (int(self, "c"), ct)];
        s.use_rule(row, &pairs, &[e, q, r])
    }

    /// `t == &v` for a term made of literals with the value v.
    pub fn scalar(&mut self, s: &mut Steps, r: &mut Reader, named: &FastMap<Tm, (Tm, Thm)>, t: Tm) -> Result<Thm> {
        if let Some(&th) = self.scalars.get(&t) {
            return Ok(th);
        }
        let shared = s.set_sharing(true);
        let th = self.new_scalar(s, r, named, t);
        s.set_sharing(shared);
        self.scalars.insert(t, th.clone()?);
        th
    }

    fn new_scalar(&mut self, s: &mut Steps, r: &mut Reader, named: &FastMap<Tm, (Tm, Thm)>, t: Tm) -> Result<Thm> {
        let value = r.scalar(s, named, t).ok_or("not a literal")?;
        let v = self.l.make_literal(s, value);
        if t == v {
            return self.law(s, "C_REFL", &[("x", t)], &[]);
        }
        let num = |f: &Facts, n: &str| f.names.num(n);
        if let Some(x) = self.l.literal(s, t) {
            let (p, d, q) = (self.l.number(s, x), self.l.number(s, value), self.l.number(s, x / self.n));
            let m = self.numerals.multiply(s, self.digits, q)?;
            let m = self.numerals.commute(s, m, q, self.digits)?;
            let e = self.numerals.add(s, m.to, d)?;
            let pairs =
                [(num(self, "p"), p), (num(self, "d"), d), (num(self, "q"), q), (num(self, "m"), m.to), (num(self, "n"), self.digits)];
            return s.use_rule(self.rules.get("L_RED"), &pairs, &[m.thm.ok_or("no theorem")?, e.thm.ok_or("no theorem")?]);
        }
        if let Some(x) = unary(s, self.l.neg, t) {
            let w = r.scalar(s, named, x).ok_or("not a literal")?;
            if w == 0 {
                return Err("zero".into());
            }
            let (a, b) = (self.l.number(s, w), self.l.number(s, self.n - w));
            let e = self.numerals.add(s, a, b)?.thm.ok_or("no theorem")?;
            let pairs = [(num(self, "a"), a), (num(self, "b"), b), (num(self, "n"), self.digits)];
            let neg = s.use_rule(self.rules.get("L_NEG"), &pairs, &[e])?;
            let wt = self.l.make_literal(s, w);
            if x == wt {
                return Ok(neg);
            }
            let inner = self.scalar(s, r, named, x)?;
            let pairs =
                [(self.names.int("a"), x), (self.names.int("b"), wt), (self.names.int("c"), v), (self.names.int("n"), self.modulus)];
            return s.use_rule(self.rules.get("L_NEGC"), &pairs, &[inner, neg]);
        }
        if let Some((x, y)) = binary(s, self.l.mul, t) {
            let (a, b) = (r.scalar(s, named, x).ok_or("not a literal")?, r.scalar(s, named, y).ok_or("not a literal")?);
            let (_, p) = self.product(s, a, b)?;
            let (at, bt) = (self.l.make_literal(s, a), self.l.make_literal(s, b));
            if x == at && y == bt {
                return Ok(p);
            }
            let (e, f) = (self.scalar(s, r, named, x)?, self.scalar(s, r, named, y)?);
            return self.law(s, "C_PROD", &[("a", x), ("x", at), ("b", y), ("y", bt), ("z", v)], &[e, f, p]);
        }
        if let Some((_, e, natural)) = r.power(s, t).filter(|x| Some(x.0) == r.base) {
            return self.high_power(s, e, natural);
        }
        if let Some(x) = r.remainder(s, t) {
            if r.scalar(s, named, x).is_some() {
                let th = self.scalar(s, r, named, x)?;
                return self.law(s, "C_REMC", &[("x", x), ("c", v)], &[th]);
            }
        }
        let &(u, eq) = named.get(&t).ok_or("not a literal")?;
        let e = self.law(s, "C_EQ", &[("x", t), ("y", u)], &[eq])?;
        if u == v {
            return Ok(e);
        }
        let f = self.scalar(s, r, named, u)?;
        self.law(s, "C_TRANS", &[("x", t), ("y", u), ("z", v)], &[e, f])
    }
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}
