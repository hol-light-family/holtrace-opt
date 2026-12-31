//! Rules for the steps of [`step`], and terms for fields.
//!
//! A rule is about variables, for example
//! `word_rol (word_xor x y) 7 = word_xor (word_rol x 7) (word_rol y 7)`. It
//! is made once for each operator and field, from laws about any numbers of
//! bits. Its use costs one inference.

use super::language::{Language, Shape};
use super::literals::Known;
use super::normal::{step, Step, View};
use crate::passes::reprove::laws::Laws;
use crate::passes::reprove::numerals::Numerals;
use crate::passes::reprove::steps::{Equation, Steps};
use inspect::util::FastMap;
use inspect::{Name, Result, Rule, Term, Thm, Tm, Ty};

/// A step from a field of a term to fields of its parts.
#[derive(Clone, Copy)]
pub struct StepRule {
    thm: Thm,
    /// the variables for the parts
    vars: [Option<Tm>; 2],
}

pub struct Rules {
    /// The laws by the names that they have in `laws.ml`.
    laws: Laws,
    /// laws for types of particular sizes
    typed: FastMap<(&'static str, Vec<Ty>), Thm>,
    /// by a term with variables for its parts, the field of it, and whether
    /// the digits of literals matter
    steps: FastMap<(Tm, View, bool), Option<StepRule>>,
    /// `dimindex(:N) = n` by the type N
    sizes: FastMap<Ty, Thm>,
    types: FastMap<u32, Ty>,
    pub known: Known,
    pub numerals: Numerals,
    num: Ty,
    /// the name `word_add`
    add: Name,
}

impl Rules {
    pub fn new(s: &mut Steps, laws: Laws, numerals: Numerals) -> Rules {
        let num = numerals.ty;
        let (typed, steps, sizes, types, known) = Default::default();
        let add = s.name("word_add");
        Rules { laws, typed, steps, sizes, types, known, numerals, num, add }
    }

    // ---- terms ----

    fn number(&self, s: &mut Steps, n: u32) -> Tm {
        self.numerals.digits.numeral(s, n as u64)
    }

    /// `name x y`, where the constant gives a word like `x`.
    pub fn binary(&self, s: &mut Steps, name: &str, x: Tm, y: Tm) -> Result<Tm> {
        let op = self.operator(s, name, x, y)?;
        let f = s.app(op, x);
        Ok(s.app(f, y))
    }

    /// The constant of `name x y`, a word like `x`.
    pub fn operator(&self, s: &mut Steps, name: &str, x: Tm, y: Tm) -> Result<Tm> {
        let (a, b) = (s.type_of(x), s.type_of(y));
        let ty = s.fun_ty(b, a);
        let ty = s.fun_ty(a, ty);
        let name = s.name(name);
        s.constant(name, ty)
    }

    /// `word 0` of the type `ty`
    pub fn zero(&self, s: &mut Steps, ty: Ty) -> Result<Tm> {
        let ty = s.fun_ty(self.num, ty);
        let name = s.name("word");
        let (f, zero) = (s.constant(name, ty)?, self.number(s, 0));
        Ok(s.app(f, zero))
    }

    /// The type of words with this many bits.
    pub fn word_type(&mut self, s: &mut Steps, width: u32) -> Result<Ty> {
        if let Some(&ty) = self.types.get(&width) {
            return Ok(ty);
        }
        let mut ty = {
            let one = s.name("1");
            s.type_operator(one, &[])?
        };
        for i in (0..width.ilog2()).rev() {
            let digit = s.name(if width >> i & 1 == 1 { "tybit1" } else { "tybit0" });
            ty = s.type_operator(digit, &[ty])?;
        }
        let word = s.name("word");
        let ty = s.type_operator(word, &[ty])?;
        self.types.insert(width, ty);
        Ok(ty)
    }

    /// The field `v` as a term.
    pub fn field(&mut self, s: &mut Steps, l: &Language, t: Tm, v: View) -> Result<Tm> {
        let whole = l.width(s, t) == Some(v.width);
        let t = if whole { t } else { self.subword(s, t, v.start, v.width)? };
        if v.turn == 0 {
            return Ok(t);
        }
        let n = self.number(s, v.turn);
        self.binary(s, "word_rol", t, n)
    }

    fn subword(&mut self, s: &mut Steps, t: Tm, start: u32, width: u32) -> Result<Tm> {
        let pair = self.pair(s, start, width)?;
        let (from, range, to) = (s.type_of(t), s.type_of(pair), self.word_type(s, width)?);
        let ty = s.fun_ty(range, to);
        let ty = s.fun_ty(from, ty);
        let name = s.name("word_subword");
        let f = s.constant(name, ty)?;
        let f = s.app(f, t);
        Ok(s.app(f, pair))
    }

    pub fn pair(&mut self, s: &mut Steps, a: u32, b: u32) -> Result<Tm> {
        let name = s.name("prod");
        let ty = s.type_operator(name, &[self.num, self.num])?;
        let ty = s.fun_ty(self.num, ty);
        let ty = s.fun_ty(self.num, ty);
        let name = s.name(",");
        let f = s.constant(name, ty)?;
        let (a, b) = (self.number(s, a), self.number(s, b));
        let f = s.app(f, a);
        Ok(s.app(f, b))
    }

    // ---- laws ----

    /// A law for words of these types, given as the types N, K, M and P that
    /// it mentions.
    fn typed(&mut self, s: &mut Steps, name: &'static str, types: &[(&str, Ty)]) -> Result<Thm> {
        let key = (name, types.iter().map(|t| t.1).collect::<Vec<_>>());
        if let Some(&th) = self.typed.get(&key) {
            return Ok(th);
        }
        let sharing = s.set_sharing(true);
        let th = self.laws.get(s, name).and_then(|law| {
            let mut args = vec![law];
            for &(var, ty) in types {
                let var = s.name(var);
                args.extend([s.type_var(var), ty]);
            }
            s.infer(Rule::InstType, &args)
        });
        s.set_sharing(sharing);
        let th = th?;
        self.typed.insert(key, th);
        Ok(th)
    }

    /// Uses a law. The words and numbers are terms for the variables with these
    /// names.
    pub fn law(
        &mut self,
        s: &mut Steps,
        name: &'static str,
        types: &[(&str, Ty)],
        words: &[(&str, Tm)],
        numbers: &[(&str, u32)],
        premises: &[Thm],
    ) -> Result<Equation> {
        let th = self.typed(s, name, types)?;
        let mut pairs = vec![];
        for &(var, t) in words {
            let (var, ty) = (s.name(var), s.type_of(t));
            pairs.push((s.var(var, ty), t));
        }
        for &(var, n) in numbers {
            let var = s.name(var);
            pairs.push((s.var(var, self.num), self.number(s, n)));
        }
        let th = s.use_rule(th, &pairs, premises)?;
        s.equation(th)
    }

    /// `dimindex(:N) = n`
    pub fn size(&mut self, s: &mut Steps, ty: Ty) -> Result<Thm> {
        if let Some(&th) = self.sizes.get(&ty) {
            return Ok(th);
        }
        let (name, arg) = match s.ty(ty) {
            inspect::Type::App(name, args) => (s.name_str(name).to_owned(), args.first().copied()),
            inspect::Type::Var(_) => return Err("not the type of a number".into()),
        };
        let sharing = s.set_sharing(true);
        let th = match arg {
            None => self.law(s, "W_ONE", &[], &[], &[], &[])?.thm,
            Some(half) => {
                let of = self.size(s, half)?;
                let digits = s.equation(of)?.to;
                let digits = self.numerals.digits.of_numeral(s, digits).ok_or("not a numeral")?;
                let law = if name == "tybit0" { "W_BIT0" } else { "W_BIT1" };
                let law = self.typed(s, law, &[("N", half)])?;
                let n = s.name("n");
                let n = s.var(n, self.num);
                Some(s.use_rule(law, &[(n, digits)], &[of])?)
            }
        };
        s.set_sharing(sharing);
        let th = th.ok_or("no theorem")?;
        self.sizes.insert(ty, th);
        Ok(th)
    }

    /// `a + b = c`
    pub fn sum(&mut self, s: &mut Steps, a: u32, b: u32) -> Result<Thm> {
        let (a, b) = (self.number(s, a), self.number(s, b));
        self.numerals.sum(s, a, b)?.thm.ok_or_else(|| "no theorem".into())
    }

    fn product(&mut self, s: &mut Steps, a: u32, b: u32) -> Result<Thm> {
        let (a, b) = (self.number(s, a), self.number(s, b));
        self.numerals.product(s, a, b)?.thm.ok_or_else(|| "no theorem".into())
    }

    // ---- steps ----

    /// The field `v` of `t`, as an equation with what [`step`] says.
    pub fn step(&mut self, s: &mut Steps, l: &Language, t: Tm, v: View) -> Result<Equation> {
        let (pattern, parts) = self.pattern(s, l, t);
        let rule = match self.steps.get(&(pattern, v, l.literals)) {
            Some(&r) => r,
            None => {
                let sharing = s.set_sharing(true);
                let e = self.derive(s, l, pattern, v);
                s.set_sharing(sharing);
                let vars = [parts.first().map(|p| p.0), parts.get(1).map(|p| p.0)];
                let r = e?.thm.map(|thm| StepRule { thm, vars });
                self.steps.insert((pattern, v, l.literals), r);
                r
            }
        };
        let Some(rule) = rule else { return Ok(Equation::same(self.field(s, l, t, v)?)) };
        let pairs: Vec<(Tm, Tm)> = rule.vars.iter().flatten().zip(&parts).map(|(&var, p)| (var, p.1)).collect();
        let th = s.use_rule(rule.thm, &pairs, &[])?;
        s.equation(th)
    }

    /// `t` with variables for its parts, and which is for which.
    fn pattern(&self, s: &mut Steps, l: &Language, t: Tm) -> (Tm, Vec<(Tm, Tm)>) {
        let mut parts = vec![];
        let rotation = l.width(s, t).and_then(|n| l.rotation(s, l.shape(s, t), n)).is_some();
        let deep = rotation && matches!(l.shape(s, t), Shape::Or(..) | Shape::Xor(..));
        let t = replace(s, l, t, deep, &mut parts);
        (t, parts)
    }

    /// Proves the rule for the field `v` of `t`, whose parts are variables.
    fn derive(&mut self, s: &mut Steps, l: &Language, t: Tm, v: View) -> Result<Equation> {
        let n = l.index(s, t).ok_or("not a word")?;
        let (width, whole) = (v.width, l.width(s, t) == Some(v.width));
        let k = {
            let ty = self.word_type(s, width)?;
            word_index(s, ty)?
        };
        // without the turn
        let still = View { turn: 0, ..v };
        let (law_s, law_r, parts) = match step(s, l, t, v).map_err(|_| "a field from different places")? {
            Step::Xor(a, b) => ("S_XOR", "R_XOR", [Some(a), Some(b)]),
            Step::And(a, b) => ("S_AND", "R_AND", [Some(a), Some(b)]),
            Step::Or(a, b) => ("S_OR", "R_OR", [Some(a), Some(b)]),
            Step::Not(a) => ("S_NOT", "R_NOT", [Some(a), None]),
            Step::None => return Ok(Equation::same(self.field(s, l, t, v)?)),
            Step::Field(..) | Step::Zero | Step::Ones => {
                let e = self.source(s, l, t, still, k)?;
                return self.turn(s, l, e, v.turn, k);
            }
        };
        let words = |parts: [Option<Tm>; 2]| -> Vec<(&'static str, Tm)> {
            ["x", "y"].into_iter().zip(parts).filter_map(|(x, t)| Some((x, t?))).collect()
        };
        let e = if whole {
            Equation::same(t)
        } else {
            let (mut numbers, mut premises) = (vec![("p", v.start), ("k", width)], vec![]);
            if law_s == "S_NOT" {
                let (all, end) = (l.width(s, t).ok_or("not a word")?, v.end());
                premises = vec![self.size(s, n)?, self.size(s, k)?, self.sum(s, v.start, width)?, self.sum(s, end, all - end)?];
                numbers.extend([("n", all), ("e", end), ("d", all - end)]);
            }
            self.law(s, law_s, &[("N", n), ("K", k)], &words(parts), &numbers, &premises)?
        };
        if v.turn == 0 {
            return Ok(e);
        }
        let mut fields = parts;
        for p in fields.iter_mut().flatten() {
            *p = self.field(s, l, *p, still)?;
        }
        let e = self.rotate(s, e, v.turn)?;
        let r = self.law(s, law_r, &[("N", k)], &words(fields), &[("k", v.turn)], &[])?;
        s.trans(e, r)
    }

    /// From x = y: `word_rol x turn = word_rol y turn`.
    pub fn rotate(&mut self, s: &mut Steps, e: Equation, turn: u32) -> Result<Equation> {
        let turn = self.number(s, turn);
        let op = self.operator(s, "word_rol", e.from, turn)?;
        s.binary(op, e, Equation::same(turn))
    }

    /// Rotates both sides of an equation. Its right side may be rotated
    /// already, or have only zeros or ones.
    fn turn(&mut self, s: &mut Steps, l: &Language, e: Equation, turn: u32, n: Ty) -> Result<Equation> {
        if turn == 0 {
            return Ok(e);
        }
        let types = [("N", n)];
        let more = match l.shape(s, e.to) {
            Shape::Rol(x, j) => {
                let width = l.size(s, n).ok_or("not the type of a number")?;
                let (sum, first) = (j + turn, self.sum(s, j, turn)?);
                if sum < width {
                    Some(self.law(s, "R_ADD", &types, &[("x", x)], &[("j", j), ("k", turn), ("m", sum)], &[first])?)
                } else {
                    let m = sum - width;
                    let premises = [self.size(s, n)?, first, self.sum(s, width, m)?];
                    let r = self.law(
                        s,
                        "R_WRAP",
                        &types,
                        &[("x", x)],
                        &[("n", width), ("j", j), ("k", turn), ("e", sum), ("m", m)],
                        &premises,
                    )?;
                    if m == 0 {
                        let zero = self.law(s, "R_ZERO", &types, &[("x", x)], &[], &[])?;
                        Some(s.trans(r, zero)?)
                    } else {
                        Some(r)
                    }
                }
            }
            Shape::Literal(_) if l.is_zero(s, e.to) => Some(self.law(s, "R_NIL", &types, &[], &[("k", turn)], &[])?),
            Shape::Not(x) if l.is_zero(s, x) => Some(self.law(s, "R_ONES", &types, &[], &[("k", turn)], &[])?),
            _ => None,
        };
        let e = self.rotate(s, e, turn)?;
        match more {
            Some(r) => s.trans(e, r),
            None => Ok(e),
        }
    }

    /// The field `v`, which is not rotated, of a term whose operator moves
    /// bits; `k` is the type for its width.
    fn source(&mut self, s: &mut Steps, l: &Language, t: Tm, v: View, k: Ty) -> Result<Equation> {
        let n = l.index(s, t).ok_or("not a word")?;
        let width = l.width(s, t).ok_or("not a word")?;
        let (p, end) = (v.start, v.end());
        let whole = v.width == width;
        let shape = l.shape(s, t);
        if let Some((x, turn)) = l.rotation(s, shape, width) {
            let e = self.as_rotation(s, t, shape, x, turn, width, n)?;
            if whole {
                return Ok(e);
            }
            let e = self.within(s, e, v)?;
            if turn == 0 {
                return Ok(e);
            }
            let types = [("N", n), ("K", k)];
            let mut premises = vec![self.size(s, n)?, self.size(s, k)?, self.sum(s, p, v.width)?];
            let mut numbers = vec![("n", width), ("k", v.width), ("p", p), ("j", turn)];
            let r = if turn <= p {
                premises.extend([self.sum(s, p - turn, turn)?, self.sum(s, end, width - end)?]);
                numbers.extend([("s", p - turn), ("e", end), ("d", width - end)]);
                self.law(s, "S_ROL", &types, &[("x", x)], &numbers, &premises)?
            } else {
                let start = width + p - turn;
                premises.extend([
                    self.sum(s, start, turn)?,
                    self.sum(s, width, p)?,
                    self.sum(s, end, turn - end)?,
                    self.sum(s, turn, width - turn)?,
                ]);
                numbers.extend([("s", start), ("e", width + p), ("f", end), ("d", turn - end), ("c", width - turn)]);
                self.law(s, "S_ROL_BACK", &types, &[("x", x)], &numbers, &premises)?
            };
            return s.trans(e, r);
        }
        match shape {
            Shape::Subword(..) | Shape::Ushr(..) | Shape::Zx(_) => self.part(s, l, t, shape, v, k),
            Shape::Shl(..) | Shape::Twice(_) => {
                let (x, by, e) = match shape {
                    Shape::Shl(x, by) => (x, by, Equation::same(t)),
                    Shape::Twice(x) => (x, 1, self.law(s, "S_TWICE", &[("N", n)], &[("x", x)], &[], &[])?),
                    _ => return Err("not a shift".into()),
                };
                let e = self.within(s, e, v)?;
                let types = [("N", n), ("K", k)];
                let first = self.sum(s, p, v.width)?;
                let r = if end <= by {
                    let premises = [first, self.sum(s, end, by - end)?];
                    self.law(
                        s,
                        "Z_SHL",
                        &types,
                        &[("x", x)],
                        &[("p", p), ("k", v.width), ("j", by), ("e", end), ("d", by - end)],
                        &premises,
                    )?
                } else {
                    let premises = [self.size(s, n)?, self.sum(s, p - by, by)?, first, self.sum(s, end, width - end)?];
                    self.law(
                        s,
                        "S_SHL",
                        &types,
                        &[("x", x)],
                        &[("n", width), ("p", p), ("k", v.width), ("j", by), ("s", p - by), ("e", end), ("d", width - end)],
                        &premises,
                    )?
                };
                s.trans(e, r)
            }
            Shape::Join(high, low) => {
                let (nh, nl) = (l.index(s, high).ok_or("not a word")?, l.index(s, low).ok_or("not a word")?);
                let low_width = l.width(s, low).ok_or("not a word")?;
                let mut numbers = vec![("n", low_width), ("w", width), ("p", p), ("k", v.width), ("e", end), ("b", width - end)];
                let mut premises = vec![self.size(s, nl)?, self.size(s, n)?, self.sum(s, p, v.width)?, self.sum(s, end, width - end)?];
                if high == low && v.width == low_width && p > 0 && p < low_width {
                    let by = low_width - p;
                    premises.push(self.sum(s, p, by)?);
                    numbers.push(("j", by));
                    return self.law(s, "S_TURN", &[("N", nl), ("P", n)], &[("x", low)], &numbers, &premises);
                }
                if end <= low_width {
                    premises.push(self.sum(s, end, low_width - end)?);
                    numbers.push(("a", low_width - end));
                    let e =
                        self.law(s, "S_LOW", &[("N", nl), ("M", nh), ("P", n), ("K", k)], &[("x", low), ("y", high)], &numbers, &premises)?;
                    self.full(s, l, e)
                } else {
                    premises.push(self.sum(s, low_width, p - low_width)?);
                    numbers.push(("s", p - low_width));
                    let e = self.law(
                        s,
                        "S_HIGH",
                        &[("N", nl), ("M", nh), ("P", n), ("K", k)],
                        &[("x", high), ("y", low)],
                        &numbers,
                        &premises,
                    )?;
                    self.full(s, l, e)
                }
            }
            Shape::Duplicate(x) => {
                let (nx, m) = (l.index(s, x).ok_or("not a word")?, l.width(s, x).ok_or("not a word")?);
                let (copy, start) = (p / m, p % m);
                let stop = start + v.width;
                let premises = [
                    self.size(s, nx)?,
                    self.size(s, n)?,
                    self.product(s, copy, m)?,
                    self.sum(s, copy * m, start)?,
                    self.sum(s, start, v.width)?,
                    self.sum(s, stop, m - stop)?,
                    self.sum(s, p, v.width)?,
                    self.sum(s, end, width - end)?,
                ];
                let numbers = [
                    ("n", m),
                    ("w", width),
                    ("a", copy),
                    ("c", copy * m),
                    ("s", start),
                    ("p", p),
                    ("k", v.width),
                    ("e", stop),
                    ("b", m - stop),
                    ("f", end),
                    ("d", width - end),
                ];
                let e = self.law(s, "S_COPY", &[("N", nx), ("P", n), ("K", k)], &[("x", x)], &numbers, &premises)?;
                self.full(s, l, e)
            }
            Shape::Literal(_) if l.is_zero(s, t) && whole => Ok(Equation::same(t)),
            Shape::Literal(_) if l.is_zero(s, t) => self.law(s, "Z_NIL", &[("N", n), ("K", k)], &[], &[("p", p), ("k", v.width)], &[]),
            Shape::Literal(m) => self.literal(s, l, m, n, width, v, k),
            _ => Err("no rule for this operator".into()),
        }
    }

    /// `t = word_rol x turn`, or `t = x` if the turn is 0.
    #[allow(clippy::too_many_arguments)]
    fn as_rotation(&mut self, s: &mut Steps, t: Tm, shape: Shape, x: Tm, turn: u32, width: u32, n: Ty) -> Result<Equation> {
        let (types, words) = ([("N", n)], [("x", x)]);
        let (by, law) = match shape {
            Shape::Rol(_, by) => (by, "R_MOD"),
            Shape::Ror(_, by) => (by, "R_ROR_MOD"),
            _ => (0, ""),
        };
        if by >= width {
            let (times, less) = (by / width, by % width);
            let all = times * width;
            let premises = [self.size(s, n)?, self.product(s, times, width)?, self.sum(s, all, less)?];
            let numbers = [("n", width), ("a", times), ("e", all), ("m", less), ("k", by)];
            let e = self.law(s, law, &types, &words, &numbers, &premises)?;
            let shape = if law == "R_MOD" { Shape::Rol(x, less) } else { Shape::Ror(x, less) };
            let rest = self.as_rotation(s, e.to, shape, x, turn, width, n)?;
            return s.trans(e, rest);
        }
        match shape {
            Shape::Rol(..) if turn == 0 => self.law(s, "R_ZERO", &types, &words, &[], &[]),
            Shape::Rol(..) => Ok(Equation::same(t)),
            Shape::Ror(..) if turn == 0 => self.law(s, "R_ROR_ZERO", &types, &words, &[], &[]),
            Shape::Ror(_, by) => {
                let premises = [self.size(s, n)?, self.sum(s, by, turn)?];
                self.law(s, "R_ROR", &types, &words, &[("n", width), ("j", by), ("k", turn)], &premises)
            }
            Shape::Or(a, b) | Shape::Xor(a, b) => {
                // bring both shifts into the order of the law
                let (sum, shifts, swap) = match shape {
                    Shape::Or(..) => ("word_or", "R_OR_SHIFTS", "R_OR_SWAP"),
                    _ => ("word_xor", "R_XOR_SHIFTS", "R_XOR_SWAP"),
                };
                let op = self.operator(s, sum, a, b)?;
                let mut e = Equation::same(t);
                let (mut left, mut right) = (a, b);
                if let Term::App { fun, .. } = s.term(a) {
                    if matches!(s.term(fun), Term::App { fun: f, .. } if matches!(s.term(f), Term::Const { name, .. } if s.name_str(name) == "word_ushr"))
                    {
                        e = self.law(s, swap, &types, &[("x", a), ("y", b)], &[], &[])?;
                        (left, right) = (b, a);
                    }
                }
                if s.dest_binary(left, self.add).is_some() {
                    let shift = self.law(s, "S_TWICE", &types, &words, &[], &[])?;
                    let e2 = s.binary(op, shift, Equation::same(right))?;
                    e = s.trans(e, e2)?;
                }
                let premises = [self.size(s, n)?, self.sum(s, turn, width - turn)?];
                let r = self.law(s, shifts, &types, &words, &[("n", width), ("i", turn), ("j", width - turn)], &premises)?;
                s.trans(e, r)
            }
            _ => Err("no rule for this rotation".into()),
        }
    }

    /// From x = y: the same field of both.
    pub fn within(&mut self, s: &mut Steps, e: Equation, v: View) -> Result<Equation> {
        let pair = self.pair(s, v.start, v.width)?;
        let (from, to) = (self.subword(s, e.from, v.start, v.width)?, self.subword(s, e.to, v.start, v.width)?);
        let Term::App { fun, .. } = s.term(from) else { return Err("not a field".into()) };
        let Term::App { fun: op, .. } = s.term(fun) else { return Err("not a field".into()) };
        let r = s.binary(op, e, Equation::same(pair))?;
        debug_assert!(r.from == from && r.to == to);
        Ok(r)
    }

    /// From `t = word_subword x (0,n)`, for all bits of x: t = x.
    fn full(&mut self, s: &mut Steps, l: &Language, e: Equation) -> Result<Equation> {
        let Shape::Subword(x, 0, length) = l.shape(s, e.to) else { return Ok(e) };
        if l.width(s, x) != Some(length) || l.width(s, e.to) != Some(length) {
            return Ok(e);
        }
        let n = l.index(s, x).ok_or("not a word")?;
        let size = self.size(s, n)?;
        let r = self.law(s, "S_FULL", &[("N", n)], &[("x", x)], &[("n", length)], &[size])?;
        s.trans(e, r)
    }

    /// A field of a word that is a part of another one, with zeros above.
    fn part(&mut self, s: &mut Steps, l: &Language, t: Tm, shape: Shape, v: View, k: Ty) -> Result<Equation> {
        let m = l.index(s, t).ok_or("not a word")?;
        let width = l.width(s, t).ok_or("not a word")?;
        let size = self.size(s, m)?;
        let (x, q, length, e) = match shape {
            Shape::Subword(x, q, length) => (x, q, length, Equation::same(t)),
            Shape::Ushr(x, by) => (x, by, width, self.law(s, "S_USHR", &[("N", m)], &[("x", x)], &[("j", by), ("k", width)], &[size])?),
            Shape::Zx(x) => {
                let n = l.index(s, x).ok_or("not a word")?;
                (x, 0, width, self.law(s, "S_ZX", &[("N", n), ("K", m)], &[("x", x)], &[("k", width)], &[size])?)
            }
            _ => return Err("not a part".into()),
        };
        let n = l.index(s, x).ok_or("not a word")?;
        let (p, end) = (v.start, v.end());
        if v.width == width {
            // the whole word
            let e = if length > width {
                let premises = [size, self.sum(s, width, length - width)?];
                let r = self.law(
                    s,
                    "S_TRIM",
                    &[("N", n), ("K", m)],
                    &[("x", x)],
                    &[("q", q), ("k", width), ("l", length), ("d", length - width)],
                    &premises,
                )?;
                s.trans(e, r)?
            } else {
                e
            };
            return self.full(s, l, e);
        }
        let e = self.within(s, e, v)?;
        let types = [("N", n), ("M", m), ("K", k)];
        let words = [("x", x)];
        let r = if p >= length {
            let premises = [self.sum(s, length, p - length)?];
            self.law(s, "Z_SUB", &types, &words, &[("q", q), ("l", length), ("p", p), ("k", v.width), ("d", p - length)], &premises)?
        } else {
            let (start, all) = (q + p, l.width(s, x).ok_or("not a word")?);
            let first = self.sum(s, q, p)?;
            if start >= all {
                let premises = [self.size(s, n)?, first, self.sum(s, all, start - all)?];
                self.law(
                    s,
                    "Z_END",
                    &types,
                    &words,
                    &[("n", all), ("q", q), ("l", length), ("p", p), ("k", v.width), ("s", start), ("d", start - all)],
                    &premises,
                )?
            } else {
                let premises = [size, first, self.sum(s, p, v.width)?, self.sum(s, end, length - end)?, self.sum(s, end, width - end)?];
                let numbers = [
                    ("m", width),
                    ("q", q),
                    ("l", length),
                    ("p", p),
                    ("k", v.width),
                    ("s", start),
                    ("e", end),
                    ("a", length - end),
                    ("b", width - end),
                ];
                self.law(s, "S_SUB", &types, &words, &numbers, &premises)?
            }
        };
        let e = s.trans(e, r)?;
        self.full(s, l, e)
    }
}

/// The type N of `(N)word`.
fn word_index(s: &Steps, ty: Ty) -> Result<Ty> {
    match s.ty(ty) {
        inspect::Type::App(_, &[n]) => Ok(n),
        _ => Err("not a type of words".into()),
    }
}

/// Puts variables for the words to which the operator of `t` is applied, or,
/// if `deep`, for those one level below.
fn replace(s: &mut Steps, l: &Language, t: Tm, deep: bool, parts: &mut Vec<(Tm, Tm)>) -> Tm {
    let Term::App { fun, arg } = s.term(t) else { return t };
    let fun = replace(s, l, fun, deep, parts);
    let arg = if l.index(s, arg).is_none() {
        arg
    } else if deep {
        replace(s, l, arg, false, parts)
    } else if let Some(&(var, _)) = parts.iter().find(|p| p.1 == arg) {
        var
    } else {
        let name = s.name(["x", "y", "z"][parts.len().min(2)]);
        let ty = s.type_of(arg);
        let var = s.var(name, ty);
        parts.push((var, arg));
        var
    };
    s.app(fun, arg)
}
