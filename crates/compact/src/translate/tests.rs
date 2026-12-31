//! Tests with small proofs made for the purpose.

use super::cost::{Context, Prices, Walk};
use super::emit::Writer;
use super::graph::{Graph, Step};
use super::scope::Scope;
use super::translate;
use super::ways::{Piece, Source, Ways};
use crate::goal::Mode;
use crate::order;
use crate::replay::replay;
use crate::rules::{beta_conv, conv, cut, sym, ModusPonens};
use inspect::util::Bits;
use inspect::{Proof, Result, Term, Thm, Tm, Ty};

struct Builder {
    p: Proof,
}

impl Builder {
    fn new() -> Builder {
        Builder { p: Proof::new() }
    }
    fn var(&mut self, name: &str, ty: Ty) -> Tm {
        let n = self.p.name(name);
        self.p.var(n, ty)
    }
    fn define(&mut self, name: &str, t: Tm) -> Thm {
        let c = self.var(name, self.p.type_of(t));
        let e = self.p.eq(c, t);
        self.p.define(e).unwrap()
    }
    fn left(&self, i: Thm) -> Tm {
        self.p.dest_eq(self.p.concl(i)).unwrap().0
    }
    fn right(&self, i: Thm) -> Tm {
        self.p.dest_eq(self.p.concl(i)).unwrap().1
    }

    /// A constant `imp` with [p] |- imp p q = q. It means \p q. q, which is
    /// enough for MP.
    fn modus_ponens(&mut self) -> ModusPonens {
        let b = self.p.bool_ty;
        let (x, y) = (self.var("p", b), self.var("q", b));
        let t = self.p.abs(y, y);
        let t = self.p.abs(x, t);
        let d = self.define("imp", t);
        // |- imp p q = q
        let (rx, ry) = (self.p.refl(x).unwrap(), self.p.refl(y).unwrap());
        let mut th = d;
        for r in [rx, ry] {
            th = self.p.mk_comb(th, r).unwrap();
            let redex = self.right(th);
            let last = beta_conv(&mut self.p, redex).unwrap();
            th = self.p.trans(th, last).unwrap();
        }
        // add the hypothesis p
        let a = self.p.assume(x).unwrap();
        let e = self.p.deduct(a, th).unwrap();
        let th = self.p.eq_mp(e, a).unwrap();
        ModusPonens::new(&self.p, th).unwrap()
    }
}

#[test]
fn theorem_names_follow_holtrace_rules() {
    let mut p = Proof::new();
    let n = p.name("x");
    let x = p.var(n, p.bool_ty);
    let th = p.refl(x).unwrap();
    for name in ["", "π", "line\nbreak", "name\x7f"] {
        assert!(translate(p.clone(), &[(th, name.to_string())]).is_err());
    }
    let name = " ~] ";
    let bytes = translate(p, &[(th, name.to_string())]).unwrap();
    assert_eq!(replay(&bytes).unwrap().named[0].1, name);
}

/// Translates and replays, and compares the named theorems as text.
fn round_trip(p: Proof, named: &[Thm]) -> Vec<u8> {
    let named: Vec<(Thm, String)> = named.iter().map(|&i| (i, format!("t{i}"))).collect();
    let show = |p: &Proof, v: &[(Thm, String)]| {
        let one = |i: Thm| {
            let hyps: Vec<String> = order::sorted(p, p.hyps_id(i)).iter().map(|&h| p.show(h, 1000)).collect();
            format!("[{}] |- {}", hyps.join("; "), p.show(p.concl(i), 1000))
        };
        v.iter().map(|(i, name)| (name.clone(), one(*i))).collect::<Vec<_>>()
    };
    let before = show(&p, &named);
    let file = translate(p, &named).unwrap();
    let r = replay(&file).unwrap_or_else(|e| panic!("{e}\n{}", String::from_utf8_lossy(&file)));
    assert_eq!(show(&r.proof, &r.named), before);
    file
}

#[test]
fn derived_rules_are_recognised() {
    let mut b = Builder::new();
    let mp = b.modus_ponens();
    let ty = b.p.bool_ty;
    let v: Vec<Tm> = ["x", "y", "z", "w"].iter().map(|s| b.var(s, ty)).collect();
    let mut assume_eq = |i: usize, j: usize| {
        let t = b.p.eq(v[i], v[j]);
        b.p.assume(t).unwrap()
    };
    let (xy, xz, zw) = (assume_eq(0, 1), assume_eq(0, 2), assume_eq(2, 3));
    let yx = sym(&mut b.p, xy).unwrap();
    let yw = conv(&mut b.p, xy, xz, zw).unwrap();
    let x = b.p.assume(v[0]).unwrap();
    let y = b.p.eq_mp(xy, x).unwrap();
    let cut_x = cut(&mut b.p, x, y).unwrap();
    let imp = mp.implication(&mut b.p, v[0], v[1]).unwrap();
    let imp = b.p.assume(imp).unwrap();
    let by_mp = mp.apply(&mut b.p, imp, x).unwrap();
    let id = b.p.abs(v[0], v[0]);
    let redex = b.p.app(id, v[1]);
    let beta = beta_conv(&mut b.p, redex).unwrap();

    let g = Graph::new(&b.p, &[yx, yw, cut_x, by_mp, beta]);
    let step = |i: Thm| (g.step[i as usize], g.premises(&b.p, i).to_vec());
    assert_eq!(g.mp.map(|m| m.thm), Some(mp.thm));
    assert_eq!(step(yx), (Step::Sym, vec![xy]));
    assert_eq!(step(yw), (Step::Conv, vec![xy, xz, zw]));
    assert_eq!(step(y), (Step::Plain, vec![xy, x]));
    // the cut proves the same as its second premise
    assert_eq!(g.first_same[cut_x as usize], y);
    assert_eq!(step(cut_x), (Step::Cut, vec![x, y]));
    assert_eq!(step(by_mp), (Step::Mp, vec![imp, x]));
    assert_eq!(step(beta), (Step::Beta, vec![]));
    round_trip(b.p, &[yx, yw, y, by_mp, beta]);
}

/// Sorts a chain of functions with the rules hi (hj x) = hj (hi x), i > j:
/// a proof as a rewriter makes it.
struct Sorter {
    b: Builder,
    functions: Vec<Tm>,
    rules: Vec<Vec<Thm>>,
    x: Tm,
}

impl Sorter {
    fn new(n: usize) -> Sorter {
        let mut b = Builder::new();
        let ty = b.p.bool_ty;
        let x = b.var("x", ty);
        // all are the identity
        let id = b.p.abs(x, x);
        let defs: Vec<Thm> = (0..n).map(|i| b.define(&format!("h{i}"), id)).collect();
        let functions: Vec<Tm> = defs.iter().map(|&d| b.left(d)).collect();
        let mut s = Sorter { b, functions, rules: vec![], x };
        for i in 0..n {
            let mut row = vec![];
            for j in 0..i {
                // hi (hj x) = x = hj (hi x)
                let left = s.chain(&[i, j], x);
                let right = s.chain(&[j, i], x);
                let l = s.evaluate(left, &defs).unwrap();
                let r = s.evaluate(right, &defs).unwrap();
                let r = sym(&mut s.b.p, r).unwrap();
                row.push(s.b.p.trans(l, r).unwrap());
            }
            s.rules.push(row);
        }
        s
    }
    fn chain(&mut self, v: &[usize], end: Tm) -> Tm {
        v.iter().rev().fold(end, |t, &i| self.b.p.app(self.functions[i], t))
    }
    /// |- t = x by the definitions
    fn evaluate(&mut self, t: Tm, defs: &[Thm]) -> Result<Thm> {
        let Term::App { fun, arg } = self.b.p.term(t) else { return self.b.p.refl(t) };
        let d = defs.iter().copied().find(|&d| self.b.left(d) == fun).unwrap();
        let inner = self.evaluate(arg, defs)?;
        let th = self.b.p.mk_comb(d, inner)?;
        let redex = self.b.right(th);
        let last = beta_conv(&mut self.b.p, redex)?;
        self.b.p.trans(th, last)
    }
    /// |- t = t', where one pass of a bubble sort leads from t to t'
    fn pass(&mut self, v: &mut [usize]) -> Result<Thm> {
        let t = self.chain(v, self.x);
        let [i, j, ..] = *v else { return self.b.p.refl(t) };
        if i > j {
            v.swap(0, 1);
            let rest = self.chain(&v[2..], self.x);
            let first = self.b.p.inst(self.rules[i][j], &[(self.x, rest)])?;
            let inner = self.pass(&mut v[1..])?;
            let f = self.b.p.refl(self.functions[j])?;
            let inner = self.b.p.mk_comb(f, inner)?;
            return self.b.p.trans(first, inner);
        }
        let inner = self.pass(&mut v[1..])?;
        let f = self.b.p.refl(self.functions[i])?;
        self.b.p.mk_comb(f, inner)
    }
}

#[test]
fn rules_are_found_by_their_goals() {
    let mut s = Sorter::new(5);
    let mut v: Vec<usize> = (0..60).map(|i| (i * i * 7 + i * 3) % 11 % 5).collect();
    let first = s.chain(&v, s.x);
    let mut th = s.b.p.refl(first).unwrap();
    while !v.is_sorted() {
        let next = s.pass(&mut v).unwrap();
        th = s.b.p.trans(th, next).unwrap();
    }
    assert_eq!(s.b.left(th), first);
    let file = round_trip(s.b.p, &[th]);
    let text = String::from_utf8(file).unwrap();
    let expressions = || text.lines().filter(|l| l.starts_with(['=', '!']));
    assert!(expressions().any(|l| l.contains(';')), "no rule in the table");
    assert!(expressions().any(|l| l.contains(',')), "no rule found by its goal");
    assert!(text.len() < 4000, "{} bytes for {} steps", text.len(), text.matches(',').count());
}

#[test]
fn theorems_with_antecedents_are_used_as_rules() {
    let mut b = Builder::new();
    let mp = b.modus_ponens();
    let ty = b.p.bool_ty;
    let v: Vec<Tm> = (0..12).map(|i| b.var(&format!("v{i}"), ty)).collect();
    // the rule [x = y] |- imp x (imp z y)
    let xy = b.p.eq(v[0], v[1]);
    let inner = mp.implication(&mut b.p, v[2], v[1]).unwrap();
    let rule = mp.implication(&mut b.p, v[0], inner).unwrap();
    let all = b.p.assume(rule).unwrap();
    let h = b.p.assume(xy).unwrap();
    let e = b.p.deduct(h, all).unwrap();
    let rule_xy = b.p.eq_mp(e, h).unwrap();
    // its instances, with proofs for the equation and both antecedents
    let mut named = vec![];
    for i in 3..12 {
        let (s, t, u) = (v[i], v[(i + 1) % 12], v[(i + 5) % 12]);
        let th = b.p.inst(rule_xy, &[(v[0], s), (v[1], t), (v[2], u)]).unwrap();
        let eq = b.p.eq(s, t);
        let same = b.p.refl(eq).unwrap();
        let eq = b.p.assume(eq).unwrap();
        let eq = b.p.eq_mp(same, eq).unwrap();
        let mut th = cut(&mut b.p, eq, th).unwrap();
        for a in [s, u] {
            let a = b.p.assume(a).unwrap();
            th = mp.apply(&mut b.p, th, a).unwrap();
        }
        named.push(th);
    }
    round_trip(b.p, &named);
}

#[test]
fn equal_hypotheses_of_an_instance_have_one_proof() {
    let mut b = Builder::new();
    let ty = b.p.bool_ty;
    let v: Vec<Tm> = ["x", "y", "z", "w", "s", "t"].iter().map(|s| b.var(s, ty)).collect();
    let mut assume_eq = |i: usize, j: usize| {
        let t = b.p.eq(v[i], v[j]);
        b.p.assume(t).unwrap()
    };
    let (xy, zw, ts) = (assume_eq(0, 1), assume_eq(2, 3), assume_eq(5, 4));
    // the rule [x = y; z = w] |- (x = y) = (z = w), where both become s = t
    let rule = b.p.deduct(xy, zw).unwrap();
    let th = b.p.inst(rule, &[(v[0], v[4]), (v[1], v[5]), (v[2], v[4]), (v[3], v[5])]).unwrap();
    let st = sym(&mut b.p, ts).unwrap();
    let th = cut(&mut b.p, st, th).unwrap();

    let mut source = Source::new(b.p.clone(), &[th]);
    let mut ways = Ways::default();
    source.ways(th, Mode::Any, &mut ways);
    let uses: Vec<&[Piece]> = ways.iter().filter(|w| w.iter().any(|x| matches!(x, Piece::Lemma(..)))).collect();
    let proofs = |w: &[Piece]| w.iter().filter(|x| matches!(x, Piece::Proof(i, _) if *i == st)).count();
    assert!(!uses.is_empty());
    assert!(uses.iter().all(|w| proofs(w) == 2), "{uses:?}");
    round_trip(b.p, &[th]);
}

/// PROVE_HYP a b can put the hypothesis that a proves in scope for b, or
/// write b first. In the second case b has to write the hypothesis itself.
#[test]
fn hypotheses_are_cheap_only_in_scope() {
    let mut b = Builder::new();
    let ty = b.p.bool_ty;
    let unary = b.p.fun_ty(ty, ty);
    let [f, x, y] = [("f", unary), ("x", ty), ("y", ty)].map(|(s, ty)| b.var(s, ty));
    let big = |b: &mut Builder, x: Tm| (0..30).fold(x, |t, _| b.p.app(f, t));
    let (l, r) = (big(&mut b, x), big(&mut b, y));
    // from l = r: f l = f r
    let eq = b.p.eq(l, r);
    let h = b.p.assume(eq).unwrap();
    let rf = b.p.refl(f).unwrap();
    let th = b.p.mk_comb(rf, h).unwrap();
    // l = r follows from r = l
    let back = b.p.eq(r, l);
    let back = b.p.assume(back).unwrap();
    let proof = sym(&mut b.p, back).unwrap();
    let all = cut(&mut b.p, proof, th).unwrap();

    let mut s = Source::new(b.p.clone(), &[all]);
    let mut prices = Prices::new(&s);
    prices.update(&mut s, None, None);
    let mut ways = Ways::default();
    s.ways(h, Mode::Any, &mut ways);
    let written = Bits::new(s.p.len() as usize);
    let cost = |inside, scope: Option<&Scope>| {
        let walk = scope.map(|scope| Walk { written: &written, scope });
        prices.cheapest(&s, &ways, Context { inside, walk }).0
    };
    let (cheap, dear) = (cost(true, None), cost(false, None));
    assert!(cheap + 5.0 < dear, "{cheap} in scope, {dear} otherwise");
    // the walk knows better
    let mut scope = Scope::default();
    assert_eq!(cost(true, Some(&scope)), dear);
    scope.open(&mut b.p, eq);
    scope.open(&mut b.p, l);
    assert_eq!(cost(false, Some(&scope)), cheap);

    s.ways(all, Mode::Any, &mut ways);
    let first = |w: &[Piece]| w.iter().find(|x| matches!(x, Piece::Proof(..) | Piece::Inside(..) | Piece::Outside(..))).copied();
    let children: Vec<_> = ways.iter().filter_map(first).collect();
    assert!(matches!(children[..], [Piece::Proof(i, _), Piece::Outside(j, _)] if (i, j) == (proof, th)), "{children:?}");
    round_trip(b.p, &[all]);
}

/// The lines of a file need not have the order of the proof, so the first
/// user of a theorem by number need not be the one that writes its proof.
#[test]
fn a_theorem_is_paid_for_where_it_is_written() {
    let mut b = Builder::new();
    let ty = b.p.bool_ty;
    let unary = b.p.fun_ty(ty, ty);
    let [f, x, y] = [("f", unary), ("x", ty), ("y", ty)].map(|(s, ty)| b.var(s, ty));
    let eq = b.p.eq(x, y);
    let rf = b.p.refl(f).unwrap();
    let start = b.p.assume(eq).unwrap();
    let shared = (0..30).fold(start, |th, _| b.p.mk_comb(rf, th).unwrap());
    let first = sym(&mut b.p, shared).unwrap();
    let second = b.p.mk_comb(rf, shared).unwrap();

    let mut s = Source::new(b.p, &[first, second]);
    let mut prices = Prices::new(&s);
    let cost = |s: &mut Source, prices: &Prices, i: Thm| {
        let mut ways = Ways::default();
        s.ways(i, Mode::Any, &mut ways);
        prices.cheapest(s, &ways, Context { inside: true, walk: None }).0
    };
    prices.update(&mut s, None, None);
    let (a, b) = (cost(&mut s, &prices, first), cost(&mut s, &prices, second));
    assert!(a > b + 30.0, "{a} for the first user, {b} for the second one");
    // the second one comes first
    let named = [second, first].map(|i| (i, format!("t{i}")));
    let draft = Writer::draft(&mut s, &prices, None, &named, None).unwrap().0;
    assert_eq!((s.graph.user[shared as usize], draft.writers[shared as usize]), (first, second));
    prices.update(&mut s, None, Some(&draft));
    let (a, b) = (cost(&mut s, &prices, first), cost(&mut s, &prices, second));
    assert!(b > a + 30.0, "{a} for the first user, {b} for the second one");
}
