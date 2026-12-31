//! Names, types, terms and hypothesis sets, all hash-consed: equal values
//! have equal ids, so comparing two of them is comparing two integers.
//!
//! Terms exist in two forms in the same table. *Named* terms carry bound
//! variables with names (`Abs`), exactly as in HOL Light. *Nameless* terms
//! have de Bruijn indices (`Lam`, `Bound`). [`Terms::alpha`] maps a named
//! term to its nameless form, so two terms are alpha-equivalent if and only
//! if their `alpha` ids are equal. A term without abstractions is its own
//! nameless form.
//!
//! Every walk uses the sharing: its cost is bounded by the number of
//! distinct subterms, not by the size of the term as a tree. HOL Light and
//! other checkers do walk some terms as trees; [`Terms::tree_size`] tells
//! how large those are.

use crate::util::{chain, mix, FastMap, IdTable, Memo, RecentTable, Sparse, NONE};
use std::cell::RefCell;

pub type Name = u32;
pub type Ty = u32;
pub type Tm = u32;
/// Id of a set of nameless terms.
pub type Hyps = u32;

/// The empty hypothesis set.
pub const NO_HYPS: Hyps = 0;

/// One level of a term.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Term {
    Var {
        name: Name,
        ty: Ty,
    },
    Const {
        name: Name,
        ty: Ty,
    },
    App {
        fun: Tm,
        arg: Tm,
    },
    /// Named abstraction; `var` is a `Var`.
    Abs {
        var: Tm,
        body: Tm,
    },
    /// Nameless: the variable of the `index`-th binder outwards.
    Bound {
        index: u32,
        ty: Ty,
    },
    /// Nameless abstraction; `ty` is the type of its variable.
    Lam {
        ty: Ty,
        body: Tm,
    },
}

/// One level of a type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Type<'a> {
    Var(Name),
    App(Name, &'a [Ty]),
}

pub(crate) const VAR: u32 = 0;
pub(crate) const CONST: u32 = 1;
pub(crate) const APP: u32 = 2;
pub(crate) const ABS: u32 = 3;
pub(crate) const BOUND: u32 = 4;
pub(crate) const LAM: u32 = 5;

#[derive(Clone, Copy)]
pub(crate) struct TermNode {
    pub(crate) a: u32,
    pub(crate) b: u32,
    /// tag (3 bits), "contains Abs", "contains Lam or Bound", type (27 bits)
    pub(crate) tag_ty: u32,
    /// size as a tree, saturating
    pub(crate) size: u32,
    /// the number of its [`Filter`]
    pub(crate) filter: u32,
}

/// What occurs in a term. Large proofs have few different ones, so a term
/// only has the number of its filter.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Filter {
    /// Bloom filter of the variables, free or bound: if a bit is clear, no
    /// variable with this bit occurs
    vars: u64,
    /// Bloom filters of the variable names (low half) and of the type
    /// variables, with the same meaning
    marks: u64,
}

impl Filter {
    fn hash(self) -> u64 {
        chain(self.vars, self.marks)
    }
}

pub(crate) const HAS_ABS: u32 = 1 << 28;
pub(crate) const HAS_LAM: u32 = 1 << 27;

impl TermNode {
    #[inline]
    pub(crate) fn tag(self) -> u32 {
        self.tag_ty >> 29
    }
    #[inline]
    pub(crate) fn ty(self) -> Ty {
        self.tag_ty & (HAS_LAM - 1)
    }
    #[inline]
    fn hash(self) -> u64 {
        term_hash(self.tag(), self.a, self.b)
    }
}

#[derive(Clone, Copy)]
struct TypeNode {
    name: Name,
    /// number of arguments, NONE for a type variable
    arity: u32,
    off: u32,
    /// Bloom filter of the type variables
    vars: u32,
    /// The hash of the type as a term, for Bloom filters. It does not depend
    /// on ids, so that a term has the same filters in every proof.
    hash: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct HypsNode {
    pub(crate) off: usize,
    pub(crate) len: u32,
    /// sum of the element hashes
    pub(crate) hash: u64,
}

thread_local! {
    /// Visited marks of read-only walks.
    static SEEN: RefCell<Memo> = RefCell::default();
}

/// The table of names, types, terms and hypothesis sets.
///
/// Only a [`Proof`](crate::Proof) can create one, because the ids in a proof
/// mean something only together with its own table.
#[derive(Clone)]
pub struct Terms {
    names: Vec<Box<str>>,
    /// for Bloom filters, like `TypeNode::hash`
    name_hashes: Vec<u32>,
    name_ids: FastMap<Box<str>, Name>,

    types: Vec<TypeNode>,
    type_args: Vec<Ty>,
    type_ids: IdTable,

    pub(crate) terms: Vec<TermNode>,
    pub(crate) term_ids: RecentTable,
    /// each one once
    filters: Vec<Filter>,
    filter_ids: IdTable,
    /// nameless form of terms that contain an Abs
    pub(crate) alphas: Sparse,
    /// a named term for nameless ones that contain a Lam
    pub(crate) named: Sparse,

    pub(crate) hyps: Vec<HypsNode>,
    pub(crate) hyp_elems: Vec<Tm>,
    pub(crate) hyps_ids: IdTable,
    unions: Vec<[u32; 3]>,

    /// `=` at each type, NONE if not built yet
    eq_consts: Vec<Tm>,
    pub name_eq: Name,
    pub name_fun: Name,
    pub bool_ty: Ty,

    memo: Memo,
    /// substitutions of `subst` below binders, see `subst_under`
    layers: Vec<Vec<(Tm, Tm)>>,
}

const UNION_CACHE: usize = 1 << 16;

pub(crate) fn elem_hash(t: Tm) -> u64 {
    mix(t, 0x5bd1, 13)
}

pub(crate) fn term_hash(tag: u32, a: u32, b: u32) -> u64 {
    mix(a, b, tag + 11)
}

fn bit64(h: u64) -> u64 {
    1 << (h & 63)
}

impl Terms {
    pub(crate) fn new() -> Self {
        let mut t = Terms {
            names: vec![],
            name_hashes: vec![],
            name_ids: FastMap::default(),
            types: vec![],
            type_args: vec![],
            type_ids: IdTable::default(),
            terms: vec![],
            term_ids: RecentTable::default(),
            filters: vec![],
            filter_ids: IdTable::default(),
            alphas: Sparse::default(),
            named: Sparse::default(),
            hyps: vec![HypsNode { off: 0, len: 0, hash: 0 }],
            hyp_elems: vec![],
            hyps_ids: IdTable::default(),
            unions: vec![[0; 3]; UNION_CACHE],
            eq_consts: vec![],
            name_eq: 0,
            name_fun: 0,
            bool_ty: 0,
            memo: Memo::default(),
            layers: vec![],
        };
        t.name_eq = t.name("=");
        t.name_fun = t.name("fun");
        let b = t.name("bool");
        t.bool_ty = t.type_app(b, &[]);
        t
    }

    /// A table with the same names and types, and without terms.
    pub(crate) fn only_types(&self) -> Terms {
        let mut t = Terms::new();
        t.names.clone_from(&self.names);
        t.name_hashes.clone_from(&self.name_hashes);
        t.name_ids.clone_from(&self.name_ids);
        t.types.clone_from(&self.types);
        t.type_args.clone_from(&self.type_args);
        t.type_ids.clone_from(&self.type_ids);
        (t.name_eq, t.name_fun, t.bool_ty) = (self.name_eq, self.name_fun, self.bool_ty);
        t
    }

    // ---- names ----

    pub fn name(&mut self, s: &str) -> Name {
        if let Some(&n) = self.name_ids.get(s) {
            return n;
        }
        let n = self.names.len() as Name;
        self.names.push(s.into());
        self.name_hashes.push(s.bytes().fold(s.len() as u64, |h, b| chain(h, b as u64)) as u32);
        self.name_ids.insert(s.into(), n);
        n
    }

    /// The name if it was used before.
    pub fn find_name(&self, s: &str) -> Option<Name> {
        self.name_ids.get(s).copied()
    }

    pub fn name_str(&self, n: Name) -> &str {
        &self.names[n as usize]
    }

    pub fn name_count(&self) -> usize {
        self.names.len()
    }

    // ---- types ----

    pub fn type_count(&self) -> usize {
        self.types.len()
    }

    #[inline]
    pub fn ty(&self, y: Ty) -> Type<'_> {
        let n = self.types[y as usize];
        if n.arity == NONE {
            Type::Var(n.name)
        } else {
            Type::App(n.name, &self.type_args[n.off as usize..(n.off + n.arity) as usize])
        }
    }

    pub fn type_var(&mut self, name: Name) -> Ty {
        self.intern_type(name, NONE, &[])
    }

    /// The type operator `name` applied to `args`; the caller has checked
    /// that it exists and has this arity.
    pub(crate) fn type_app(&mut self, name: Name, args: &[Ty]) -> Ty {
        self.intern_type(name, args.len() as u32, args)
    }

    pub fn fun_ty(&mut self, dom: Ty, cod: Ty) -> Ty {
        self.intern_type(self.name_fun, 2, &[dom, cod])
    }

    fn intern_type(&mut self, name: Name, arity: u32, args: &[Ty]) -> Ty {
        let h = args.iter().fold(mix(name, arity, 1), |h, &a| mix(h as u32, a, (h >> 32) as u32));
        let found = self.type_ids.find(h, |i| {
            let n = self.types[i as usize];
            n.name == name && n.arity == arity && self.type_args[n.off as usize..][..args.len()] == *args
        });
        if let Some(i) = found {
            return i;
        }
        let id = self.types.len() as Ty;
        assert!(id < HAS_LAM && self.type_args.len() < NONE as usize, "too many types");
        let start = mix(self.name_hashes[name as usize], arity, 1);
        let hash = args.iter().fold(start, |h, &a| chain(h, self.types[a as usize].hash as u64)) as u32;
        let vars = match arity {
            NONE => 1 << (hash & 31),
            _ => args.iter().fold(0, |v, &a| v | self.types[a as usize].vars),
        };
        self.types.push(TypeNode { name, arity, off: self.type_args.len() as u32, vars, hash });
        self.type_args.extend_from_slice(args);
        self.type_ids.insert(h, id);
        id
    }

    pub fn dest_fun(&self, y: Ty) -> Option<(Ty, Ty)> {
        match self.ty(y) {
            Type::App(n, &[d, r]) if n == self.name_fun => Some((d, r)),
            _ => None,
        }
    }

    pub fn is_type_var(&self, y: Ty) -> bool {
        self.types[y as usize].arity == NONE
    }

    /// Replaces type variables; `th` lists pairs (type variable, type).
    pub fn type_subst(&mut self, th: &[(Ty, Ty)], y: Ty) -> Ty {
        let bloom = self.type_bloom(th);
        self.type_subst_in(th, bloom, y)
    }

    fn type_bloom(&self, th: &[(Ty, Ty)]) -> u32 {
        th.iter().fold(0, |b, p| b | self.types[p.0 as usize].vars)
    }

    fn type_subst_in(&mut self, th: &[(Ty, Ty)], bloom: u32, y: Ty) -> Ty {
        let n = self.types[y as usize];
        if n.vars & bloom == 0 {
            return y;
        }
        if n.arity == NONE {
            return th.iter().find(|p| p.0 == y).map_or(y, |p| p.1);
        }
        let mut args = self.type_args[n.off as usize..(n.off + n.arity) as usize].to_vec();
        let mut changed = false;
        for a in &mut args {
            let b = self.type_subst_in(th, bloom, *a);
            changed |= b != *a;
            *a = b;
        }
        if changed {
            self.type_app(n.name, &args)
        } else {
            y
        }
    }

    /// Adds the type variables of `y` to `out`, each once.
    pub fn type_vars(&self, y: Ty, out: &mut Vec<Ty>) {
        match self.ty(y) {
            Type::Var(_) => {
                if !out.contains(&y) {
                    out.push(y)
                }
            }
            Type::App(_, args) => args.iter().for_each(|&a| self.type_vars(a, out)),
        }
    }

    /// Extends `th` so that it maps the type `pattern` to `y`.
    pub fn type_match(&self, pattern: Ty, y: Ty, th: &mut Vec<(Ty, Ty)>) -> bool {
        match (self.ty(pattern), self.ty(y)) {
            (Type::Var(_), _) => match th.iter().find(|p| p.0 == pattern) {
                Some(p) => p.1 == y,
                None => {
                    th.push((pattern, y));
                    true
                }
            },
            (Type::App(m, a), Type::App(n, b)) => m == n && a.len() == b.len() && a.iter().zip(b).all(|(&p, &t)| self.type_match(p, t, th)),
            _ => false,
        }
    }

    // ---- terms ----

    pub fn term_count(&self) -> usize {
        self.terms.len()
    }

    #[inline]
    pub fn term(&self, t: Tm) -> Term {
        let n = self.terms[t as usize];
        match n.tag() {
            VAR => Term::Var { name: n.a, ty: n.b },
            CONST => Term::Const { name: n.a, ty: n.b },
            APP => Term::App { fun: n.a, arg: n.b },
            ABS => Term::Abs { var: n.a, body: n.b },
            BOUND => Term::Bound { index: n.a, ty: n.b },
            _ => Term::Lam { ty: n.a, body: n.b },
        }
    }

    #[inline]
    pub fn type_of(&self, t: Tm) -> Ty {
        self.terms[t as usize].ty()
    }

    /// Size of the term as a tree, at most `u32::MAX`.
    #[inline]
    pub fn tree_size(&self, t: Tm) -> u32 {
        self.terms[t as usize].size
    }

    #[inline]
    pub fn is_var(&self, t: Tm) -> bool {
        self.terms[t as usize].tag() == VAR
    }

    /// Is `t` the constant `name`, at any type?
    #[inline]
    pub fn is_const(&self, t: Tm, name: Name) -> bool {
        let n = self.terms[t as usize];
        n.tag() == CONST && n.a == name
    }

    /// Splits `op l r` for a constant `op`.
    #[inline]
    pub fn dest_binary(&self, t: Tm, op: Name) -> Option<(Tm, Tm)> {
        let Term::App { fun, arg: r } = self.term(t) else { return None };
        let Term::App { fun: c, arg: l } = self.term(fun) else { return None };
        self.is_const(c, op).then_some((l, r))
    }

    /// Splits `op x` for a constant `op`.
    #[inline]
    pub fn dest_unary(&self, t: Tm, op: Name) -> Option<Tm> {
        let Term::App { fun, arg } = self.term(t) else { return None };
        self.is_const(fun, op).then_some(arg)
    }

    #[inline]
    pub fn dest_eq(&self, t: Tm) -> Option<(Tm, Tm)> {
        self.dest_binary(t, self.name_eq)
    }

    fn intern(&mut self, tag: u32, a: u32, b: u32, ty: Ty) -> Tm {
        let h = term_hash(tag, a, b);
        // the younger one of the terms in it
        let part = match tag {
            APP | ABS => a.max(b),
            LAM => b,
            _ => 0,
        };
        let found = self.term_ids.find(h, self.terms.len() as u32, part, |i| {
            let n = self.terms[i as usize];
            n.a == a && n.b == b && n.tag() == tag
        });
        if let Some(i) = found {
            return i;
        }
        let id = self.terms.len() as Tm;
        assert!(id < NONE, "too many terms");
        let ty_mark = |y: Ty| (self.types[y as usize].vars as u64) << 32;
        let (filter, form, size);
        match tag {
            VAR => {
                let name = self.name_hashes[a as usize];
                let vars = bit64(mix(name, self.types[b as usize].hash, 5));
                filter = self.filter(Filter { vars, marks: ty_mark(b) | 1 << (name & 31) });
                (form, size) = (0, 1);
            }
            CONST | BOUND => {
                filter = self.filter(Filter { vars: 0, marks: ty_mark(b) });
                (form, size) = (if tag == BOUND { HAS_LAM } else { 0 }, 1);
            }
            APP | ABS => {
                let (x, y) = (self.terms[a as usize], self.terms[b as usize]);
                filter = self.union(x.filter, y.filter);
                let below = (x.tag_ty | y.tag_ty) & (HAS_ABS | HAS_LAM);
                form = if tag == ABS { below | HAS_ABS } else { below };
                size = x.size.saturating_add(y.size).saturating_add(1);
            }
            _ => {
                let y = self.terms[b as usize];
                let Filter { vars, marks } = self.filters[y.filter as usize];
                filter = self.filter(Filter { vars, marks: marks | ty_mark(a) });
                form = y.tag_ty & HAS_ABS | HAS_LAM;
                size = y.size.saturating_add(2);
            }
        }
        self.terms.push(TermNode { a, b, tag_ty: tag << 29 | form | ty, size, filter });
        let nodes = &self.terms;
        self.term_ids.insert(h, id, |t| nodes[t as usize].hash());
        id
    }

    fn filter(&mut self, f: Filter) -> u32 {
        if let Some(i) = self.filter_ids.find(f.hash(), |i| self.filters[i as usize] == f) {
            return i;
        }
        let id = self.filters.len() as u32;
        self.filters.push(f);
        self.filter_ids.insert(f.hash(), id);
        id
    }

    /// The filter of what occurs in `x` or `y`.
    #[inline]
    fn union(&mut self, x: u32, y: u32) -> u32 {
        if x == y {
            return x;
        }
        let (a, b) = (self.filters[x as usize], self.filters[y as usize]);
        let both = Filter { vars: a.vars | b.vars, marks: a.marks | b.marks };
        if both == a {
            x
        } else if both == b {
            y
        } else {
            self.filter(both)
        }
    }

    #[inline]
    fn vars(&self, t: Tm) -> u64 {
        self.filters[self.terms[t as usize].filter as usize].vars
    }

    #[inline]
    fn marks(&self, t: Tm) -> u64 {
        self.filters[self.terms[t as usize].filter as usize].marks
    }

    /// The number of the filter `i` of `from` in this table.
    pub(crate) fn filter_from(&mut self, from: &Terms, i: u32) -> u32 {
        self.filter(from.filters[i as usize])
    }

    pub(crate) fn filter_count(&self) -> usize {
        self.filters.len()
    }

    /// Drops the hash table of the terms, a third of the memory for them.
    /// Until [`Terms::wake`], a function that makes a term panics, so there
    /// can never be two ids for one term. Reading needs no table.
    pub(crate) fn sleep(&mut self) {
        self.term_ids = RecentTable::missing();
    }

    /// Builds the hash table again if it is missing.
    pub(crate) fn wake(&mut self, threads: usize) {
        if self.term_ids.is_missing() {
            let nodes = &self.terms;
            self.term_ids = RecentTable::with_ids(nodes.len(), threads, |t| nodes[t as usize].hash());
        }
    }

    pub(crate) fn start_helper(&mut self) {
        self.term_ids.start_helper();
    }
    pub(crate) fn stop_helper(&mut self) {
        self.term_ids.stop_helper();
    }

    pub fn var(&mut self, name: Name, ty: Ty) -> Tm {
        self.intern(VAR, name, ty, ty)
    }

    /// A constant. Whether the type is an instance of the declared one is
    /// checked by the caller, see [`Proof::constant`](crate::Proof::constant).
    pub(crate) fn constant_at(&mut self, name: Name, ty: Ty) -> Tm {
        self.intern(CONST, name, ty, ty)
    }

    /// Nameless: the variable of the `index`-th binder outwards.
    pub fn bound(&mut self, index: u32, ty: Ty) -> Tm {
        self.intern(BOUND, index, ty, ty)
    }

    pub fn app_fits(&self, fun: Tm, arg: Tm) -> bool {
        self.dest_fun(self.type_of(fun)).is_some_and(|(d, _)| d == self.type_of(arg))
    }

    /// `fun arg`; panics if the types do not fit.
    #[inline]
    pub fn app(&mut self, fun: Tm, arg: Tm) -> Tm {
        let (d, r) = self.dest_fun(self.type_of(fun)).expect("application of a term that is no function");
        assert!(d == self.type_of(arg), "application to an argument of the wrong type");
        self.intern(APP, fun, arg, r)
    }

    /// `\var. body`, named.
    pub fn abs(&mut self, var: Tm, body: Tm) -> Tm {
        assert!(self.is_var(var), "abstraction over a term that is no variable");
        let y = self.fun_ty(self.type_of(var), self.type_of(body));
        self.intern(ABS, var, body, y)
    }

    /// A nameless abstraction over a variable of type `ty`.
    pub fn lam(&mut self, ty: Ty, body: Tm) -> Tm {
        let y = self.fun_ty(ty, self.type_of(body));
        self.intern(LAM, ty, body, y)
    }

    /// The constant `=` for operands of type `ty`.
    pub fn eq_const(&mut self, ty: Ty) -> Tm {
        if let Some(&c) = self.eq_consts.get(ty as usize).filter(|&&c| c != NONE) {
            return c;
        }
        let y = self.fun_ty(ty, self.bool_ty);
        let y = self.fun_ty(ty, y);
        let c = self.constant_at(self.name_eq, y);
        put_grow(&mut self.eq_consts, self.types.len(), ty, c);
        c
    }

    /// `l = r`; panics if the types differ.
    pub fn eq(&mut self, l: Tm, r: Tm) -> Tm {
        let c = self.eq_const(self.type_of(l));
        let f = self.app(c, l);
        self.app(f, r)
    }

    // ---- alpha-equivalence ----

    /// The nameless form of `t`. Total cost over all calls: one closing walk
    /// per distinct abstraction.
    #[inline]
    pub fn alpha(&mut self, t: Tm) -> Tm {
        if self.terms[t as usize].tag_ty & HAS_ABS == 0 {
            return t;
        }
        self.alpha_abs(t)
    }

    /// The nameless form of `t` if [`Terms::alpha`] has computed it before.
    pub fn known_alpha(&self, t: Tm) -> Option<Tm> {
        match self.terms[t as usize].tag_ty & HAS_ABS {
            0 => Some(t),
            _ => Some(self.alphas.get(t)).filter(|&a| a != NONE),
        }
    }

    /// A named term with the nameless form `t`, if the proof has one.
    pub fn known_named(&self, t: Tm) -> Option<Tm> {
        match self.is_named(t) {
            true => Some(t),
            false => Some(self.named.get(t)).filter(|&a| a != NONE),
        }
    }

    fn alpha_abs(&mut self, t: Tm) -> Tm {
        let a = self.alphas.get(t);
        if a != NONE {
            return a;
        }
        let r = match self.term(t) {
            Term::App { fun, arg } => {
                let (f, x) = (self.alpha(fun), self.alpha(arg));
                self.app(f, x)
            }
            Term::Abs { var, body } => {
                let b = self.alpha(body);
                self.close(var, b)
            }
            _ => unreachable!("only applications and abstractions contain an Abs"),
        };
        self.alphas.set(t, r);
        if self.named.get(r) == NONE {
            self.named.set(r, t);
        }
        r
    }

    pub fn alpha_eq(&mut self, a: Tm, b: Tm) -> bool {
        a == b || self.alpha(a) == self.alpha(b)
    }

    /// Is `t` a named term, without `Lam` and `Bound`? Rules only take those.
    #[inline]
    pub fn is_named(&self, t: Tm) -> bool {
        self.terms[t as usize].tag_ty & HAS_LAM == 0
    }

    /// Is `t` in nameless form?
    pub fn is_nameless(&self, t: Tm) -> bool {
        self.terms[t as usize].tag_ty & HAS_ABS == 0
    }

    /// Some named term with the nameless form `t`: one that was seen before
    /// if there is one, else one with invented bound names. `t` must not
    /// have loose `Bound` indices.
    pub fn named(&mut self, t: Tm) -> Tm {
        let n = self.named.get(t);
        if n != NONE {
            return n;
        }
        let r = match self.term(t) {
            Term::App { fun, arg } => {
                let (f, x) = (self.named(fun), self.named(arg));
                self.app(f, x)
            }
            Term::Lam { ty, body } => {
                let x = self.name("x");
                let mut v = self.var(x, ty);
                while self.is_free(v, body) {
                    v = self.primed(v);
                }
                let b = self.open(body, v);
                let b = self.named(b);
                self.abs(v, b)
            }
            _ => return t,
        };
        // kept, or shared subterms would be rebuilt again and again
        self.named.set(t, r);
        r
    }

    /// The variable with a prime added to its name.
    pub fn primed(&mut self, v: Tm) -> Tm {
        let Term::Var { name, ty } = self.term(v) else { unreachable!("not a variable") };
        let s = format!("{}'", self.name_str(name));
        let n = self.name(&s);
        self.var(n, ty)
    }

    /// `\v. body` for a nameless `body`, as a nameless term.
    pub fn close(&mut self, v: Tm, body: Tm) -> Tm {
        self.memo.reset();
        let b = self.map_nameless(body, 0, 1, &mut |s, u, d| match s.term(u) {
            Term::Var { ty, .. } if u == v => Some(s.bound(d, ty)),
            _ if s.vars(u) & s.vars(v) == 0 => Some(u),
            _ => None,
        });
        self.lam(self.type_of(v), b)
    }

    /// The body of a `Lam` with `s` for its variable; both nameless.
    pub fn open(&mut self, body: Tm, s: Tm) -> Tm {
        self.memo.reset();
        self.map_nameless(body, 0, 1, &mut |k, u, d| match k.term(u) {
            Term::Bound { index, .. } if index == d => Some(s),
            _ => None,
        })
    }

    /// Rebuilds a nameless term bottom-up. `leaf` gets a subterm and the
    /// number of binders above it, and may replace it; `step` is 1 if the
    /// result depends on that number and 0 if not. The memo must be fresh.
    fn map_nameless(&mut self, t: Tm, depth: u32, step: u32, leaf: &mut impl FnMut(&mut Terms, Tm, u32) -> Option<Tm>) -> Tm {
        if let Some(r) = leaf(self, t, depth) {
            return r;
        }
        match self.term(t) {
            Term::App { fun, arg } => {
                if let Some(r) = self.memo.get(t, depth) {
                    return r;
                }
                let f = self.map_nameless(fun, depth, step, leaf);
                let x = self.map_nameless(arg, depth, step, leaf);
                let r = if (f, x) == (fun, arg) { t } else { self.app(f, x) };
                self.memo.put(t, depth, r);
                r
            }
            Term::Lam { ty, body } => {
                if let Some(r) = self.memo.get(t, depth) {
                    return r;
                }
                let b = self.map_nameless(body, depth + step, step, leaf);
                let r = if b == body { t } else { self.lam(ty, b) };
                self.memo.put(t, depth, r);
                r
            }
            _ => t,
        }
    }

    // ---- free variables ----

    /// Is the variable `v` free in `t`? Named and nameless terms.
    pub fn is_free(&self, v: Tm, t: Tm) -> bool {
        let filter = self.vars(v);
        if self.vars(t) & filter == 0 {
            return false;
        }
        SEEN.with_borrow_mut(|seen| {
            seen.reset();
            self.any_free(t, &|k: &Self, t| k.vars(t) & filter != 0, &|x| x == v, seen)
        })
    }

    /// Is a variable with the name of `v` free in the nameless term `t`, at
    /// any type?
    pub fn is_name_free(&self, v: Tm, t: Tm) -> bool {
        debug_assert!(self.is_nameless(t));
        let (filter, name) = (self.marks(v) as u32, self.terms[v as usize].a);
        SEEN.with_borrow_mut(|seen| {
            seen.reset();
            self.any_free(t, &|k: &Self, t| k.marks(t) as u32 & filter != 0, &|x| self.terms[x as usize].a == name, seen)
        })
    }

    /// Is a variable free in `t` for which `wanted` holds? `possible` is the
    /// filter for the nodes that can contain one.
    fn any_free(&self, t: Tm, possible: &impl Fn(&Self, Tm) -> bool, wanted: &impl Fn(Tm) -> bool, seen: &mut Memo) -> bool {
        if !possible(self, t) {
            return false;
        }
        let (x, y) = match self.term(t) {
            Term::Var { .. } => return wanted(t),
            Term::App { fun, arg } => (Some(fun), arg),
            Term::Abs { var, .. } if wanted(var) => return false,
            Term::Abs { body, .. } | Term::Lam { body, .. } => (None, body),
            _ => return false,
        };
        if seen.get(t, 0).is_some() {
            return false;
        }
        let r = x.is_some_and(|x| self.any_free(x, possible, wanted, seen)) || self.any_free(y, possible, wanted, seen);
        if !r {
            seen.put(t, 0, 0);
        }
        r
    }

    /// Adds the free variables of the nameless term `t` to `out`, each once
    /// per call, in order of first occurrence.
    pub fn free_vars(&self, t: Tm, out: &mut Vec<Tm>) {
        debug_assert!(self.is_nameless(t));
        self.mentioned_vars(t, out)
    }

    /// The same for any term. If it has names, this also gives the bound
    /// variables that the bodies of abstractions mention.
    pub fn mentioned_vars(&self, t: Tm, out: &mut Vec<Tm>) {
        SEEN.with_borrow_mut(|seen| {
            seen.reset();
            self.mentioned_vars_in(t, out, seen)
        })
    }

    fn mentioned_vars_in(&self, t: Tm, out: &mut Vec<Tm>, seen: &mut Memo) {
        if self.vars(t) == 0 || seen.get(t, 1).is_some() {
            return;
        }
        seen.put(t, 1, 0);
        match self.term(t) {
            Term::Var { .. } => out.push(t),
            Term::App { fun, arg } => {
                self.mentioned_vars_in(fun, out, seen);
                self.mentioned_vars_in(arg, out, seen);
            }
            Term::Abs { body, .. } | Term::Lam { body, .. } => self.mentioned_vars_in(body, out, seen),
            _ => {}
        }
    }

    /// Does `t` have a variable at all, free or bound by name?
    pub fn has_vars(&self, t: Tm) -> bool {
        self.vars(t) != 0
    }

    /// A Bloom filter of the variables of `t`: if two terms have no common
    /// bit, they have no common variable.
    #[inline]
    pub fn var_filter(&self, t: Tm) -> u64 {
        self.vars(t)
    }

    pub fn has_type_vars(&self, t: Tm) -> bool {
        self.marks(t) >> 32 != 0
    }

    /// Adds the type variables of `t` to `out`, each once.
    pub fn term_type_vars(&self, t: Tm, out: &mut Vec<Ty>) {
        SEEN.with_borrow_mut(|seen| {
            seen.reset();
            self.term_type_vars_in(t, out, seen)
        })
    }

    fn term_type_vars_in(&self, t: Tm, out: &mut Vec<Ty>, seen: &mut Memo) {
        if !self.has_type_vars(t) || seen.get(t, 2).is_some() {
            return;
        }
        seen.put(t, 2, 0);
        match self.term(t) {
            Term::Var { ty, .. } | Term::Const { ty, .. } | Term::Bound { ty, .. } => self.type_vars(ty, out),
            Term::Lam { ty, body } => {
                self.type_vars(ty, out);
                self.term_type_vars_in(body, out, seen);
            }
            Term::App { fun: x, arg: y } | Term::Abs { var: x, body: y } => {
                self.term_type_vars_in(x, out, seen);
                self.term_type_vars_in(y, out, seen);
            }
        }
    }

    // ---- substitution in nameless terms ----

    /// Replaces variables in the nameless term `t`; `th` lists pairs
    /// (variable, nameless term) and the first pair for a variable counts.
    pub fn subst_nameless(&mut self, th: &[(Tm, Tm)], t: Tm) -> Tm {
        self.memo.reset();
        self.subst_nameless_more(th, t)
    }

    /// As `subst_nameless`, with the results of the previous call for the
    /// same `th` still in the memo.
    fn subst_nameless_more(&mut self, th: &[(Tm, Tm)], t: Tm) -> Tm {
        let bloom = th.iter().fold(0, |b, p| b | self.vars(p.0));
        self.map_nameless(t, 0, 0, &mut |s, u, _| {
            if s.vars(u) & bloom == 0 {
                return Some(u);
            }
            s.is_var(u).then(|| th.iter().find(|p| p.0 == u).map_or(u, |p| p.1))
        })
    }

    /// Replaces type variables in the nameless term `t`.
    pub fn subst_types_nameless(&mut self, th: &[(Ty, Ty)], t: Tm) -> Tm {
        self.memo.reset();
        self.subst_types_nameless_more(th, t)
    }

    fn subst_types_nameless_more(&mut self, th: &[(Ty, Ty)], t: Tm) -> Tm {
        let bloom = self.type_bloom(th);
        self.types_nameless_in(th, bloom, t)
    }

    fn types_nameless_in(&mut self, th: &[(Ty, Ty)], bloom: u32, t: Tm) -> Tm {
        if (self.marks(t) >> 32) as u32 & bloom == 0 {
            return t;
        }
        match self.term(t) {
            Term::Var { name, ty } => {
                let y = self.type_subst_in(th, bloom, ty);
                self.var(name, y)
            }
            Term::Const { name, ty } => {
                let y = self.type_subst_in(th, bloom, ty);
                self.constant_at(name, y)
            }
            Term::Bound { index, ty } => {
                let y = self.type_subst_in(th, bloom, ty);
                self.bound(index, y)
            }
            Term::App { fun, arg } => {
                if let Some(r) = self.memo.get(t, 0) {
                    return r;
                }
                let f = self.types_nameless_in(th, bloom, fun);
                let x = self.types_nameless_in(th, bloom, arg);
                let r = self.app(f, x);
                self.memo.put(t, 0, r);
                r
            }
            Term::Lam { ty, body } => {
                if let Some(r) = self.memo.get(t, 0) {
                    return r;
                }
                let b = self.types_nameless_in(th, bloom, body);
                let y = self.type_subst_in(th, bloom, ty);
                let r = self.lam(y, b);
                self.memo.put(t, 0, r);
                r
            }
            Term::Abs { .. } => unreachable!("not a nameless term"),
        }
    }

    // ---- substitution in named terms: vsubst and inst of fusion.ml ----

    /// `vsubst`: replaces free variables, renaming bound ones exactly as
    /// HOL Light does. `th` lists pairs (variable, term) of equal types.
    pub fn subst(&mut self, th: &[(Tm, Tm)], t: Tm) -> Tm {
        self.memo.reset();
        self.layers.clear();
        self.layers.push(th.to_vec());
        let bloom = self.layer_bloom(0);
        self.subst_in(0, bloom, t)
    }

    fn layer_bloom(&self, layer: usize) -> u64 {
        self.layers[layer].iter().fold(0, |b, p| b | self.vars(p.0))
    }

    fn subst_in(&mut self, layer: usize, bloom: u64, t: Tm) -> Tm {
        if self.vars(t) & bloom == 0 {
            return t;
        }
        match self.term(t) {
            Term::Var { .. } => self.layers[layer].iter().find(|p| p.0 == t).map_or(t, |p| p.1),
            Term::App { fun, arg } => {
                if let Some(r) = self.memo.get(t, layer as u32) {
                    return r;
                }
                let f = self.subst_in(layer, bloom, fun);
                let x = self.subst_in(layer, bloom, arg);
                let r = if (f, x) == (fun, arg) { t } else { self.app(f, x) };
                self.memo.put(t, layer as u32, r);
                r
            }
            Term::Abs { var, body } => {
                if let Some(r) = self.memo.get(t, layer as u32) {
                    return r;
                }
                let r = self.subst_under(layer, bloom, t, var, body);
                self.memo.put(t, layer as u32, r);
                r
            }
            _ => t,
        }
    }

    /// The case `\v. s`: pairs for `v` do not apply below the binder, and
    /// `v` is renamed if a replacement would be captured.
    fn subst_under(&mut self, mut layer: usize, mut bloom: u64, t: Tm, v: Tm, s: Tm) -> Tm {
        if self.layers[layer].iter().any(|p| p.0 == v) {
            let rest: Vec<_> = self.layers[layer].iter().copied().filter(|p| p.0 != v).collect();
            if rest.is_empty() {
                return t;
            }
            layer = self.layers.len();
            self.layers.push(rest);
            bloom = self.layer_bloom(layer);
        }
        let s2 = self.subst_in(layer, bloom, s);
        if s2 == s {
            return t;
        }
        let captured = self.layers[layer].iter().any(|p| self.is_free(v, p.1) && self.is_free(p.0, s));
        if !captured {
            return self.abs(v, s2);
        }
        let mut v2 = v;
        while self.is_free(v2, s2) {
            v2 = self.primed(v2);
        }
        let mut more = vec![(v, v2)];
        more.extend_from_slice(&self.layers[layer]);
        layer = self.layers.len();
        self.layers.push(more);
        bloom = self.layer_bloom(layer);
        let s3 = self.subst_in(layer, bloom, s);
        self.abs(v2, s3)
    }

    /// `inst`: replaces type variables, renaming bound variables exactly as
    /// HOL Light does.
    pub fn subst_types(&mut self, th: &[(Ty, Ty)], t: Tm) -> Tm {
        self.memo.reset();
        let bloom = self.type_bloom(th);
        let mut binders = vec![];
        self.subst_types_in(th, bloom, 0, &mut binders, t).unwrap_or_else(|_| unreachable!("a clash without a binder"))
    }

    /// `binders` lists the variables bound above, before and after the
    /// substitution, and `names` is a filter of their names. `Err(v)`: a free
    /// variable became equal to the bound variable `v`.
    fn subst_types_in(&mut self, th: &[(Ty, Ty)], bloom: u32, names: u32, binders: &mut Vec<(Tm, Tm)>, t: Tm) -> Result<Tm, Tm> {
        let marks = self.marks(t);
        let no_binder = marks as u32 & names == 0;
        if (marks >> 32) as u32 & bloom == 0 && no_binder {
            return Ok(t);
        }
        let r = match self.term(t) {
            Term::Var { name, ty } => {
                let y = self.type_subst_in(th, bloom, ty);
                let t2 = self.var(name, y);
                return match binders.iter().rev().find(|b| b.1 == t2) {
                    Some(b) if b.0 != t => Err(t2),
                    _ => Ok(t2),
                };
            }
            Term::Const { name, ty } => {
                let y = self.type_subst_in(th, bloom, ty);
                return Ok(self.constant_at(name, y));
            }
            Term::App { fun, arg } => {
                if let Some(r) = self.memo.get(t, 3).filter(|_| no_binder) {
                    return Ok(r);
                }
                let f = self.subst_types_in(th, bloom, names, binders, fun)?;
                let x = self.subst_types_in(th, bloom, names, binders, arg)?;
                self.app(f, x)
            }
            Term::Abs { var, body } => {
                if let Some(r) = self.memo.get(t, 3).filter(|_| no_binder) {
                    return Ok(r);
                }
                let v2 = self.retype(th, bloom, var);
                binders.push((var, v2));
                let below = names | self.marks(v2) as u32;
                let b = self.subst_types_in(th, bloom, below, binders, body);
                binders.pop();
                match b {
                    Ok(b) => self.abs(v2, b),
                    Err(clash) if clash != v2 => return Err(clash),
                    Err(_) => {
                        // rename the bound variable and start again
                        let a = self.alpha(body);
                        let mut free = vec![];
                        self.free_vars(a, &mut free);
                        for v in &mut free {
                            *v = self.retype(th, bloom, *v);
                        }
                        let mut v3 = v2;
                        while free.contains(&v3) {
                            v3 = self.primed(v3);
                        }
                        let Term::Var { name, .. } = self.term(v3) else { unreachable!() };
                        let z = self.var(name, self.type_of(var));
                        let s = self.subst(&[(var, z)], body);
                        self.memo.reset();
                        let renamed = self.abs(z, s);
                        return self.subst_types_in(th, bloom, names, binders, renamed);
                    }
                }
            }
            Term::Bound { .. } | Term::Lam { .. } => unreachable!("not a named term"),
        };
        if no_binder {
            self.memo.put(t, 3, r);
        }
        Ok(r)
    }

    fn retype(&mut self, th: &[(Ty, Ty)], bloom: u32, v: Tm) -> Tm {
        let Term::Var { name, ty } = self.term(v) else { unreachable!("not a variable") };
        let y = self.type_subst_in(th, bloom, ty);
        self.var(name, y)
    }

    // ---- hypothesis sets ----

    /// The elements, nameless terms in increasing order of id.
    #[inline]
    pub fn hyps(&self, h: Hyps) -> &[Tm] {
        let n = self.hyps[h as usize];
        &self.hyp_elems[n.off..n.off + n.len as usize]
    }

    /// The set of the nameless forms of `elems`.
    pub fn hyps_of(&mut self, elems: &[Tm]) -> Hyps {
        let mut v: Vec<Tm> = elems.iter().map(|&t| self.alpha(t)).collect();
        v.sort_unstable();
        v.dedup();
        self.intern_hyps(&v)
    }

    fn intern_hyps(&mut self, sorted: &[Tm]) -> Hyps {
        if sorted.is_empty() {
            return NO_HYPS;
        }
        let hash = sorted.iter().fold(0u64, |h, &t| h.wrapping_add(elem_hash(t)));
        let found = self.hyps_ids.find(hash, |i| self.hyps[i as usize].hash == hash && self.hyps(i) == sorted);
        if let Some(i) = found {
            return i;
        }
        assert!(self.hyps.len() < NONE as usize, "too many hypothesis sets");
        let id = self.hyps.len() as Hyps;
        self.hyps.push(HypsNode { off: self.hyp_elems.len(), len: sorted.len() as u32, hash });
        self.hyp_elems.extend_from_slice(sorted);
        self.hyps_ids.insert(hash, id);
        id
    }

    #[inline]
    pub fn hyps_contain(&self, h: Hyps, t: Tm) -> bool {
        h != NO_HYPS && self.hyps(h).binary_search(&t).is_ok()
    }

    pub fn hyps_subset(&self, a: Hyps, b: Hyps) -> bool {
        if a == b || a == NO_HYPS {
            return true;
        }
        let mut y = self.hyps(b).iter();
        self.hyps(a).len() <= self.hyps(b).len() && self.hyps(a).iter().all(|t| y.by_ref().find(|&u| u >= t) == Some(t))
    }

    /// Union; linear in the sizes, and remembered for recent pairs.
    #[inline]
    pub fn hyps_union(&mut self, a: Hyps, b: Hyps) -> Hyps {
        if a == b || b == NO_HYPS {
            return a;
        }
        if a == NO_HYPS {
            return b;
        }
        let (a, b) = (a.min(b), a.max(b));
        let at = mix(a, b, 77) as usize % UNION_CACHE;
        let c = self.unions[at];
        if c[0] == a && c[1] == b {
            return c[2];
        }
        let (x, y) = (self.hyps(a), self.hyps(b));
        let mut v = Vec::with_capacity(x.len() + y.len());
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            v.push(x[i].min(y[j]));
            let (s, t) = (x[i], y[j]);
            i += (s <= t) as usize;
            j += (t <= s) as usize;
        }
        v.extend_from_slice(&x[i..]);
        v.extend_from_slice(&y[j..]);
        let r = self.intern_hyps(&v);
        self.unions[at] = [a, b, r];
        r
    }

    /// The set without the nameless term `t`.
    pub fn hyps_remove(&mut self, h: Hyps, t: Tm) -> Hyps {
        if !self.hyps_contain(h, t) {
            return h;
        }
        let v: Vec<Tm> = self.hyps(h).iter().copied().filter(|&x| x != t).collect();
        self.intern_hyps(&v)
    }

    fn hyps_map(&mut self, h: Hyps, mut f: impl FnMut(&mut Self, Tm) -> Tm) -> Hyps {
        let old = self.hyps(h).to_vec();
        let mut v: Vec<Tm> = old.iter().map(|&t| f(self, t)).collect();
        if v == old {
            return h;
        }
        v.sort_unstable();
        v.dedup();
        self.intern_hyps(&v)
    }

    /// Substitutes in all elements; pairs (variable, nameless term).
    pub fn hyps_subst(&mut self, th: &[(Tm, Tm)], h: Hyps) -> Hyps {
        self.memo.reset();
        self.hyps_map(h, |s, t| s.subst_nameless_more(th, t))
    }

    pub fn hyps_subst_types(&mut self, th: &[(Ty, Ty)], h: Hyps) -> Hyps {
        self.memo.reset();
        self.hyps_map(h, |s, t| s.subst_types_nameless_more(th, t))
    }

    // ---- printing, for messages and debugging ----

    pub fn show_type(&self, y: Ty) -> String {
        match self.ty(y) {
            Type::Var(n) => format!("'{}", self.name_str(n)),
            Type::App(n, []) => self.name_str(n).into(),
            Type::App(n, args) => {
                let v: Vec<_> = args.iter().map(|&a| self.show_type(a)).collect();
                format!("({}){}", v.join(","), self.name_str(n))
            }
        }
    }

    /// The term in prefix form, with symbolic binary operators infix, cut off
    /// after about `max` characters.
    pub fn show(&self, t: Tm, max: usize) -> String {
        let mut s = String::new();
        self.show_in(t, max, &mut s);
        s
    }

    fn show_in(&self, t: Tm, max: usize, s: &mut String) {
        if s.len() > max {
            if !s.ends_with("..") {
                s.push_str("..");
            }
            return;
        }
        match self.term(t) {
            Term::Var { name, .. } | Term::Const { name, .. } => s.push_str(self.name_str(name)),
            Term::Bound { index, .. } => s.push_str(&format!("#{index}")),
            Term::Abs { var, body } => {
                s.push_str("(\\");
                self.show_in(var, max, s);
                s.push_str(". ");
                self.show_in(body, max, s);
                s.push(')');
            }
            Term::Lam { body, .. } => {
                s.push_str("(\\. ");
                self.show_in(body, max, s);
                s.push(')');
            }
            Term::App { fun, arg } => {
                s.push('(');
                match self.term(fun) {
                    Term::App { fun: op, arg: l } if self.is_symbol(op) => {
                        self.show_in(l, max, s);
                        s.push(' ');
                        self.show_in(op, max, s);
                    }
                    _ => self.show_in(fun, max, s),
                }
                s.push(' ');
                self.show_in(arg, max, s);
                s.push(')');
            }
        }
    }

    fn is_symbol(&self, t: Tm) -> bool {
        let Term::Const { name, .. } = self.term(t) else { return false };
        !self.name_str(name).starts_with(|c: char| c.is_alphanumeric() || c == '_')
    }
}

/// `v[at] = x`, growing `v` in large steps with NONE.
pub(crate) fn put_grow(v: &mut Vec<u32>, len: usize, at: u32, x: u32) {
    if at as usize >= v.len() {
        v.resize(len.max(at as usize + 1) + len / 8, NONE);
    }
    v[at as usize] = x;
}
