//! Inferences and the kernel rules.

use crate::terms::{Hyps, Name, Term, Terms, Tm, Ty, NO_HYPS};
use crate::util::{FastMap, NONE};
use std::borrow::Cow;
use std::ops::Deref;

/// A theorem: the number of the inference that concludes it.
pub type Thm = u32;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(pub Cow<'static, str>);

pub type Result<T> = std::result::Result<T, Error>;

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Error {}
impl From<String> for Error {
    fn from(s: String) -> Self {
        Error(s.into())
    }
}
impl From<&'static str> for Error {
    fn from(s: &'static str) -> Self {
        Error(s.into())
    }
}

fn fail<T>(why: &'static str) -> Result<T> {
    Err(Error(Cow::Borrowed(why)))
}

/// The rules, with the letters of the trace format. `G |- p` stands for a
/// premise, and the arguments are listed in the order of [`Proof::args`].
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Rule {
    /// `[t]`: |- t = t
    Refl = b'R',
    /// `[p]`: p |- p
    Assume = b'U',
    /// `[(\v. b) v]`: |- (\v. b) v = b
    Beta = b'B',
    /// `[G |- p = q, H |- p]`: G, H |- q
    EqMp = b'P',
    /// `[G |- a = b, H |- b = c]`: G, H |- a = c
    Trans = b'V',
    /// `[G |- f = g, H |- a = b]`: G, H |- f a = g b
    Comb = b'E',
    /// `[v, G |- a = b]`: G |- (\v. a) = (\v. b), v not free in G
    Abs = b'F',
    /// `[G |- p, H |- q]`: G - q, H - p |- p = q
    Deduct = b'Z',
    /// `[thm, v1, t1, v2, t2, ..]`: terms for free variables
    Inst = b'S',
    /// `[thm, a1, y1, a2, y2, ..]`: types for type variables
    InstType = b'T',
    /// `[p]`: |- p
    Axiom = b'X',
    /// `[c = t, name of c]`: |- c = t for a new constant c
    Define = b'C',
    /// `[type, P, |- P w, index of the names]`: |- abs (rep a) = a for a new
    /// type in bijection with P
    TypeDef = b'A',
    /// `[its TypeDef]`: |- P r = (rep (abs r) = r)
    TypeDefRep = b'D',
    /// `[its number there, p, h1, h2, ..]`: h1, h2, .. |- p, a theorem of
    /// another proof. It is no rule: see [`Proof::given_from`].
    Given = b'G',
}

/// Which arguments of a rule are premises, terms and types. The slices are
/// empty for malformed argument lists of the wrong length.
impl Rule {
    #[inline]
    pub fn premises(self, args: &[u32]) -> &[u32] {
        match self {
            Rule::EqMp | Rule::Trans | Rule::Comb | Rule::Deduct => args,
            Rule::Abs => args.get(1..2).unwrap_or(&[]),
            Rule::Inst | Rule::InstType | Rule::TypeDefRep => args.get(..1).unwrap_or(&[]),
            Rule::TypeDef => &args[2..3],
            _ => &[],
        }
    }
    #[inline]
    pub fn terms(self, args: &[u32]) -> &[u32] {
        match self {
            Rule::Refl | Rule::Assume | Rule::Beta | Rule::Axiom | Rule::Define | Rule::Abs => args.get(..1).unwrap_or(&[]),
            Rule::Inst => args.get(1..).unwrap_or(&[]),
            Rule::Given => args.get(1..).unwrap_or(&[]),
            Rule::TypeDef => &args[1..2],
            _ => &[],
        }
    }
    #[inline]
    pub fn types(self, args: &[u32]) -> &[u32] {
        match self {
            Rule::InstType => &args[1..],
            Rule::TypeDef => &args[..1],
            _ => &[],
        }
    }
    /// Axioms and definitions. Their order is part of what a proof says.
    pub fn is_definition(self) -> bool {
        matches!(self, Rule::Axiom | Rule::Define | Rule::TypeDef)
    }
    /// Lines that have no other form: definitions, what comes with a type
    /// definition, and given theorems.
    pub fn is_fixed(self) -> bool {
        self.is_definition() || matches!(self, Rule::TypeDefRep | Rule::Given)
    }
}

/// An append-only list of inferences with the terms they mention.
///
/// Everything that [`Terms`] offers works directly on a `Proof`: `p.term(t)`,
/// `p.app(f, x)`.
#[derive(Clone)]
pub struct Proof {
    pub(crate) terms: Terms,
    pub(crate) rules: Vec<Rule>,
    /// arguments of theorem i: `args[ends[i] .. ends[i + 1]]`
    pub(crate) ends: Vec<usize>,
    pub(crate) args: Vec<u32>,
    pub(crate) hyps: Vec<Hyps>,
    pub(crate) concls: Vec<Tm>,

    /// declared type of each constant, and the inference that defines it
    pub(crate) constants: FastMap<Name, (Ty, Option<Thm>)>,
    /// arity of each type operator, and the inference that defines it
    pub(crate) operators: FastMap<Name, (u32, Option<Thm>)>,
    /// name fields of type definitions
    pub(crate) typedef_names: Vec<String>,
    /// conclusion of the second theorem of a type definition
    pub(crate) typedef_reps: FastMap<Thm, Tm>,
}

impl Deref for Proof {
    type Target = Terms;
    fn deref(&self) -> &Terms {
        &self.terms
    }
}

/// Forwards the functions that make terms. There is no `DerefMut`: with it, a
/// caller could swap the tables of two proofs, and theorems would change.
macro_rules! forward {
    ($($name:ident($($arg:ident: $ty:ty),*) -> $out:ty;)*) => {
        impl Proof {$(
            #[doc = concat!("See [`Terms::", stringify!($name), "`].")]
            #[inline]
            pub fn $name(&mut self, $($arg: $ty),*) -> $out {
                self.terms.$name($($arg),*)
            }
        )*}
    };
}

forward! {
    name(s: &str) -> Name;
    type_var(name: Name) -> Ty;
    fun_ty(dom: Ty, cod: Ty) -> Ty;
    type_subst(th: &[(Ty, Ty)], y: Ty) -> Ty;
    var(name: Name, ty: Ty) -> Tm;
    primed(var: Tm) -> Tm;
    bound(index: u32, ty: Ty) -> Tm;
    app(fun: Tm, arg: Tm) -> Tm;
    abs(var: Tm, body: Tm) -> Tm;
    lam(ty: Ty, body: Tm) -> Tm;
    eq_const(ty: Ty) -> Tm;
    eq(l: Tm, r: Tm) -> Tm;
    alpha(t: Tm) -> Tm;
    alpha_eq(a: Tm, b: Tm) -> bool;
    named(t: Tm) -> Tm;
    close(v: Tm, body: Tm) -> Tm;
    open(body: Tm, s: Tm) -> Tm;
    subst_nameless(th: &[(Tm, Tm)], t: Tm) -> Tm;
    subst_types_nameless(th: &[(Ty, Ty)], t: Tm) -> Tm;
    subst(th: &[(Tm, Tm)], t: Tm) -> Tm;
    subst_types(th: &[(Ty, Ty)], t: Tm) -> Tm;
    hyps_of(elems: &[Tm]) -> Hyps;
    hyps_union(a: Hyps, b: Hyps) -> Hyps;
    hyps_remove(h: Hyps, t: Tm) -> Hyps;
}

impl Default for Proof {
    fn default() -> Self {
        Self::new()
    }
}

impl Proof {
    /// The empty proof, with HOL Light's primitive types and constants.
    pub fn new() -> Self {
        let mut k = Terms::new();
        let mut constants = FastMap::default();
        let mut operators = FastMap::default();
        for (s, arity) in [("bool", 0), ("fun", 2), ("ind", 0)] {
            operators.insert(k.name(s), (arity, None));
        }
        let a = k.name("A");
        let a = k.type_var(a);
        let pred = k.fun_ty(a, k.bool_ty);
        let rel = k.fun_ty(a, pred);
        let select = k.fun_ty(pred, a);
        constants.insert(k.name("="), (rel, None));
        constants.insert(k.name("@"), (select, None));
        Proof {
            terms: k,
            rules: vec![],
            ends: vec![0],
            args: vec![],
            hyps: vec![],
            concls: vec![],
            constants,
            operators,
            typedef_names: vec![],
            typedef_reps: FastMap::default(),
        }
    }

    // ---- reading ----

    /// The number of inferences; theorems are `0..len()`, premises first.
    #[inline]
    pub fn len(&self) -> u32 {
        self.rules.len() as u32
    }
    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }
    #[inline]
    pub fn rule(&self, i: Thm) -> Rule {
        self.rules[i as usize]
    }
    /// All arguments, see [`Rule`].
    #[inline]
    pub fn args(&self, i: Thm) -> &[u32] {
        &self.args[self.ends[i as usize]..self.ends[i as usize + 1]]
    }
    #[inline]
    pub fn arg(&self, i: Thm, j: usize) -> u32 {
        self.args(i)[j]
    }
    #[inline]
    pub fn premises(&self, i: Thm) -> &[Thm] {
        self.rule(i).premises(self.args(i))
    }
    /// The terms among the arguments.
    #[inline]
    pub fn term_args(&self, i: Thm) -> &[Tm] {
        self.rule(i).terms(self.args(i))
    }
    /// The types among the arguments.
    #[inline]
    pub fn type_args(&self, i: Thm) -> &[Ty] {
        self.rule(i).types(self.args(i))
    }
    /// The pairs of an `Inst` or `InstType`.
    pub fn pairs(&self, i: Thm) -> Vec<(u32, u32)> {
        debug_assert!(matches!(self.rule(i), Rule::Inst | Rule::InstType));
        pairs(&self.args(i)[1..])
    }
    /// The conclusion, with the bound names HOL Light gives it.
    #[inline]
    pub fn concl(&self, i: Thm) -> Tm {
        self.concls[i as usize]
    }
    /// The hypotheses; use [`Terms::hyps`] for the elements.
    #[inline]
    pub fn hyps_id(&self, i: Thm) -> Hyps {
        self.hyps[i as usize]
    }
    /// The sequent up to alpha-equivalence, as a key.
    #[inline]
    pub fn sequent(&mut self, i: Thm) -> (Hyps, Tm) {
        let c = self.concl(i);
        (self.hyps_id(i), self.terms.alpha(c))
    }
    /// The names field of a type definition.
    pub fn typedef_names(&self, i: Thm) -> &str {
        debug_assert!(self.rule(i) == Rule::TypeDef);
        &self.typedef_names[self.arg(i, 3) as usize]
    }
    /// The inference that defines the constant; None for `=`, `@` and
    /// constants that do not exist.
    pub fn definition_of(&self, name: Name) -> Option<Thm> {
        self.constants.get(&name)?.1
    }
    /// The type definition of the operator; None for primitive ones.
    pub fn type_definition_of(&self, name: Name) -> Option<Thm> {
        self.operators.get(&name)?.1
    }
    /// The constant at type `ty`, an instance of its declared type.
    pub fn constant(&mut self, name: Name, ty: Ty) -> Result<Tm> {
        let Some(&(generic, _)) = self.constants.get(&name) else { return fail("no such constant") };
        if !self.terms.type_match(generic, ty, &mut vec![]) {
            return fail("constant: not an instance of its type");
        }
        Ok(self.terms.constant_at(name, ty))
    }
    /// The type operator applied to `args`.
    pub fn type_operator(&mut self, name: Name, args: &[Ty]) -> Result<Ty> {
        match self.operators.get(&name) {
            Some(&(arity, _)) if arity as usize == args.len() => Ok(self.terms.type_app(name, args)),
            _ => fail("no such type operator"),
        }
    }
    /// `[hyps] |- conclusion`, for messages.
    pub fn show_thm(&self, i: Thm, max: usize) -> String {
        let h: Vec<_> = self.terms.hyps(self.hyps_id(i)).iter().map(|&t| self.show(t, max)).collect();
        format!("[{}] |- {}", h.join("; "), self.show(self.concl(i), max))
    }

    // ---- rules ----

    pub fn refl(&mut self, t: Tm) -> Result<Thm> {
        self.infer(Rule::Refl, &[t])
    }
    pub fn assume(&mut self, p: Tm) -> Result<Thm> {
        self.infer(Rule::Assume, &[p])
    }
    pub fn beta(&mut self, t: Tm) -> Result<Thm> {
        self.infer(Rule::Beta, &[t])
    }
    pub fn eq_mp(&mut self, eq: Thm, th: Thm) -> Result<Thm> {
        self.infer(Rule::EqMp, &[eq, th])
    }
    pub fn trans(&mut self, a: Thm, b: Thm) -> Result<Thm> {
        self.infer(Rule::Trans, &[a, b])
    }
    pub fn mk_comb(&mut self, f: Thm, x: Thm) -> Result<Thm> {
        self.infer(Rule::Comb, &[f, x])
    }
    pub fn mk_abs(&mut self, v: Tm, th: Thm) -> Result<Thm> {
        self.infer(Rule::Abs, &[v, th])
    }
    pub fn deduct(&mut self, a: Thm, b: Thm) -> Result<Thm> {
        self.infer(Rule::Deduct, &[a, b])
    }
    pub fn inst(&mut self, th: Thm, pairs: &[(Tm, Tm)]) -> Result<Thm> {
        self.infer(Rule::Inst, &flat(th, pairs))
    }
    pub fn inst_type(&mut self, th: Thm, pairs: &[(Ty, Ty)]) -> Result<Thm> {
        self.infer(Rule::InstType, &flat(th, pairs))
    }

    /// Applies a rule, except the definitions, and appends the theorem.
    /// If INST or INST_TYPE name a variable twice, the first pair counts, as in
    /// HOL Light, and the others are left out. For INST, that can change the
    /// names of bound variables; see [`inst_as_given`](Self::inst_as_given).
    pub fn infer(&mut self, rule: Rule, args: &[u32]) -> Result<Thm> {
        let args = &*self.distinct(rule, args)?;
        let (h, c) = self.derive(rule, args)?;
        Ok(self.push(rule, args, h, c))
    }

    /// INST for the arguments of a line in a trace, with exactly HOL Light's
    /// conclusion. HOL Light also looks at the later pairs for a variable when
    /// it decides whether a bound variable needs a new name. If leaving them
    /// out gives other names, REFL and EQ_MP follow and give the right ones.
    pub fn inst_as_given(&mut self, args: &[u32]) -> Result<Thm> {
        let i = self.infer(Rule::Inst, args)?;
        if self.args(i).len() == args.len() {
            return Ok(i);
        }
        let pairs: Vec<_> = args[1..].chunks_exact(2).map(|p| (p[0], p[1])).collect();
        let c = self.terms.subst(&pairs, self.concl(args[0]));
        if c == self.concl(i) {
            return Ok(i);
        }
        let e = self.refl(c)?;
        self.eq_mp(e, i)
    }

    /// Applies a rule like [`infer`](Self::infer), but first asks `known` for
    /// a theorem with the resulting sequent (up to alpha-equivalence); if it
    /// names one, nothing is appended.
    pub fn infer_new(&mut self, rule: Rule, args: &[u32], known: impl FnOnce(&Proof, (Hyps, Tm)) -> Option<Thm>) -> Result<Thm> {
        self.infer_like(NONE, rule, args, known)
    }

    /// The same, and faster if the inference `like` applies the same rule to
    /// premises that say the same. Any other `like` does no harm.
    pub fn infer_like(
        &mut self,
        like: Thm,
        rule: Rule,
        args: &[u32],
        known: impl FnOnce(&Proof, (Hyps, Tm)) -> Option<Thm>,
    ) -> Result<Thm> {
        let args = &*self.distinct(rule, args)?;
        let (h, c) = match self.repeats(like, rule, args) {
            true => (self.hyps[like as usize], self.concls[like as usize]),
            false => self.derive(rule, args)?,
        };
        let a = self.terms.alpha(c);
        match known(self, (h, a)) {
            Some(i) => Ok(i),
            None => Ok(self.push(rule, args, h, c)),
        }
    }

    /// Must `derive` give the sequent of `like`? What it computes depends only
    /// on the rule, on the terms and types, and on what the premises say. The
    /// order of the pairs of INST makes no difference: each variable is there
    /// once, a substitution only asks for its term, and bound variables get
    /// new names by what is in the result.
    fn repeats(&self, like: Thm, rule: Rule, args: &[u32]) -> bool {
        if like >= self.len() || self.rule(like) != rule || rule.is_definition() {
            return false;
        }
        let old = self.args(like);
        let first = match rule {
            Rule::EqMp | Rule::Trans | Rule::Comb | Rule::Deduct | Rule::Inst | Rule::InstType => 0,
            Rule::Abs => 1,
            _ => return old == args,
        };
        let last = if matches!(rule, Rule::Inst | Rule::InstType) { 1 } else { 2 };
        let same = |(&i, &j): (&Thm, &Thm)| {
            let (i, j) = (i as usize, j as usize);
            j < self.rules.len() && self.concls[i] == self.concls[j] && self.hyps[i] == self.hyps[j]
        };
        old.len() == args.len()
            && old.len() >= last
            && old[..first] == args[..first]
            && (old[last..] == args[last..] || rule == Rule::Inst && same_pairs(&old[last..], &args[last..]))
            && old[first..last].iter().zip(&args[first..last]).all(same)
    }

    /// Makes the proof ready for new terms. [`Proof::extract`] leaves proofs
    /// asleep: they can be read, but a function that makes a term panics.
    pub fn wake(&mut self, threads: usize) {
        self.terms.wake(threads);
    }

    /// Drops the hash table of the terms, a third of the memory for them, until
    /// [`wake`](Self::wake).
    pub fn sleep(&mut self) {
        self.terms.sleep();
    }

    /// Lets another thread do a part of the work for new terms, until
    /// [`stop_helper`](Self::stop_helper). It is worth it for many terms, and
    /// changes no result. A clone made meanwhile is asleep.
    pub fn start_helper(&mut self) {
        self.terms.start_helper();
    }
    pub fn stop_helper(&mut self) {
        self.terms.stop_helper();
    }

    /// A theorem that nobody has derived, for [`Piece`](crate::piece::Piece).
    pub(crate) fn given(&mut self, hyps: Hyps, concl: Tm) -> Thm {
        self.push(Rule::Axiom, &[], hyps, concl)
    }

    /// An empty proof in which the constants and types of this one are known.
    pub(crate) fn only_constants(&self) -> Proof {
        Proof {
            terms: self.terms.only_types(),
            rules: vec![],
            ends: vec![0],
            args: vec![],
            hyps: vec![],
            concls: vec![],
            constants: self.constants.clone(),
            operators: self.operators.clone(),
            typedef_names: vec![],
            typedef_reps: FastMap::default(),
        }
    }

    /// Runs `f`, and then drops all inferences that it has added. So nobody can
    /// drop what others count on. Fails if there is a definition among them,
    /// which later terms could mention.
    pub fn temporarily<R>(&mut self, f: impl FnOnce(&mut Proof) -> R) -> Result<R> {
        let len = self.len();
        let r = f(self);
        self.truncate(len)?;
        Ok(r)
    }

    fn truncate(&mut self, len: Thm) -> Result<()> {
        if len > self.len() || (len..self.len()).any(|i| self.rule(i).is_definition()) {
            return fail("cannot take back a definition");
        }
        self.rules.truncate(len as usize);
        self.ends.truncate(len as usize + 1);
        self.args.truncate(self.ends[len as usize]);
        self.hyps.truncate(len as usize);
        self.concls.truncate(len as usize);
        // often nobody adds more, and the proof is as large as the rest
        self.rules.shrink_to_fit();
        self.ends.shrink_to_fit();
        self.args.shrink_to_fit();
        self.hyps.shrink_to_fit();
        self.concls.shrink_to_fit();
        Ok(())
    }

    /// The arguments without later pairs for the same variable, so that callers
    /// can drop, reorder and compose pairs. The pairs left out must be right,
    /// too: HOL Light checks them all.
    fn distinct<'a>(&self, rule: Rule, args: &'a [u32]) -> Result<Cow<'a, [u32]>> {
        if !matches!(rule, Rule::Inst | Rule::InstType) || args.len().is_multiple_of(2) {
            return Ok(Cow::Borrowed(args));
        }
        let seen_before = |i: usize| (1..i).step_by(2).any(|j| args[j] == args[i]);
        if !(3..args.len()).step_by(2).any(seen_before) {
            return Ok(Cow::Borrowed(args));
        }
        let k = &self.terms;
        if rule == Rule::Inst && args[1..].chunks_exact(2).any(|p| !k.is_named(p[1]) || k.type_of(p[0]) != k.type_of(p[1])) {
            return fail("INST: bad substitution");
        }
        let kept = (1..args.len()).step_by(2).filter(|&i| !seen_before(i)).flat_map(|i| [args[i], args[i + 1]]);
        Ok(Cow::Owned(args[..1].iter().copied().chain(kept).collect()))
    }

    pub(crate) fn push(&mut self, rule: Rule, args: &[u32], hyps: Hyps, concl: Tm) -> Thm {
        assert!(self.rules.len() < u32::MAX as usize, "too many inferences");
        let i = self.len();
        self.rules.push(rule);
        self.args.extend_from_slice(args);
        self.ends.push(self.args.len());
        self.hyps.push(hyps);
        self.concls.push(concl);
        i
    }

    fn derive(&mut self, rule: Rule, args: &[u32]) -> Result<(Hyps, Tm)> {
        let k = &mut self.terms;
        if rule.terms(args).iter().any(|&t| !k.is_named(t)) {
            return fail("a term is not in named form");
        }
        let concl = |i: Thm| self.concls[i as usize];
        let hyps = |i: Thm| self.hyps[i as usize];
        match (rule, args) {
            (Rule::Refl, &[t]) => Ok((NO_HYPS, k.eq(t, t))),
            (Rule::Assume, &[p]) => {
                if k.type_of(p) != k.bool_ty {
                    return fail("ASSUME: not a proposition");
                }
                Ok((k.hyps_of(&[p]), p))
            }
            (Rule::Beta, &[t]) => {
                let Term::App { fun, arg } = k.term(t) else { return fail("BETA: not an application") };
                match k.term(fun) {
                    Term::Abs { var, body } if var == arg => Ok((NO_HYPS, k.eq(t, body))),
                    _ => fail("BETA: not of the form (\\v. b) v"),
                }
            }
            (Rule::EqMp, &[e, th]) => {
                let Some((l, r)) = k.dest_eq(concl(e)) else { return fail("EQ_MP: not an equation") };
                if !k.alpha_eq(l, concl(th)) {
                    return fail("EQ_MP: the left side is not the theorem");
                }
                Ok((k.hyps_union(hyps(e), hyps(th)), r))
            }
            (Rule::Trans, &[a, b]) => {
                let (Some((l, m)), Some((n, r))) = (k.dest_eq(concl(a)), k.dest_eq(concl(b))) else {
                    return fail("TRANS: not two equations");
                };
                if !k.alpha_eq(m, n) {
                    return fail("TRANS: the middle terms differ");
                }
                Ok((k.hyps_union(hyps(a), hyps(b)), k.eq(l, r)))
            }
            (Rule::Comb, &[f, x]) => {
                let (Some((f1, f2)), Some((x1, x2))) = (k.dest_eq(concl(f)), k.dest_eq(concl(x))) else {
                    return fail("MK_COMB: not two equations");
                };
                if !k.app_fits(f1, x1) {
                    return fail("MK_COMB: the types do not fit");
                }
                let (l, r) = (k.app(f1, x1), k.app(f2, x2));
                Ok((k.hyps_union(hyps(f), hyps(x)), k.eq(l, r)))
            }
            (Rule::Abs, &[v, th]) => {
                let Some((l, r)) = k.dest_eq(concl(th)) else { return fail("ABS: not an equation") };
                if !k.is_var(v) {
                    return fail("ABS: not a variable");
                }
                if k.hyps(hyps(th)).iter().any(|&h| k.is_free(v, h)) {
                    return fail("ABS: the variable is free in a hypothesis");
                }
                let (l, r) = (k.abs(v, l), k.abs(v, r));
                Ok((hyps(th), k.eq(l, r)))
            }
            (Rule::Deduct, &[a, b]) => {
                let (p, q) = (concl(a), concl(b));
                let (ap, aq) = (k.alpha(p), k.alpha(q));
                let g = k.hyps_remove(hyps(a), aq);
                let h = k.hyps_remove(hyps(b), ap);
                Ok((k.hyps_union(g, h), k.eq(p, q)))
            }
            (Rule::Inst, &[th, ref rest @ ..]) => {
                let mut ps = pairs(rest);
                if rest.len() % 2 != 0 || ps.iter().any(|p| !k.is_var(p.0) || k.type_of(p.0) != k.type_of(p.1)) {
                    return fail("INST: bad substitution");
                }
                let c = k.subst(&ps, concl(th));
                let mut h = hyps(th);
                if h != NO_HYPS {
                    for p in &mut ps {
                        p.1 = k.alpha(p.1);
                    }
                    h = k.hyps_subst(&ps, h);
                }
                Ok((h, c))
            }
            (Rule::InstType, &[th, ref rest @ ..]) => {
                let ps = pairs(rest);
                if rest.len() % 2 != 0 || ps.iter().any(|p| !k.is_type_var(p.0)) {
                    return fail("INST_TYPE: bad substitution");
                }
                let c = k.subst_types(&ps, concl(th));
                let h = match hyps(th) {
                    NO_HYPS => NO_HYPS,
                    h => k.hyps_subst_types(&ps, h),
                };
                Ok((h, c))
            }
            (Rule::TypeDefRep, &[a]) => match self.typedef_reps.get(&a) {
                Some(&c) => Ok((NO_HYPS, c)),
                None => fail("not a type definition"),
            },
            (Rule::Given, _) => fail("a given theorem follows from nothing"),
            (Rule::Axiom | Rule::Define | Rule::TypeDef, _) => fail("definitions have their own functions"),
            _ => fail("wrong number of arguments"),
        }
    }

    // ---- axioms and definitions ----

    /// Asserts `p`. Whoever reads a proof must look at its axioms.
    pub fn axiom(&mut self, p: Tm) -> Result<Thm> {
        if self.terms.type_of(p) != self.terms.bool_ty || !self.terms.is_named(p) {
            return fail("axiom: not a proposition");
        }
        Ok(self.push(Rule::Axiom, &[p], NO_HYPS, p))
    }

    /// States a theorem of another proof, in order to work on a part of that
    /// proof. A proof with such a line proves nothing by itself. No trace can
    /// contain it: the writer refuses it, and no reader knows it. `number` is
    /// for the caller, who has to know where the theorem comes from.
    pub fn given_from(&mut self, number: Thm, p: Tm, hyps: &[Tm]) -> Result<Thm> {
        let k = &mut self.terms;
        if hyps.iter().chain([&p]).any(|&t| k.type_of(t) != k.bool_ty || !k.is_named(t)) {
            return fail("given: not a proposition");
        }
        let h = k.hyps_of(hyps);
        let args: Vec<u32> = [number, p].into_iter().chain(hyps.iter().copied()).collect();
        Ok(self.push(Rule::Given, &args, h, p))
    }

    /// Defines a constant by `c = t`, where `c` is a variable whose name is
    /// new and `t` is closed.
    pub fn define(&mut self, eq: Tm) -> Result<Thm> {
        let k = &mut self.terms;
        if !k.is_named(eq) {
            return fail("definition: not in named form");
        }
        let Some((l, r)) = k.dest_eq(eq) else { return fail("definition: not an equation") };
        let Term::Var { name, ty } = k.term(l) else { return fail("definition: the left side is no variable") };
        let (mut free, mut vars, mut allowed) = (vec![], vec![], vec![]);
        let a = k.alpha(r);
        k.free_vars(a, &mut free);
        k.term_type_vars(r, &mut vars);
        k.type_vars(ty, &mut allowed);
        if !free.is_empty() {
            return fail("definition: not closed");
        }
        if vars.iter().any(|v| !allowed.contains(v)) {
            return fail("definition: type variables not in the constant's type");
        }
        if self.constants.contains_key(&name) {
            return fail("definition: the constant exists");
        }
        let c = k.constant_at(name, ty);
        let concl = k.eq(c, r);
        let i = self.push(Rule::Define, &[eq, name], NO_HYPS, concl);
        self.constants.insert(name, (ty, Some(i)));
        Ok(i)
    }

    /// Defines a type by `|- pred witness`. `names` is the name field of the
    /// trace format: `]type]abs]rep]`, and then `a]` for each type variable of
    /// `pred`, in order. `ty` is its type field, the type of the witness.
    pub fn type_def(&mut self, ty: Ty, pred: Tm, th: Thm, names: &str) -> Result<Thm> {
        let parts: Vec<&str> = names.split(']').collect();
        let &["", tn, an, rn, .., ""] = &parts[..] else { return fail("type definition: bad names") };
        let k = &mut self.terms;
        let (tn, an, rn) = (k.name(tn), k.name(an), k.name(rn));
        if an == rn || [an, rn].iter().any(|n| self.constants.contains_key(n)) || self.operators.contains_key(&tn) {
            return fail("type definition: a name is in use");
        }
        if self.hyps[th as usize] != NO_HYPS {
            return fail("type definition: the theorem has hypotheses");
        }
        let witness = match k.term(self.concls[th as usize]) {
            Term::App { fun, arg } if fun == pred => arg,
            _ => return fail("type definition: not a theorem about the predicate"),
        };
        let (mut free, mut vars) = (vec![], vec![]);
        let a = k.alpha(pred);
        k.free_vars(a, &mut free);
        if !free.is_empty() {
            return fail("type definition: not closed");
        }
        k.term_type_vars(pred, &mut vars);
        let var_name = |k: &Terms, v: Ty| match k.ty(v) {
            crate::Type::Var(n) => k.name_str(n).to_owned(),
            _ => unreachable!(),
        };
        vars.sort_by_key(|&v| var_name(k, v));
        if !parts[4..parts.len() - 1].iter().copied().eq(vars.iter().map(|&v| var_name(k, v))) {
            return fail("type definition: other type variables than in the predicate");
        }
        let rep_ty = k.type_of(witness);
        if ty != rep_ty {
            return fail("type definition: not the type of the witness");
        }
        let abs_ty = k.type_app(tn, &vars);
        let (to, from) = (k.fun_ty(rep_ty, abs_ty), k.fun_ty(abs_ty, rep_ty));
        let (abs, rep) = (k.constant_at(an, to), k.constant_at(rn, from));
        let (a, r) = (k.name("a"), k.name("r"));
        let (a, r) = (k.var(a, abs_ty), k.var(r, rep_ty));
        // abs (rep a) = a
        let ra = k.app(rep, a);
        let ara = k.app(abs, ra);
        let concl = k.eq(ara, a);
        // pred r = (rep (abs r) = r)
        let ar = k.app(abs, r);
        let rar = k.app(rep, ar);
        let (l, e) = (k.app(pred, r), k.eq(rar, r));
        let second = k.eq(l, e);

        let s = self.typedef_names.len() as u32;
        self.typedef_names.push(names.into());
        let i = self.push(Rule::TypeDef, &[ty, pred, th, s], NO_HYPS, concl);
        self.typedef_reps.insert(i, second);
        self.operators.insert(tn, (vars.len() as u32, Some(i)));
        self.constants.insert(an, (to, Some(i)));
        self.constants.insert(rn, (from, Some(i)));
        Ok(i)
    }

    /// The second theorem of the type definition `a`.
    pub fn type_def_rep(&mut self, a: Thm) -> Result<Thm> {
        self.infer(Rule::TypeDefRep, &[a])
    }
}

fn pairs(flat: &[u32]) -> Vec<(u32, u32)> {
    flat.chunks_exact(2).map(|p| (p[0], p[1])).collect()
}

fn flat(th: Thm, pairs: &[(u32, u32)]) -> Vec<u32> {
    std::iter::once(th).chain(pairs.iter().flat_map(|p| [p.0, p.1])).collect()
}

/// Have both lists the same pairs? Their lengths must be equal, and no first
/// part may be twice in one list. Says no for long lists in another order.
fn same_pairs(a: &[u32], b: &[u32]) -> bool {
    b.len() <= 64 && b.chunks_exact(2).all(|p| a.chunks_exact(2).any(|q| p == q))
}
