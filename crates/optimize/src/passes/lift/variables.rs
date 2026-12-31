//! Which variables may have the same name.
//!
//! The *piece* of an open theorem consists of all inferences connected to it
//! by direct use, without INST in between. A variable has one meaning
//! throughout a piece, and in different pieces the same name means different
//! variables. So the plan works with unique variables, one for each pair of
//! a piece and a name.
//!
//! When inferences of two pieces are joined, the pieces become one, and
//! some of their variables are identified, always one of the first piece
//! with one of the second. Two variables of the same piece stay different,
//! so no theorem gets more special. At the end every class of identified
//! variables gets a name that is free in its piece. Pieces with named
//! theorems and the like are *fixed*: they keep their names.

use inspect::util::{Bits, FastMap, FastSet};
use inspect::{Proof, Term, Thm, Tm};

/// A unique variable.
pub type Var = u32;

struct VarInfo {
    piece: Thm,
    original: Tm,
    /// a variable with a name of its own
    unique: Tm,
    name: Option<Tm>,
}

pub struct Variables {
    vars: Vec<VarInfo>,
    /// identified variables
    classes: Classes,
    by_original: FastMap<(Thm, Tm), Var>,
    by_unique: FastMap<Tm, Var>,
    /// the piece of each inference, and which pieces were joined
    pieces: Classes,
    joined: Classes,
    fixed: Bits,
    /// the variables of fixed pieces, by joined piece
    fixed_vars: FastMap<Thm, Vec<Var>>,
    unique_terms: FastMap<(Thm, Tm), Tm>,
    renamed: FastMap<Tm, Tm>,
    /// names in use in each piece, and how many were made up
    taken: FastMap<Thm, FastSet<Tm>>,
    made_up: FastMap<Thm, u32>,
}

/// Union-find.
pub struct Classes(Vec<u32>);

impl Classes {
    pub fn new(n: u32) -> Self {
        Classes((0..n).collect())
    }
    pub fn find(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x {
            let up = self.0[self.0[x as usize] as usize];
            self.0[x as usize] = up;
            x = up;
        }
        x
    }
    /// The class of `a` joins that of `b`, whose representative stays.
    pub fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        self.0[a as usize] = b;
    }
}

/// Classes of variables that would have to be the same: one of a first piece
/// with one of a second piece.
pub type Pairs = Vec<(Var, Var)>;

impl Variables {
    /// `pieces`: a class for each inference; `fixed`: by its representative.
    pub fn new(pieces: Classes, fixed: Bits) -> Self {
        Variables {
            vars: vec![],
            classes: Classes(vec![]),
            by_original: FastMap::default(),
            by_unique: FastMap::default(),
            joined: Classes::new(pieces.0.len() as u32),
            pieces,
            fixed,
            fixed_vars: FastMap::default(),
            unique_terms: FastMap::default(),
            renamed: FastMap::default(),
            taken: FastMap::default(),
            made_up: FastMap::default(),
        }
    }

    /// The piece of an inference, before joining.
    pub fn piece(&mut self, i: Thm) -> Thm {
        self.pieces.find(i)
    }
    /// The piece that a piece now belongs to.
    pub fn joined(&mut self, piece: Thm) -> Thm {
        self.joined.find(piece)
    }
    pub fn is_fixed(&self, piece: Thm) -> bool {
        self.fixed.get(piece)
    }
    pub fn unique(&self, v: Var) -> Tm {
        self.vars[v as usize].unique
    }
    pub fn class(&mut self, v: Var) -> Var {
        self.classes.find(v)
    }
    pub fn of_unique(&self, t: Tm) -> Option<Var> {
        self.by_unique.get(&t).copied()
    }

    /// The unique variable for `x` in a piece.
    pub fn var(&mut self, p: &mut Proof, piece: Thm, x: Tm) -> Var {
        if let Some(&v) = self.by_original.get(&(piece, x)) {
            return v;
        }
        let v = self.vars.len() as Var;
        let n = p.name(&format!("_{v}"));
        let unique = p.var(n, p.type_of(x));
        self.vars.push(VarInfo { piece, original: x, unique, name: None });
        self.classes.0.push(v);
        self.by_original.insert((piece, x), v);
        self.by_unique.insert(unique, v);
        if self.fixed.get(piece) {
            let joined = self.joined.find(piece);
            self.fixed_vars.entry(joined).or_default().push(v);
        }
        v
    }

    /// A nameless term of a piece with unique variables.
    pub fn unique_term(&mut self, p: &mut Proof, piece: Thm, t: Tm) -> Tm {
        if !p.has_vars(t) {
            return t;
        }
        if let Term::Var { .. } = p.term(t) {
            let v = self.var(p, piece, t);
            return self.unique(v);
        }
        if let Some(&u) = self.unique_terms.get(&(piece, t)) {
            return u;
        }
        let u = match p.term(t) {
            Term::App { fun, arg } => {
                let (f, x) = (self.unique_term(p, piece, fun), self.unique_term(p, piece, arg));
                p.app(f, x)
            }
            Term::Lam { ty, body } => {
                let b = self.unique_term(p, piece, body);
                p.lam(ty, b)
            }
            _ => t,
        };
        self.unique_terms.insert((piece, t), u);
        u
    }

    // ---- identification ----

    /// Can the pairs of variables be identified, which joins the pieces `a`
    /// and `b`?
    pub fn compatible(&mut self, a: Thm, b: Thm, pairs: &Pairs) -> bool {
        /// more combinations of fixed names are not checked but refused
        const MOST: usize = 4000;
        if a == b {
            return pairs.is_empty();
        }
        let (mut to, mut from) = (FastMap::default(), FastMap::default());
        for &(x, y) in pairs {
            let (px, py) = (self.vars[x as usize].piece, self.vars[y as usize].piece);
            if self.joined(px) != a || self.joined(py) != b {
                return false;
            }
            if *to.entry(x).or_insert(y) != y || *from.entry(y).or_insert(x) != x {
                return false;
            }
            if self.has_fixed_name(x) && self.has_fixed_name(y) && self.original(x) != self.original(y) {
                return false;
            }
        }
        // fixed variables with the same name must become the same
        let get = |s: &Self, p| s.fixed_vars.get(&p).cloned().unwrap_or_default();
        let (fa, fb) = (get(self, a), get(self, b));
        if fa.len() * fb.len() > MOST {
            return false;
        }
        for &x in &fa {
            for &y in &fb {
                if self.original(x) == self.original(y) {
                    let (x, y) = (self.class(x), self.class(y));
                    if x != y && to.get(&x) != Some(&y) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Joins piece `a` with `b` and identifies the pairs, which must be
    /// compatible.
    pub fn join(&mut self, a: Thm, b: Thm, pairs: &Pairs) {
        for &(x, y) in pairs {
            let (x, y) = (self.class(x), self.class(y));
            // the representative has the fixed name, if there is one
            if self.has_fixed_name(x) {
                self.classes.union(y, x);
            } else {
                self.classes.union(x, y);
            }
        }
        if a != b {
            self.joined.union(a, b);
            if let Some(moved) = self.fixed_vars.remove(&a) {
                self.fixed_vars.entry(b).or_default().extend(moved);
            }
        }
    }

    /// For the representative of a class.
    fn has_fixed_name(&self, class: Var) -> bool {
        self.fixed.get(self.vars[class as usize].piece)
    }
    fn original(&self, v: Var) -> Tm {
        self.vars[v as usize].original
    }

    // ---- names, when the plan is complete ----

    /// Every class keeps a name of one of its members if possible.
    pub fn choose_names(&mut self, p: &mut Proof) -> Result<(), &'static str> {
        let n = self.vars.len() as Var;
        for v in 0..n {
            if self.has_fixed_name(v) && self.class(v) == v {
                let (x, piece) = (self.original(v), self.vars[v as usize].piece);
                let piece = self.joined(piece);
                if !self.taken.entry(piece).or_default().insert(x) {
                    return Err("two fixed variables with one name");
                }
                self.vars[v as usize].name = Some(x);
            }
        }
        for v in 0..n {
            let class = self.class(v);
            if self.vars[class as usize].name.is_none() {
                let piece = self.vars[class as usize].piece;
                let piece = self.joined(piece);
                let x = self.original(v);
                if self.taken.entry(piece).or_default().insert(x) {
                    self.vars[class as usize].name = Some(x);
                }
            }
        }
        for v in 0..n {
            self.name(p, v);
        }
        Ok(())
    }

    /// The final variable for a unique one.
    pub fn name(&mut self, p: &mut Proof, v: Var) -> Tm {
        let class = self.class(v);
        if let Some(x) = self.vars[class as usize].name {
            return x;
        }
        let VarInfo { piece, original, .. } = self.vars[class as usize];
        let piece = self.joined(piece);
        let taken = self.taken.entry(piece).or_default();
        let mut x = original;
        while !taken.insert(x) {
            let i = self.made_up.entry(piece).or_default();
            let n = p.name(&format!("x{i}"));
            *i += 1;
            x = p.var(n, p.type_of(original));
        }
        self.vars[class as usize].name = Some(x);
        x
    }

    /// A term with unique variables gets the final ones.
    pub fn rename(&mut self, p: &mut Proof, t: Tm) -> Tm {
        if !p.has_vars(t) {
            return t;
        }
        if let Some(v) = self.of_unique(t) {
            return self.name(p, v);
        }
        if let Some(&r) = self.renamed.get(&t) {
            return r;
        }
        let r = match p.term(t) {
            Term::App { fun, arg } => {
                let (f, x) = (self.rename(p, fun), self.rename(p, arg));
                p.app(f, x)
            }
            Term::Lam { ty, body } => {
                let b = self.rename(p, body);
                p.lam(ty, b)
            }
            _ => t,
        };
        self.renamed.insert(t, r);
        r
    }

    /// A named term of the original inference `i` with the final variables.
    pub fn rename_original(&mut self, p: &mut Proof, i: Thm, t: Tm) -> Tm {
        let piece = self.piece(i);
        let mut free = vec![];
        let nameless = p.alpha(t);
        p.free_vars(nameless, &mut free);
        let mut pairs = vec![];
        for x in free {
            let v = self.var(p, piece, x);
            let y = self.name(p, v);
            if x != y {
                pairs.push((x, y));
            }
        }
        if pairs.is_empty() {
            t
        } else {
            p.subst(&pairs, t)
        }
    }
}

/// Which variables have to be identified to make `a` and `b` equal? Adds
/// pairs of classes; false if they differ in more than variables.
pub fn unify(p: &Proof, vars: &mut Variables, a: Tm, b: Tm, pairs: &mut Pairs) -> bool {
    fn go(p: &Proof, vars: &mut Variables, a: Tm, b: Tm, pairs: &mut Pairs, seen: &mut FastSet<(Tm, Tm)>) -> bool {
        if a == b {
            return true;
        }
        if !p.has_vars(a) || !p.has_vars(b) {
            return false;
        }
        match (p.term(a), p.term(b)) {
            (Term::Var { ty, .. }, Term::Var { ty: y, .. }) => {
                let (Some(v), Some(w)) = (vars.of_unique(a), vars.of_unique(b)) else { return false };
                let (v, w) = (vars.class(v), vars.class(w));
                if v != w {
                    pairs.push((v, w));
                }
                ty == y
            }
            (Term::App { fun, arg }, Term::App { fun: f, arg: x }) => {
                !seen.insert((a, b)) || go(p, vars, fun, f, pairs, seen) && go(p, vars, arg, x, pairs, seen)
            }
            (Term::Lam { ty, body }, Term::Lam { ty: y, body: c }) => ty == y && go(p, vars, body, c, pairs, seen),
            _ => false,
        }
    }
    go(p, vars, a, b, pairs, &mut FastSet::default())
}
