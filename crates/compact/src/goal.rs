//! What is known about a theorem before its proof is read.

use crate::recent::{self, Index, Recent};
use inspect::util::FastMap;
use inspect::{Error, Proof, Result, Term, Thm, Tm};

/// What is known about a theorem before its proof is read. All terms but the
/// one in `Form` are exact: they have the bound names of the theorem.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Goal {
    /// nothing
    Any,
    /// |- t = ..
    Left(Tm),
    /// |- .. = t
    Right(Tm),
    /// |- t
    Whole(Tm),
    /// The conclusion as a nameless term, for a goal that comes from a
    /// hypothesis with bound variables: the kernel does not keep their names.
    /// Only `.` can use it. All other rules act as if nothing was known, so
    /// a replay never depends on a choice of names.
    Form(Tm),
}

/// The kinds of goals.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Mode {
    Any,
    Left,
    Right,
    Whole,
    Form,
}

/// The part of a conclusion by which a theorem is looked up: a side of an
/// equation, or a statement that is no equation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Side {
    Left,
    Right,
    Statement,
}

impl Goal {
    pub fn mode(self) -> Mode {
        match self {
            Goal::Any => Mode::Any,
            Goal::Left(_) => Mode::Left,
            Goal::Right(_) => Mode::Right,
            Goal::Whole(_) => Mode::Whole,
            Goal::Form(_) => Mode::Form,
        }
    }

    /// The goal for a theorem that proves a hypothesis or premise `t`, which
    /// may be nameless.
    pub fn statement(p: &Proof, t: Tm) -> Goal {
        if p.is_named(t) {
            Goal::Whole(t)
        } else {
            Goal::Form(t)
        }
    }

    /// What rules other than `.` know.
    pub fn exact(self) -> Goal {
        match self {
            Goal::Form(_) => Goal::Any,
            g => g,
        }
    }

    /// Does the conclusion agree with the goal? Up to bound names only if
    /// the goal does not tell them.
    pub fn agrees(self, p: &mut Proof, concl: Tm) -> bool {
        match self {
            Goal::Any => true,
            Goal::Left(t) => p.dest_eq(concl).is_some_and(|e| e.0 == t),
            Goal::Right(t) => p.dest_eq(concl).is_some_and(|e| e.1 == t),
            Goal::Whole(t) => concl == t,
            Goal::Form(t) => p.alpha(concl) == t,
        }
    }

    /// The part of the goal by which a theorem is looked up.
    pub fn key(self, p: &Proof) -> Option<(Side, Tm)> {
        Some(match self {
            Goal::Any => return None,
            Goal::Left(t) => (Side::Left, t),
            Goal::Right(t) => (Side::Right, t),
            Goal::Whole(t) | Goal::Form(t) => match p.dest_eq(t) {
                Some((l, _)) => (Side::Left, l),
                None => (Side::Statement, t),
            },
        })
    }
}

/// Finds theorems by their [`Side`]: among the last theorems that were
/// evaluated, and among all that have a number. For each side it knows the
/// latest theorem of both kinds. A side with bound variables is a key twice,
/// as it is and as a nameless term.
pub struct Known {
    recent: Recent,
    /// For each side and term, the last slot written for that key, or u32::MAX.
    last: [Index; 3],
    numbered: [FastMap<Tm, Thm>; 3],
}

impl Known {
    /// The compact header encodes the window size in 32 bits.
    pub fn new(size: usize) -> Known {
        Known { recent: recent::empty(size), last: Default::default(), numbered: Default::default() }
    }

    fn keys(p: &mut Proof, i: Thm) -> impl Iterator<Item = (Side, Tm)> {
        let c = p.concl(i);
        let sides = match p.dest_eq(c) {
            Some((l, r)) => [Some((Side::Left, l)), Some((Side::Right, r))],
            None => [Some((Side::Statement, c)), None],
        };
        let forms = sides.map(|x| x.map(|(s, t)| (s, p.alpha(t))).filter(|_| x.is_some_and(|x| !p.is_nameless(x.1))));
        sides.into_iter().chain(forms).flatten()
    }

    /// Theorem `i` was evaluated.
    pub fn note(&mut self, p: &mut Proof, i: Thm) {
        let Some(slot) = self.recent.note(i) else { return };
        for (side, t) in Self::keys(p, i) {
            self.last[side as usize].put(t, slot, p.term_count());
        }
    }

    /// Theorem `i` got a number.
    pub fn number(&mut self, p: &mut Proof, i: Thm) {
        for (side, t) in Self::keys(p, i) {
            self.numbered[side as usize].insert(t, i);
        }
    }

    /// A theorem that proves the goal.
    pub fn find(&self, p: &mut Proof, goal: Goal) -> Option<Thm> {
        self.find_recent(p, goal).or_else(|| {
            let (side, t) = goal.key(p)?;
            let i = *self.numbered[side as usize].get(&t)?;
            goal.agrees(p, p.concl(i)).then_some(i)
        })
    }

    /// The same among the recent theorems only.
    pub fn find_recent(&self, p: &mut Proof, goal: Goal) -> Option<Thm> {
        let (side, t) = goal.key(p)?;
        let slot = self.last[side as usize].slot(t);
        let i = self.recent.get(slot)?;
        // Reusing a slot can leave an old key pointing here. If the new
        // conclusion agrees, it also wrote this key when it was inserted.
        goal.agrees(p, p.concl(i)).then_some(i)
    }
}

/// `f x`, checked.
pub fn apply(p: &mut Proof, f: Tm, x: Tm) -> Result<Tm> {
    if !p.app_fits(f, x) {
        return Err("the types of an application do not fit".into());
    }
    Ok(p.app(f, x))
}

/// `l = r`, checked.
pub fn equation(p: &mut Proof, l: Tm, r: Tm) -> Result<Tm> {
    if p.type_of(l) != p.type_of(r) {
        return Err("the types of an equation do not fit".into());
    }
    Ok(p.eq(l, r))
}

pub fn sides(p: &Proof, t: Tm) -> Result<(Tm, Tm)> {
    p.dest_eq(t).ok_or(Error::from("an equation is expected"))
}

pub fn dest_app(p: &Proof, t: Tm) -> Result<(Tm, Tm)> {
    match p.term(t) {
        Term::App { fun, arg } => Ok((fun, arg)),
        _ => Err("an application is expected".into()),
    }
}

pub fn dest_abs(p: &Proof, t: Tm) -> Result<(Tm, Tm)> {
    match p.term(t) {
        Term::Abs { var, body } => Ok((var, body)),
        _ => Err("an abstraction is expected".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_theorems_are_found_by_both_sides_and_forgotten() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let v: Vec<Tm> = (0..6)
            .map(|i| {
                let n = p.name(&format!("v{i}"));
                p.var(n, b)
            })
            .collect();
        let mut equation = |i: usize, j: usize| {
            let t = p.eq(v[i], v[j]);
            p.assume(t).unwrap()
        };
        let (a, c, d) = (equation(0, 1), equation(0, 2), equation(3, 4));
        let mut k = Known::new(2);
        k.note(&mut p, a);
        assert_eq!(k.find(&mut p, Goal::Left(v[0])), Some(a));
        assert_eq!(k.find(&mut p, Goal::Right(v[1])), Some(a));
        k.note(&mut p, c);
        // the latest one has the left side; the older is still there
        assert_eq!(k.find(&mut p, Goal::Left(v[0])), Some(c));
        assert_eq!(k.find(&mut p, Goal::Right(v[1])), Some(a));
        let whole = p.concl(a);
        assert_eq!(k.find(&mut p, Goal::Whole(whole)), None);
        k.number(&mut p, a);
        assert_eq!(k.find(&mut p, Goal::Whole(whole)), Some(a));
        k.note(&mut p, d);
        k.note(&mut p, d);
        assert_eq!(k.find(&mut p, Goal::Right(v[2])), None);
        assert_eq!(k.find(&mut p, Goal::Left(v[0])), Some(a));
        assert_eq!(k.find(&mut p, Goal::Any), None);
        // an equation as a statement is not one of its sides
        let e = p.eq(whole, whole);
        assert_eq!(k.find(&mut p, Goal::Left(whole)), None);
        assert_eq!(k.find(&mut p, Goal::Whole(e)), None);
    }

    #[test]
    fn bound_names_matter_unless_the_goal_does_not_tell_them() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let (x, y) = (p.name("x"), p.name("y"));
        let (x, y) = (p.var(x, b), p.var(y, b));
        let (f, g) = (p.abs(x, x), p.abs(y, y));
        let i = p.refl(f).unwrap();
        let mut k = Known::new(8);
        k.note(&mut p, i);
        assert_eq!(k.find(&mut p, Goal::Left(f)), Some(i));
        assert_eq!(k.find(&mut p, Goal::Left(g)), None);
        let form = p.eq(f, g);
        let form = p.alpha(form);
        assert_eq!(Goal::statement(&p, form), Goal::Form(form));
        assert_eq!(k.find(&mut p, Goal::Form(form)), Some(i));
        assert_eq!(Goal::Form(form).exact(), Goal::Any);
    }
}
