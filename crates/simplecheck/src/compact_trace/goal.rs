//! Information a parent expression supplies about a premise.

use crate::kernel::{Proof, Tm};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Goal {
    Any,
    Left(Tm),
    Right(Tm),
    Whole(Tm),
    // The conclusion up to alpha-equivalence. Only recall can use this.
    Form(Tm),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
    Statement,
}

impl Goal {
    pub fn statement(p: &Proof, term: Tm) -> Self {
        if p.is_named(term) {
            Self::Whole(term)
        } else {
            Self::Form(term)
        }
    }

    pub fn exact(self) -> Self {
        if matches!(self, Self::Form(_)) {
            Self::Any
        } else {
            self
        }
    }

    pub fn agrees(self, p: &mut Proof, conclusion: Tm) -> bool {
        match self {
            Self::Any => true,
            Self::Left(t) => p.dest_eq(conclusion).is_some_and(|(l, _)| t == l),
            Self::Right(t) => p.dest_eq(conclusion).is_some_and(|(_, r)| t == r),
            Self::Whole(t) => t == conclusion,
            Self::Form(t) => t == p.alpha(conclusion),
        }
    }

    pub fn key(self, p: &Proof) -> Option<(Side, Tm)> {
        Some(match self {
            Self::Any => return None,
            Self::Left(t) => (Side::Left, t),
            Self::Right(t) => (Side::Right, t),
            Self::Whole(t) | Self::Form(t) => p.dest_eq(t).map_or((Side::Statement, t), |(l, _)| (Side::Left, l)),
        })
    }
}
