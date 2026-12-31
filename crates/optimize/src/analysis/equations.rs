//! Equations that are put together from other equations.

use inspect::util::Bits;
use inspect::{Proof, Rule, Thm};

/// A theorem `a = b`, or the same with its sides exchanged.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Oriented {
    pub thm: Thm,
    pub flipped: bool,
}

impl Oriented {
    pub fn plain(thm: Thm) -> Self {
        Oriented { thm, flipped: false }
    }
    pub fn flipped(thm: Thm) -> Self {
        Oriented { thm, flipped: true }
    }
}

/// The theorems `t = t`, up to alpha-equivalence.
pub fn trivial_equations(p: &mut Proof) -> Bits {
    let mut trivial = Bits::new(p.len() as usize);
    for i in 0..p.len() {
        if let Some((l, r)) = p.dest_eq(p.concl(i)) {
            if p.alpha_eq(l, r) {
                trivial.set(i);
            }
        }
    }
    trivial
}

/// `EQ_MP` with a congruence of `=`, the way `SYM` and `CONV_RULE` are made:
/// from `th: a = b` by `left: a = c` and `right: b = d` to `c = d`. None is a
/// side that stays.
pub struct Conv {
    pub left: Option<Thm>,
    pub th: Thm,
    pub right: Option<Thm>,
}

impl Conv {
    /// Reads theorem `i` in this way.
    pub fn dest(p: &Proof, trivial: &Bits, i: Thm) -> Option<Conv> {
        if p.rule(i) != Rule::EqMp {
            return None;
        }
        let (e, th) = (p.arg(i, 0), p.arg(i, 1));
        if p.rule(e) != Rule::Comb || p.dest_eq(p.concl(th)).is_none() {
            return None;
        }
        // e: ((=) a) b = ((=) c) d, from f: (=) a = (=) c
        let changes = |i: Thm| (!trivial.get(i)).then_some(i);
        let (f, right) = (p.arg(e, 0), changes(p.arg(e, 1)));
        if p.rule(f) == Rule::Comb && trivial.get(p.arg(f, 0)) {
            return Some(Conv { left: changes(p.arg(f, 1)), th, right });
        }
        trivial.get(f).then_some(Conv { left: None, th, right })
    }

    /// The equations that give `c = d` by `TRANS`, or `d = c` if `flip`.
    pub fn chain(&self, flip: bool) -> Vec<Oriented> {
        let left = self.left.map(|thm| Oriented { thm, flipped: !flip });
        let right = self.right.map(|thm| Oriented { thm, flipped: flip });
        let th = Oriented { thm: self.th, flipped: flip };
        let (first, last) = if flip { (right, left) } else { (left, right) };
        first.into_iter().chain([th]).chain(last).collect()
    }
}
