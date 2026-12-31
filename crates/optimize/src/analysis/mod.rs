//! What several passes need to know about a proof.

mod dominators;
mod equations;
mod index;
mod logic;

pub use dominators::Dominators;
pub use equations::{trivial_equations, Conv, Oriented};
pub use index::{Budget, Index, Instance, Matcher};
pub use logic::{Lemmas, Logic, Shape};

use crate::outline::Outline;
use crate::rebuild::dest_cut;
use inspect::Proof;

/// How often each theorem is used, as a premise or as a named theorem. A cut
/// `EQ_MP (DEDUCT_ANTISYM lemma th) lemma` mentions its lemma twice, but it
/// would be given up as a whole, so this counts as one use.
pub fn uses(p: &Proof, o: &Outline) -> Vec<u32> {
    let mut n = vec![0; p.len() as usize];
    for i in 0..p.len() {
        for &j in o.premises(p, i) {
            n[j as usize] += 1;
        }
        if let Some((lemma, _)) = dest_cut(p, i) {
            if p.arg(p.arg(i, 0), 0) == lemma {
                n[lemma as usize] -= 1;
            }
        }
    }
    for (i, _) in &o.named {
        n[*i as usize] += 1;
    }
    n
}

/// Who needs what, for a compact proof. Definitions are results like the named
/// theorems, because terms need them, not inferences.
pub fn dominators(p: &Proof, o: &Outline) -> Dominators {
    let definitions = (0..p.len()).filter(|&i| p.rule(i).is_definition());
    let results = definitions.chain(o.named.iter().map(|x| x.0));
    Dominators::new(p.len() as usize, results, |i, f| o.premises(p, i).iter().for_each(|&j| f(j)))
}
