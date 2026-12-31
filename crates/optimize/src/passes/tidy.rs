//! Copies a proof through the smart constructors: drops TRANS and EQ_MP
//! with REFL, cuts that are not used and INST pairs without effect, and
//! proves every sequent once. Linear. Also the smallest example of a pass.

use crate::outline::Outline;
use crate::pass::{Context, Pass};
use crate::rebuild::{Copy, Rebuild};
use inspect::{Proof, Result};

pub struct Tidy;

impl Pass for Tidy {
    fn name(&self) -> &'static str {
        "tidy"
    }
    fn about(&self) -> &'static str {
        "drops steps without effect and repeated theorems; helps every proof, but other passes include it"
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let (new, counts) = Rebuild::new(p).finish(&mut Copy, o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}
