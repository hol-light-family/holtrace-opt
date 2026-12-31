//! Conversion from and to HOLTrace-c, see the crate `compact`.

use crate::outline::Outline;
use crate::pipeline::State;
use crate::theory::{theory, Theory};
use crate::trace::prune::NO_NAMES;
use inspect::Result;

/// Replays a HOLTrace-c file. The state holds all inferences that its named
/// theorems need, ready to be written as an ordinary trace.
pub fn expand(data: &[u8]) -> Result<State> {
    let r = compact::replay::inspect_proof(data)?;
    if r.named.is_empty() {
        return Err(NO_NAMES.into());
    }
    State::new(&r.proof, &Outline { named: r.named, ..Outline::default() })
}

/// Writes a proof as a HOLTrace-c file, and says what the file has to say.
/// The translator is not trusted: give the finished file to [`compare`].
pub fn compact(s: State) -> Result<(Vec<u8>, Theory)> {
    let State { mut proof, outline, .. } = s;
    let said = theory(&proof, &outline.named);
    let (proof, named) = compact::rename::rename(&mut proof, &outline.named).unwrap_or((proof, outline.named));
    Ok((compact::translate::candidate(proof, &named)?, said))
}

/// Replays a HOLTrace-c file. Fails if it does not say this.
pub fn compare(file: &[u8], said: &Theory) -> Result<()> {
    let r = compact::replay::inspect_proof(file)
        .map_err(|e| format!("internal error: the output does not replay ({e}); nothing is written"))?;
    match theory(&r.proof, &r.named).difference(said) {
        Some(d) => Err(format!("internal error: the output says something else ({d}); nothing is written").into()),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{assert_same_theorems, logic::random_deduction, random_proof};
    use inspect::util::with_big_stack;

    fn round_trip(proof: inspect::Proof, outline: Outline) {
        let s = State::new(&proof, &outline).unwrap();
        let (file, said) = compact(s.clone()).unwrap();
        compare(&file, &said).unwrap();
        assert_same_theorems(&s, &expand(&file).unwrap());
    }

    #[test]
    fn a_wrong_file_is_found() {
        let (p, o) = random_proof(1, 150);
        let (file, said) = compact(State::new(&p, &o).unwrap()).unwrap();
        let error = |file: &[u8]| compare(file, &said).unwrap_err().to_string();
        let renamed = [&file[..file.len() - 1], b"x\n"].concat();
        assert!(error(&renamed).contains("says something else"));
        assert!(error(&file[..file.len() - 1]).contains("does not replay"));
        assert!(error(b"").contains("does not replay"));
    }

    #[test]
    fn variables_can_be_renamed() {
        for seed in 0..300 {
            for (mut p, o) in [random_proof(seed, 150), random_deduction(seed, 60)] {
                let before = State::new(&p, &o).unwrap();
                let (q, named) = compact::rename::rename(&mut p, &o.named).unwrap();
                assert_eq!(q.len(), p.len());
                let after = State::new(&q, &Outline { named, ..Outline::default() }).unwrap();
                assert_same_theorems(&before, &after);
            }
        }
    }

    #[test]
    fn random_proofs_survive_the_round_trip() {
        with_big_stack(|| {
            for seed in 0..300 {
                let (p, o) = random_proof(seed, 150);
                round_trip(p, o);
            }
        });
    }

    #[test]
    fn random_deductions_survive_the_round_trip() {
        with_big_stack(|| {
            for seed in 0..300 {
                let (p, o) = random_deduction(seed, 60);
                round_trip(p, o);
            }
        });
    }
}
