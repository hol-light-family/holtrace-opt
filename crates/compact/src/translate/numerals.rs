//! Finds how a proof writes numbers: as chains f (g (f (.. c))) of two
//! functions for the binary digits on a constant for the empty numeral. No
//! names are built in; the most frequent such chains win.

use inspect::util::{FastMap, NONE};
use inspect::{Proof, Term, Tm};
use std::cmp::Reverse;

pub struct Numerals {
    /// the functions for the digits 0 and 1, and the empty numeral
    pub digits: [Tm; 3],
    /// for each term, how many digits it has; 0 if it is no numeral
    length: Vec<u32>,
}

/// `f x` for a constant f from a type to itself.
fn digit_of(p: &Proof, t: Tm) -> Option<(Tm, Tm)> {
    match p.term(t) {
        Term::App { fun, arg } if matches!(p.term(fun), Term::Const { .. }) && p.type_of(arg) == p.type_of(t) => Some((fun, arg)),
        _ => None,
    }
}

impl Numerals {
    /// None if there are none. Cost: linear in the number of terms.
    pub fn find(p: &Proof) -> Option<Numerals> {
        let n = p.term_count();
        // the constant at the end of each chain, and how often each function
        // occurs in the chains on this constant
        let mut end = vec![NONE; n];
        let mut functions: FastMap<Tm, FastMap<Tm, u32>> = FastMap::default();
        for t in 0..n as Tm {
            if let Term::Const { .. } = p.term(t) {
                end[t as usize] = t;
            } else if let Some((f, x)) = digit_of(p, t) {
                let c = end[x as usize];
                end[t as usize] = c;
                if c != NONE {
                    *functions.entry(c).or_default().entry(f).or_default() += 1;
                }
            }
        }
        let mut candidates: Vec<(u32, Tm, Vec<Tm>)> = functions
            .into_iter()
            .map(|(c, fs)| {
                let mut v: Vec<(Reverse<u32>, Tm)> = fs.into_iter().map(|(f, n)| (Reverse(n), f)).collect();
                v.sort_unstable();
                v.truncate(5);
                (v.iter().map(|x| x.0 .0).sum(), c, v.into_iter().map(|x| x.1).collect())
            })
            .collect();
        candidates.sort_by_key(|x| (Reverse(x.0), x.1));
        candidates.truncate(3);

        // of the most used functions, the pair that builds the most terms; the
        // innermost digit of a numeral is 1
        let mut best = (0, [NONE; 3]);
        let mut innermost = vec![NONE; n];
        for (_, c, fs) in &candidates {
            let chain: Vec<(Tm, Tm, Tm)> =
                (0..n as Tm).filter(|&t| end[t as usize] == *c).filter_map(|t| digit_of(p, t).map(|(f, x)| (t, f, x))).collect();
            for j in 1..fs.len() {
                for i in 0..j {
                    let mut count = [0u32; 2];
                    for &(t, f, x) in &chain {
                        let last = if x == *c { f } else { innermost[x as usize] };
                        let last = if f == fs[i] || f == fs[j] { last } else { NONE };
                        innermost[t as usize] = last;
                        count[0] += (last == fs[i]) as u32;
                        count[1] += (last == fs[j]) as u32;
                    }
                    let (one, zero) = if count[0] >= count[1] { (fs[i], fs[j]) } else { (fs[j], fs[i]) };
                    if count[0] + count[1] > best.0 {
                        best = (count[0] + count[1], [zero, one, *c]);
                    }
                }
            }
        }
        let (count, digits) = best;
        if count == 0 {
            return None;
        }
        let [zero, one, empty] = digits;
        let mut length = vec![0; n];
        for t in 0..n as Tm {
            if let Some((f, x)) = digit_of(p, t).filter(|d| d.0 == zero || d.0 == one) {
                length[t as usize] = match length[x as usize] {
                    0 => (x == empty && f == one) as u32,
                    n => n + 1,
                };
            }
        }
        Some(Numerals { digits, length })
    }

    pub fn length(&self, t: Tm) -> u32 {
        self.length.get(t as usize).copied().unwrap_or(0)
    }

    /// The lowest digits of a numeral as a number, at most 30, and the rest.
    pub fn low_digits(&self, p: &Proof, mut t: Tm) -> (u32, Tm) {
        let [_, one, empty] = self.digits;
        let mut n = 0;
        for i in 0..30 {
            let Some((f, x)) = digit_of(p, t).filter(|_| t != empty) else { break };
            n |= ((f == one) as u32) << i;
            t = x;
        }
        (n, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numerals_are_found_without_names() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let bb = p.fun_ty(b, b);
        // constants made up for the test: define them by closed terms
        let mut define = |s: &str, ty| {
            let (n, x) = (p.name(s), p.name("x"));
            let (c, x) = (p.var(n, ty), p.var(x, b));
            let id = p.abs(x, x);
            let t = if ty == b { p.eq(id, id) } else { id };
            let e = p.eq(c, t);
            let i = p.define(e).unwrap();
            p.dest_eq(p.concl(i)).unwrap().0
        };
        let (empty, zero, one, other) = (define("e", b), define("z", bb), define("o", bb), define("f", bb));
        let number = |p: &mut Proof, n: u32| {
            let mut t = empty;
            for i in (0..32 - n.leading_zeros()).rev() {
                t = p.app(if n >> i & 1 == 1 { one } else { zero }, t);
            }
            t
        };
        for n in 0..50 {
            number(&mut p, n);
        }
        let not = p.app(other, empty);
        let odd = p.app(zero, empty);
        let ten = number(&mut p, 10);
        let huge = {
            let mut t = number(&mut p, 5);
            for _ in 0..40 {
                t = p.app(zero, t);
            }
            t
        };
        let n = Numerals::find(&p).unwrap();
        assert_eq!(n.digits, [zero, one, empty]);
        assert_eq!((n.length(ten), n.length(not), n.length(odd), n.length(huge)), (4, 0, 0, 43));
        assert_eq!(n.low_digits(&p, ten), (10, empty));
        let (low, rest) = n.low_digits(&p, huge);
        assert_eq!((low, n.low_digits(&p, rest)), (0, (5 << 10, empty)));
        assert!(Numerals::find(&Proof::new()).is_none());
    }
}
