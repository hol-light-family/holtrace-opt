//! The size of a trace, without writing it.
//!
//! The pipeline wants to know the size of the proof after each pass. A line
//! is longer or shorter depending on the numbers of what it mentions, and on
//! how many records there are before it. In a compact proof both follow from
//! where types and terms are first used, since they are written just before.
//!
//! So several threads can do it. The lines are cut into portions. The first
//! sweep finds the first portion that uses each type and term. If a portion
//! uses a term, it also uses all parts of it, so what is new in a portion
//! comes in the same order as when one thread writes all. That gives all
//! numbers. The second sweep goes through each portion as
//! [`Emitter`](super::write::Emitter) does and adds up the lengths. There, a
//! record is written if its number is less than the count of those before.

use super::write::{walk, Size};
use super::{Line, HEADER};
use crate::outline::Outline;
use inspect::util::{in_batches, FastMap, NONE};
use inspect::{Proof, Rule, Term, Thm, Tm, Ty, Type};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// The size of what [`write`](super::write::write) would write for a compact
/// proof without claims.
pub fn measure(p: &Proof, o: &Outline, threads: usize) -> Size {
    // small proofs have several portions, too, so that tests see them
    let size = (p.len() / 64).clamp(16, 1 << 15);
    let starts: Vec<Thm> = (0..p.len()).step_by(size as usize).collect();
    let lines = |start: Thm| start..p.len().min(start + size);
    let unused = |n: usize| std::iter::repeat_with(|| AtomicU32::new(NONE)).take(n).collect::<Vec<_>>();
    let first = Records { types: unused(p.type_count()), terms: unused(p.term_count()) };

    let mut used = vec![];
    let look = |_: &(), _: &mut (), &start: &Thm| {
        let mut u = Uses { p, first: &first, portion: start / size, types: vec![], terms: vec![] };
        for i in lines(start) {
            let (rule, args) = (p.rule(i), p.args(i));
            rule.types(args).iter().for_each(|&y| u.ty(y));
            rule.terms(args).iter().for_each(|&t| u.term(t));
        }
        (u.types, u.terms)
    };
    in_batches(threads, starts.len().max(1), &starts, (), || (), look, |_, _, found, _| used.extend(found));

    // from the first portions to the numbers; for each portion the counts
    // of types and terms before it
    let (mut counts, mut ends) = (vec![], (0, 0));
    for (k, (types, terms)) in used.iter_mut().enumerate() {
        types.retain(|&y| first.types[y as usize].load(Relaxed) == k as u32);
        terms.retain(|&t| first.terms[t as usize].load(Relaxed) == k as u32);
        counts.push(ends);
        ends = (ends.0 + types.len() as u32, ends.1 + terms.len() as u32);
    }
    for ((types, terms), start) in used.iter().zip(&counts) {
        types.iter().zip(start.0..).for_each(|(&y, n)| first.types[y as usize].store(n, Relaxed));
        terms.iter().zip(start.1..).for_each(|(&t, n)| first.terms[t as usize].store(n, Relaxed));
    }
    drop(used);

    let typedefs: FastMap<Thm, u64> = (0..p.len()).filter(|&i| p.rule(i) == Rule::TypeDef).zip(0..).collect();
    let mut names = FastMap::<Thm, Vec<&str>>::default();
    o.named.iter().for_each(|(i, name)| names.entry(*i).or_default().push(name));
    let mut all = Size { inferences: p.len() as u64, bytes: HEADER.len() as u64 + 1, ..Size::default() };
    let look = |_: &(), _: &mut (), &start: &Thm| {
        let (types, terms) = counts[(start / size) as usize];
        let line = Line { only_length: true, ..Line::default() };
        let mut l = Lengths { p, o, numbers: &first, types, terms, typedefs: &typedefs, line, bytes: 0 };
        let mut nodes = 0;
        for i in lines(start) {
            l.thm(i);
            for name in names.get(&i).into_iter().flatten() {
                l.line.start(b'/');
                l.line.reference(i as u64, i as u64 + 1);
                l.line.field(name.as_bytes());
                l.end();
            }
            nodes += walk(p, i);
        }
        (l.bytes, nodes)
    };
    in_batches(
        threads,
        starts.len().max(1),
        &starts,
        (),
        || (),
        look,
        |_, _, found: Vec<(u64, u64)>, _| {
            for (bytes, nodes) in found {
                all.bytes += bytes;
                all.walk += nodes;
            }
        },
    );
    all
}

/// For each type and term the first portion that uses it, later its number.
struct Records {
    types: Vec<AtomicU32>,
    terms: Vec<AtomicU32>,
}

/// What a portion uses and no earlier one, as far as that is known.
struct Uses<'a> {
    p: &'a Proof,
    first: &'a Records,
    portion: u32,
    types: Vec<Ty>,
    terms: Vec<Tm>,
}

impl Uses<'_> {
    fn is_new(&self, first: &AtomicU32) -> bool {
        first.load(Relaxed) > self.portion && first.fetch_min(self.portion, Relaxed) > self.portion
    }

    fn ty(&mut self, y: Ty) {
        if self.is_new(&self.first.types[y as usize]) {
            if let Type::App(_, args) = self.p.ty(y) {
                args.iter().for_each(|&a| self.ty(a));
            }
            self.types.push(y);
        }
    }

    fn term(&mut self, t: Tm) {
        if self.is_new(&self.first.terms[t as usize]) {
            if let Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } = self.p.term(t) {
                self.term(a);
                self.term(b);
            }
            self.ty(self.p.type_of(t));
            self.terms.push(t);
        }
    }
}

/// Goes through lines as [`Emitter`](super::write::Emitter) does.
struct Lengths<'a> {
    p: &'a Proof,
    o: &'a Outline,
    numbers: &'a Records,
    /// records before this line
    types: u32,
    terms: u32,
    typedefs: &'a FastMap<Thm, u64>,
    line: Line,
    bytes: u64,
}

impl Lengths<'_> {
    fn end(&mut self) {
        self.bytes += self.line.length as u64 + 1;
    }
    fn ty_number(&self, y: Ty) -> u32 {
        self.numbers.types[y as usize].load(Relaxed)
    }
    fn term_number(&self, t: Tm) -> u32 {
        self.numbers.terms[t as usize].load(Relaxed)
    }
    fn ty_ref(&mut self, y: Ty) {
        self.line.reference(self.ty_number(y) as u64, self.types as u64);
    }
    fn term_ref(&mut self, t: Tm) {
        self.line.reference(self.term_number(t) as u64, self.terms as u64);
    }

    fn ty(&mut self, y: Ty) {
        if self.ty_number(y) < self.types {
            return;
        }
        match self.p.ty(y) {
            Type::Var(n) => {
                self.line.start(b'a');
                self.line.text(self.p.name_str(n).as_bytes());
            }
            Type::App(n, args) => {
                args.iter().for_each(|&a| self.ty(a));
                self.line.start(b'b');
                self.line.number(args.len() as u64, false);
                args.iter().for_each(|&a| self.ty_ref(a));
                self.line.field(self.p.name_str(n).as_bytes());
            }
        }
        self.end();
        debug_assert_eq!(self.ty_number(y), self.types);
        self.types += 1;
    }

    fn term(&mut self, t: Tm) {
        if self.term_number(t) < self.terms {
            return;
        }
        match self.p.term(t) {
            Term::Var { name, ty } | Term::Const { name, ty } => {
                self.ty(ty);
                self.line.start(b'd');
                self.ty_ref(ty);
                self.line.field(self.p.name_str(name).as_bytes());
            }
            Term::App { fun: a, arg: b } | Term::Abs { var: a, body: b } => {
                self.term(a);
                self.term(b);
                self.ty(self.p.type_of(t));
                self.line.start(b'e');
                self.ty_ref(self.p.type_of(t));
                self.term_ref(a);
                self.term_ref(b);
            }
            Term::Bound { .. } | Term::Lam { .. } => unreachable!("the kernel only takes named terms"),
        }
        self.end();
        debug_assert_eq!(self.term_number(t), self.terms);
        self.terms += 1;
    }

    fn thm(&mut self, i: Thm) {
        let p = self.p;
        let (rule, args, premises) = (p.rule(i), p.args(i), self.o.premises(p, i));
        rule.types(args).iter().for_each(|&y| self.ty(y));
        rule.terms(args).iter().for_each(|&t| self.term(t));
        self.line.start(rule as u8);
        let premise = |l: &mut Line, j: Thm| l.reference(j as u64, i as u64);
        match rule {
            Rule::Abs => {
                self.term_ref(args[0]);
                premise(&mut self.line, args[1]);
            }
            Rule::TypeDef => {
                self.ty_ref(args[0]);
                self.term_ref(args[1]);
                premise(&mut self.line, premises[0]);
                self.line.field(p.typedef_names(i).as_bytes());
            }
            Rule::TypeDefRep => {
                // those before this line
                let before = self.typedefs.keys().filter(|&&d| d < i).count();
                self.line.reference(self.typedefs[&args[0]], before as u64);
            }
            _ => {
                premises.iter().for_each(|&j| premise(&mut self.line, j));
                rule.terms(args).iter().for_each(|&t| self.term_ref(t));
                rule.types(args).iter().for_each(|&y| self.ty_ref(y));
                if rule == Rule::Define {
                    self.line.field(p.name_str(args[1]).as_bytes());
                }
            }
        }
        self.end();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::random_proof;
    use crate::trace::{read::read, write::write};

    #[test]
    fn it_is_the_size_of_the_trace() {
        for seed in 0..100 {
            let (p, o) = match seed {
                0 => read(include_bytes!("../passes/reprove/laws.50")).unwrap(),
                _ => random_proof(seed, 40 * seed as usize),
            };
            // a compact proof
            let mut out = vec![];
            write(&p, &o, None, &mut out).unwrap();
            let (p, o) = read(&out).unwrap();
            let mut again = vec![];
            let size = write(&p, &o, None, &mut again).unwrap();
            assert_eq!(size.bytes, again.len() as u64);
            for threads in [1, 4] {
                assert_eq!(measure(&p, &o, threads), size, "seed {seed}");
            }
        }
    }
}
