//! The format HOLTrace-c.
//!
//! HOLTrace 1 has a line for every inference and spells out all arguments.
//! HOLTrace-c keeps its lines for types, constants, variables, axioms and
//! definitions. *Proof expressions* take the place of the inferences: terms
//! in prefix notation whose symbols are rules. An expression leaves out what
//! the replayer can work out from its place in the proof.
//!
//! `holtrace-c.md` in the compact crate is the reference, with all goals and conditions.
//! This is an overview for readers of the code. Change both together.
//!
//! # Lines
//!
//! | line | meaning |
//! |---|---|
//! | `HOLTrace-c <N>` | the first line; N is the number of recent theorems that `.` finds |
//! | `a<name>` | the next type is a type variable |
//! | `b<n> <type>.. <name>` | the next type: an operator with n arguments |
//! | `c<type> <name>`, `d<type> <name>` | the next term: a constant, a variable |
//! | `X<term>`, `C<term> <name>` | the next theorem: an axiom, a definition |
//! | `A<type> <term> <theorem> <names>` | the next theorem: a type definition |
//! | `D<n>` | the next theorem: the second one of the n-th type definition |
//! | `/<theorem> <name>` | gives a theorem its name |
//! | `=E` | the next theorem: the value of the proof expression E |
//! | `:T` | the next term: T |
//! | `!B` | the next macro: B is a piece of an expression, `?` an argument |
//! | `M#n` | theorem n is `[p] \|- (p OP q) = q`; OP is the implication for modus ponens |
//! | `NTTT` | functions for the digits 0 and 1, and the empty numeral |
//!
//! Types, terms, theorems, type definitions and macros are numbered
//! separately from 0. All numbers are in base 32 with the digits `0`-`9`
//! and `A`-`V`. In the lines taken from HOLTrace 1, a blank ends a number.
//!
//! # Expressions
//!
//! An expression is a sequence of symbols in prefix order without brackets.
//! A symbol is one of the characters in [`Op`], for some of them followed by
//! a number. `!n` stands for the body of macro n; the arguments for its `?`
//! follow the call, in order.
//!
//! Every proof expression is evaluated with a `Goal`:
//! what is known about its theorem from where it stands. Example: `v A B` is
//! TRANS. If its goal is `|- t = ..`, then A gets the same goal; if A turns
//! out to be `|- t = u`, B gets the goal `|- u = ..`. So `v` names no term,
//! and neither does the `r` (REFL) in A or B. A goal only saves writing.
//! Every theorem comes from a rule of the kernel, so a wrong expression
//! fails or proves something else.
//!
//! # Theorems as rules
//!
//! `iN` and its relatives (see [`Family`]) use a theorem L as a rule with N
//! premises: some or all of the hypotheses of L, its antecedents `p ==>`, and
//! the left side of the equation that it concludes. The variables of L get
//! their values by matching: first the known part of the goal, then the
//! premises one after another. Those that remain are written as terms.
//!
//! The premises are written in this order: always the first one of which
//! the whole statement or one side is known by now, or else the first one.
//! Hypotheses count in HOL Light's order, see `order`.
//!
//! `;` in front of such a rule enters it into a table; `,` stands for the
//! latest and most specific rule in the table whose conclusion fits the goal.

#![allow(unexpected_cfgs)]

#[cfg(all(feature = "wire-proof", verus_keep_ghost))]
use holtrace_spec::compact::wire as compact_wire;
#[cfg(feature = "wire-proof")]
use vstd::prelude::*;

/// The symbols of expressions. E stands for a proof expression, T for a
/// term, Y for a type.
#[cfg_attr(feature = "wire-proof", verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Op {
    // ---- theorems that exist ----
    /// `#n`: theorem n
    Thm = b'#',
    /// `-n`: the same, counted back from the next theorem
    ThmBack = b'-',
    /// `.`: a theorem that proves the goal: the last one among the recent
    /// ones or else among the numbered ones that has the known side
    Recall = b'.',
    /// `*E`: E, which becomes the next theorem. `*T`: T, the next term
    Save = b'*',
    /// `_E`: E without a goal
    Forget = b'_',

    // ---- rules of the kernel ----
    /// `r`: REFL of the known side; `rT` without a goal
    Refl = b'r',
    /// `u`: ASSUME of the goal; `uT` if the goal is not the whole statement
    Assume = b'u',
    /// `b`: |- (\v. b) t = b[t/v] for the known left side; else `bT`
    Beta = b'b',
    /// `eEE`: MK_COMB
    Comb = b'e',
    /// `fE`: ABS; `fTE` with the variable T if there is no goal
    Abs = b'f',
    /// `vEE`: TRANS. The first premise comes first, unless the right side is
    /// known
    Trans = b'v',
    /// `wEE`: TRANS, the second premise first
    TransBack = b'w',
    /// `pEE`: EQ_MP. The equation comes first if the goal is the whole
    /// statement, else the other premise
    EqMp = b'p',
    /// `qEE`: EQ_MP, the other way round
    EqMpBack = b'q',
    /// `zEE`: DEDUCT_ANTISYM_RULE
    Deduct = b'z',
    /// `s<n>E(TT)..`: INST with n pairs (variable, term)
    Inst = b's',
    /// `o<n>E(TT)..`: HOLTrace 1 INST, retaining every pair.
    OrderedInst = b'o',
    /// `t<n>E(YY)..`: INST_TYPE with n pairs (type variable, type)
    InstType = b't',

    // ---- rules made of a few kernel steps ----
    /// `yE`: SYM
    Sym = b'y',
    /// `hAB`: PROVE_HYP A B
    Cut = b'h',
    /// `gB$nA`: PROVE_HYP A B, where A proves hypothesis n of B
    CutBack = b'g',
    /// `xCTD`: from C: a = b, T: a = r and D: r = s conclude b = s. If only
    /// the right side is known, the order is D, T, C
    Conv = b'x',
    /// `a<n>EA..`: MP of E with n premises
    MpAll = b'a',
    /// `mAE`: MP E A
    Mp = b'm',
    /// `nAE`: MP E A; the goal and A tell the statement of E
    MpGoal = b'n',

    // ---- theorems as rules ----
    /// `i<n>L..`: L with its hypotheses as premises
    UseHyps = b'i',
    /// `j<n>L..`: L; its hypotheses stay
    Use = b'j',
    /// `k<n>L..`: as `i`, but undetermined terms come before the premises
    UseHypsTerms = b'k',
    /// `l<n>L..`: as `j`, but undetermined terms come before the premises
    UseTerms = b'l',
    /// `{<n>L..`: as `i`, and L concludes A = B: A is the last premise, B
    /// the conclusion
    EqHyps = b'{',
    /// `}<n>L..`: as `j`, the same way
    Eq = b'}',
    /// `[<n>L..`: as `k`, the same way
    EqHypsTerms = b'[',
    /// `]<n>L..`: as `l`, the same way
    EqTerms = b']',
    /// `;` before one of the eight: from now on `,` finds it
    Enter = b';',
    /// `,..`: the rule from the table that fits the goal
    Find = b',',

    // ---- terms and types ----
    /// `%n`: term n
    Term = b'%',
    /// `~n`: the same, counted back from the next term
    TermBack = b'~',
    /// `@TT`: application
    App = b'@',
    /// `\TT`: abstraction
    Lam = b'\\',
    /// `$n`: the assumption in scope, counted from the innermost one. `hAB`
    /// puts the conclusion of A in scope for B. `zAB` does the same, and puts
    /// that of B in scope for A if the goal is the whole statement. In `g`:
    /// the number of a hypothesis
    Assumption = b'$',
    /// `Xn`: the numeral n
    Numeral = b'X',
    /// `YnT`: 30 more binary digits, the low ones, in front of T
    Digits = b'Y',
    /// `&n`: type n
    Type = b'&',

    // ---- macros ----
    /// `!n`: the body of macro n
    Macro = b'!',
    /// `?`: an argument, in the body of a macro
    Argument = b'?',
}

/// All symbols, by character.
#[cfg(test)]
const OPS: [Option<Op>; 128] = {
    use Op::*;
    let all = [
        Thm,
        ThmBack,
        Recall,
        Save,
        Forget,
        Refl,
        Assume,
        Beta,
        Comb,
        Abs,
        Trans,
        TransBack,
        EqMp,
        EqMpBack,
        Deduct,
        Inst,
        OrderedInst,
        InstType,
        Sym,
        Cut,
        CutBack,
        Conv,
        MpAll,
        Mp,
        MpGoal,
        UseHyps,
        Use,
        UseHypsTerms,
        UseTerms,
        EqHyps,
        Eq,
        EqHypsTerms,
        EqTerms,
        Enter,
        Find,
        Term,
        TermBack,
        App,
        Lam,
        Assumption,
        Numeral,
        Digits,
        Type,
        Macro,
        Argument,
    ];
    let mut t = [None; 128];
    let mut i = 0;
    while i < all.len() {
        t[all[i] as usize] = Some(all[i]);
        i += 1;
    }
    t
};

#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures
    match r {
        Some(op) => op as u8 == c && (compact_wire::numbered(c) || compact_wire::unnumbered(c)),
        None => !compact_wire::numbered(c) && !compact_wire::unnumbered(c),
    }))]
pub(crate) fn read_op(c: u8) -> Option<Op> {
    Some(match c {
        b'#' => Op::Thm,
        b'-' => Op::ThmBack,
        b'.' => Op::Recall,
        b'*' => Op::Save,
        b'_' => Op::Forget,
        b'r' => Op::Refl,
        b'u' => Op::Assume,
        b'b' => Op::Beta,
        b'e' => Op::Comb,
        b'f' => Op::Abs,
        b'v' => Op::Trans,
        b'w' => Op::TransBack,
        b'p' => Op::EqMp,
        b'q' => Op::EqMpBack,
        b'z' => Op::Deduct,
        b's' => Op::Inst,
        b'o' => Op::OrderedInst,
        b't' => Op::InstType,
        b'y' => Op::Sym,
        b'h' => Op::Cut,
        b'g' => Op::CutBack,
        b'x' => Op::Conv,
        b'a' => Op::MpAll,
        b'm' => Op::Mp,
        b'n' => Op::MpGoal,
        b'i' => Op::UseHyps,
        b'j' => Op::Use,
        b'k' => Op::UseHypsTerms,
        b'l' => Op::UseTerms,
        b'{' => Op::EqHyps,
        b'}' => Op::Eq,
        b'[' => Op::EqHypsTerms,
        b']' => Op::EqTerms,
        b';' => Op::Enter,
        b',' => Op::Find,
        b'%' => Op::Term,
        b'~' => Op::TermBack,
        b'@' => Op::App,
        b'\\' => Op::Lam,
        b'$' => Op::Assumption,
        b'X' => Op::Numeral,
        b'Y' => Op::Digits,
        b'&' => Op::Type,
        b'!' => Op::Macro,
        b'?' => Op::Argument,
        _ => return None,
    })
}

impl Op {
    pub fn of_letter(c: u8) -> Option<Op> {
        read_op(c)
    }

    #[cfg_attr(feature = "wire-proof", verus_spec(r => ensures r == self as u8))]
    pub fn letter(self) -> u8 {
        self as u8
    }
    /// Is the letter followed by a number?
    #[cfg_attr(feature = "wire-proof", verus_spec(r => ensures r == compact_wire::numbered(self as u8)))]
    pub fn has_number(self) -> bool {
        use Op::*;
        matches!(
            self,
            Thm | ThmBack
                | Inst
                | OrderedInst
                | InstType
                | MpAll
                | Term
                | TermBack
                | Assumption
                | Numeral
                | Digits
                | Type
                | Macro
                | UseHyps
                | Use
                | UseHypsTerms
                | UseTerms
                | EqHyps
                | Eq
                | EqHypsTerms
                | EqTerms
        )
    }
    /// Can `.` find the results of this symbol? Not those that are cheaper
    /// to write again, and not theorems that were there before.
    pub fn is_noted(self) -> bool {
        use Op::*;
        let other = matches!(
            self,
            Comb | Abs | Trans | TransBack | EqMp | EqMpBack | Deduct | Inst | OrderedInst | InstType | Sym | Cut | CutBack | Conv | MpAll | Mp | MpGoal
        );
        other || self.family().is_some() || matches!(self, Enter | Find)
    }
    /// The way in which this symbol uses a theorem as a rule.
    pub fn family(self) -> Option<Family> {
        let (hyps, equation, terms_first) = match self {
            Op::UseHyps => (true, false, false),
            Op::Use => (false, false, false),
            Op::UseHypsTerms => (true, false, true),
            Op::UseTerms => (false, false, true),
            Op::EqHyps => (true, true, false),
            Op::Eq => (false, true, false),
            Op::EqHypsTerms => (true, true, true),
            Op::EqTerms => (false, true, true),
            _ => return None,
        };
        Some(Family { hyps, equation, terms_first })
    }
}

/// How a theorem is used as a rule.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Family {
    /// its hypotheses are premises, before the antecedents
    pub hyps: bool,
    /// it concludes A = B: A is the last premise, and B the conclusion
    pub equation: bool,
    /// variables that nothing determines are written before the premises,
    /// not after them: then they help to know the premises
    pub terms_first: bool,
}

impl Family {
    pub fn op(self) -> Op {
        match (self.hyps, self.equation, self.terms_first) {
            (true, false, false) => Op::UseHyps,
            (false, false, false) => Op::Use,
            (true, false, true) => Op::UseHypsTerms,
            (false, false, true) => Op::UseTerms,
            (true, true, false) => Op::EqHyps,
            (false, true, false) => Op::Eq,
            (true, true, true) => Op::EqHypsTerms,
            (false, true, true) => Op::EqTerms,
        }
    }
}

/// A symbol with its number, 0 if it has none.
#[cfg_attr(feature = "wire-proof", verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Symbol {
    pub op: Op,
    pub number: u32,
}

#[cfg(feature = "wire-proof")]
verus! {
impl Symbol {
    pub open spec fn view(self) -> compact_wire::Symbol {
        compact_wire::Symbol { op:self.op as u8, number:self.number as nat }
    }

    pub open spec fn encoding(self) -> Seq<u8> {
        seq![self.op as u8] + if compact_wire::numbered(self.op as u8) {
            super::number::base32(self.number as nat)
        } else { seq![] }
    }
}
}

impl Symbol {
    pub fn new(op: Op, number: u32) -> Symbol {
        debug_assert!(number == 0 || op.has_number());
        Symbol { op, number }
    }
    #[cfg_attr(feature = "wire-proof", vstd::prelude::verus_spec(
        ensures final(out)@ == old(out)@ + self.encoding()
    ))]
    pub fn write(self, out: &mut Vec<u8>) {
        out.push(self.op.letter());
        if self.op.has_number() {
            write_number(self.number, out);
        }
    }
    /// The number of characters that `write` needs.
    #[cfg_attr(feature = "wire-proof", vstd::prelude::verus_spec(
        r => ensures r == self.encoding().len()
    ))]
    pub fn width(self) -> usize {
        1 + if self.op.has_number() { digits(self.number) } else { 0 }
    }
}

pub const DIGITS: &[u8; 32] = b"0123456789ABCDEFGHIJKLMNOPQRSTUV";

pub use super::number::{digit, digits, read_number, write_number};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbols_survive_writing_and_reading() {
        for op in OPS.into_iter().flatten() {
            assert_eq!(Op::of_letter(op.letter()), Some(op));
            for number in if op.has_number() { vec![0, 1, 31, 32, 1023, 1024, 123_456_789, u32::MAX] } else { vec![0] } {
                let mut b = vec![];
                Symbol::new(op, number).write(&mut b);
                assert_eq!(b.len(), Symbol::new(op, number).width());
                assert_eq!(b[0], op.letter());
                let mut rest = &b[1..];
                assert_eq!(read_number(&mut rest), Some(number));
                assert!(rest.is_empty());
            }
        }
        assert_eq!(read_number(&mut &b"4000000"[..]), None);
    }

    #[test]
    fn families_have_different_symbols() {
        let families: Vec<Family> = OPS.into_iter().flatten().filter_map(Op::family).collect();
        assert_eq!(families.len(), 8);
        for f in families {
            assert_eq!(f.op().family(), Some(f));
        }
    }
}
