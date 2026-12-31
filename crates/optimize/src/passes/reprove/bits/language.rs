//! Terms of the word library, as far as they move or combine bits.

use crate::passes::reprove::numerals::Digits;
use inspect::util::FastMap;
use inspect::{Name, Term, Terms, Tm, Ty, Type};

/// The outermost operator of a term, with its arguments. The positions and
/// numbers of bits are literals.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Xor(Tm, Tm),
    And(Tm, Tm),
    Or(Tm, Tm),
    Not(Tm),
    /// rotated to the left
    Rol(Tm, u32),
    Ror(Tm, u32),
    Shl(Tm, u32),
    /// `word_add t t`, which is `word_shl t 1`
    Twice(Tm),
    Ushr(Tm, u32),
    /// `word_subword t (start,length)`
    Subword(Tm, u32, u32),
    /// the high part and the low part
    Join(Tm, Tm),
    Zx(Tm),
    /// copies side by side
    Duplicate(Tm),
    /// `word n` with the numeral n
    Literal(Tm),
    /// any other term
    Atom,
}

#[derive(Clone, Copy)]
enum Op {
    Xor,
    And,
    Or,
    Not,
    Rol,
    Ror,
    Shl,
    Add,
    Ushr,
    Subword,
    Join,
    Zx,
    Duplicate,
    Word,
}

const OPERATORS: &[(&str, Op)] = &[
    ("word_xor", Op::Xor),
    ("word_and", Op::And),
    ("word_or", Op::Or),
    ("word_not", Op::Not),
    ("word_rol", Op::Rol),
    ("word_ror", Op::Ror),
    ("word_shl", Op::Shl),
    ("word_add", Op::Add),
    ("word_ushr", Op::Ushr),
    ("word_subword", Op::Subword),
    ("word_join", Op::Join),
    ("word_zx", Op::Zx),
    ("word_duplicate", Op::Duplicate),
    ("word", Op::Word),
];

/// Larger numbers of bits are not looked at.
const MAX_WIDTH: u64 = 1 << 16;

#[derive(Clone)]
pub struct Language {
    /// Do the digits of literals matter? If not, literals are atoms.
    pub literals: bool,
    digits: Digits,
    operators: FastMap<Name, Op>,
    comma: Option<Name>,
    word: Name,
    bit0: Option<Name>,
    bit1: Option<Name>,
    one: Option<Name>,
}

impl Language {
    /// None if the proof does not know words.
    pub fn new(k: &Terms, digits: Digits) -> Option<Language> {
        let operators = OPERATORS.iter().filter_map(|&(s, op)| Some((k.find_name(s)?, op))).collect();
        Some(Language {
            literals: false,
            digits,
            operators,
            comma: k.find_name(","),
            word: k.find_name("word")?,
            bit0: k.find_name("tybit0"),
            bit1: k.find_name("tybit1"),
            one: k.find_name("1"),
        })
    }

    /// The same language with literals read in this way.
    pub fn with_literals(&self, literals: bool) -> Language {
        Language { literals, ..self.clone() }
    }

    /// The number of elements of a type like `64`, which HOL Light writes in
    /// binary.
    pub fn size(&self, k: &Terms, ty: Ty) -> Option<u32> {
        let mut digits = vec![];
        let mut ty = ty;
        loop {
            let Type::App(name, args) = k.ty(ty) else { return None };
            let name = Some(name);
            match args {
                [] if name == self.one => break,
                &[a] if name == self.bit0 => (digits.push(0), ty = a),
                &[a] if name == self.bit1 => (digits.push(1), ty = a),
                _ => return None,
            };
        }
        let n = digits.into_iter().rev().try_fold(1u64, |n, d| Some(2 * n + d).filter(|&n| n <= MAX_WIDTH))?;
        Some(n as u32)
    }

    /// The type N of a term of type `(N)word`.
    pub fn index(&self, k: &Terms, t: Tm) -> Option<Ty> {
        match k.ty(k.type_of(t)) {
            Type::App(name, &[n]) if name == self.word => Some(n),
            _ => None,
        }
    }

    /// The number of bits of a term.
    pub fn width(&self, k: &Terms, t: Tm) -> Option<u32> {
        self.size(k, self.index(k, t)?)
    }

    fn number(&self, k: &Terms, t: Tm) -> Option<u32> {
        self.digits.small_value(k, t).filter(|&n| n <= MAX_WIDTH).map(|n| n as u32)
    }

    /// The digits of a numeral, lowest first.
    pub fn literal(&self, k: &Terms, numeral: Tm) -> Option<Vec<bool>> {
        self.digits.read(k, self.digits.of_numeral(k, numeral)?)
    }

    /// Is this the word `word 0`?
    pub fn is_zero(&self, k: &Terms, t: Tm) -> bool {
        matches!(self.shape(k, t), Shape::Literal(n) if self.digits.small_value(k, n) == Some(0))
    }

    /// Another word and by how much it is rotated to the left to give the word
    /// of this shape and width.
    pub fn rotation(&self, k: &Terms, shape: Shape, width: u32) -> Option<(Tm, u32)> {
        match shape {
            Shape::Rol(x, by) => Some((x, by % width)),
            Shape::Ror(x, by) => Some((x, (width - by % width) % width)),
            // both parts of a word, each shifted to the other side
            Shape::Or(a, b) | Shape::Xor(a, b) => {
                let left = |s: Shape| match s {
                    Shape::Shl(x, by) => Some((x, by)),
                    Shape::Twice(x) => Some((x, 1)),
                    _ => None,
                };
                let (a, b) = (self.shape(k, a), self.shape(k, b));
                let (Some((x, i)), Shape::Ushr(y, j)) = (if let Shape::Ushr(..) = a { (left(b), a) } else { (left(a), b) }) else {
                    return None;
                };
                (x == y && i > 0 && j > 0 && i + j == width).then_some((x, i))
            }
            _ => None,
        }
    }

    pub fn shape(&self, k: &Terms, t: Tm) -> Shape {
        self.operator(k, t).unwrap_or(Shape::Atom)
    }

    fn operator(&self, k: &Terms, t: Tm) -> Option<Shape> {
        let Term::App { fun, arg } = k.term(t) else { return None };
        let of = |f: Tm| match k.term(f) {
            Term::Const { name, .. } => self.operators.get(&name).copied(),
            _ => None,
        };
        if let Some(op) = of(fun) {
            return match op {
                Op::Not => Some(Shape::Not(arg)),
                Op::Zx => Some(Shape::Zx(arg)),
                Op::Duplicate => Some(Shape::Duplicate(arg)),
                Op::Word => self.digits.of_numeral(k, arg).map(|_| Shape::Literal(arg)),
                _ => None,
            };
        }
        let Term::App { fun, arg: a } = k.term(fun) else { return None };
        Some(match of(fun)? {
            Op::Xor => Shape::Xor(a, arg),
            Op::And => Shape::And(a, arg),
            Op::Or => Shape::Or(a, arg),
            Op::Join => Shape::Join(a, arg),
            Op::Rol => Shape::Rol(a, self.number(k, arg)?),
            Op::Ror => Shape::Ror(a, self.number(k, arg)?),
            Op::Shl => Shape::Shl(a, self.number(k, arg)?),
            Op::Add if a == arg => Shape::Twice(a),
            Op::Ushr => Shape::Ushr(a, self.number(k, arg)?),
            Op::Subword => {
                let (start, length) = k.dest_binary(arg, self.comma?)?;
                Shape::Subword(a, self.number(k, start)?, self.number(k, length)?)
            }
            Op::Add | Op::Not | Op::Zx | Op::Duplicate | Op::Word => return None,
        })
    }
}
