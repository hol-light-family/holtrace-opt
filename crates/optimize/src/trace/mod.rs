//! The trace format, "HOLTrace 1" with or without claims.
//!
//! One record per line. The first character is the kind; types, terms,
//! theorems and type definitions are numbered separately, from 0. A
//! reference is a number in base 32 or, for records just above, one of
//! `!@#$%^&*()` (1 to 10 back) or `-n`. A blank separates two fields if both
//! touch with a base-32 digit.
//!
//! With claims, a line `t` after each inference states the theorem that it
//! proves. That is the format of HOLTrace, <https://holtrace.cr.yp.to/>, and
//! its tools read nothing else. Without claims, an inference is the next
//! theorem. Such a file is much smaller, but only checkers that know this
//! variant can read it.

pub mod claims;
pub mod distinct;
pub mod layout;
mod lines;
pub mod measure;
pub mod pieces;
pub mod prune;
pub mod read;
pub mod write;

use compact::format::{digit, DIGITS};

pub const HEADER: &[u8] = b"HOLTrace 1 noclaims";
pub const HEADER_CLAIMS: &[u8] = b"HOLTrace 1";

/// Has the output claims if the command line does not say it? `inputs` tells
/// if an input has them, and is None if the inputs are in another format.
pub fn claims_by_default(inputs: Option<bool>) -> bool {
    inputs.unwrap_or(true)
}

const NEAR: &[u8; 10] = b"!@#$%^&*()";

/// The error for a name that a trace gives twice. Checkers refuse it, because
/// nobody could tell which theorem is meant.
fn two_theorems(name: &str) -> String {
    format!("there are two theorems {name}")
}

/// The error for a file that starts with `line`.
fn no_trace(line: &[u8]) -> &'static str {
    let packed: [&[u8]; 4] = [b"\x1f\x8b", b"\x28\xb5\x2f\xfd", b"\xfd7zXZ", b"BZh"];
    match packed.iter().any(|x| line.starts_with(x)) {
        true => "this file is compressed; unpack it first",
        false => "not a trace: unknown first line",
    }
}

const EMPTY_NAME: &str = "the name of a theorem is empty";

/// Reads the fields of one line.
struct Fields<'a> {
    rest: &'a [u8],
}

impl<'a> Fields<'a> {
    fn number(&mut self) -> u64 {
        let mut n: u64 = 0;
        while let Some((&c, rest)) = self.rest.split_first() {
            match digit(c) {
                Some(d) => n = n.saturating_mul(32).saturating_add(d as u64),
                None => {
                    if c == b' ' {
                        self.rest = rest;
                    }
                    break;
                }
            }
            self.rest = rest;
        }
        n
    }
    /// The required argument count in a type constructor record.
    fn arity(&mut self) -> Result<u64, &'static str> {
        if self.rest.first().is_some_and(|&c| c == b' ' || digit(c).is_some()) {
            Ok(self.number())
        } else {
            Err("the number of arguments is missing")
        }
    }
    /// A reference, `next` being the number of the next record of its kind.
    fn reference(&mut self, next: usize) -> Option<usize> {
        let (&c, rest) = self.rest.split_first()?;
        let n = if let Some(i) = NEAR.iter().position(|&x| x == c) {
            self.rest = rest;
            next.checked_sub(i + 1)?
        } else if c == b'-' {
            self.rest = rest;
            next.checked_sub(self.number() as usize)?
        } else if c == b' ' || digit(c).is_some() {
            self.number() as usize
        } else {
            return None;
        };
        (n < next).then_some(n)
    }
    fn is_empty(&self) -> bool {
        self.rest.is_empty()
    }
    /// Fails if something is left.
    fn end(&self) -> Result<(), &'static str> {
        if self.is_empty() {
            Ok(())
        } else {
            Err("too long")
        }
    }
}

/// The number of digits.
fn digits(x: u64) -> u32 {
    1 + (x | 1).ilog2() / 5
}

/// The length of [`Line::reference`], without a blank before it.
fn reference_length(n: u64, next: u64) -> u32 {
    match next - n {
        1..=10 => 1,
        back => digits(n).min(1 + digits(back)),
    }
}

/// Formats lines, or only counts their characters.
#[derive(Default)]
struct Line {
    bytes: Vec<u8>,
    /// leave `bytes` empty?
    only_length: bool,
    length: usize,
    /// is the last character a digit?
    digit: bool,
}

impl Line {
    fn start(&mut self, kind: u8) {
        self.bytes.clear();
        (self.length, self.digit) = (1, false);
        if !self.only_length {
            self.bytes.push(kind);
        }
    }
    /// Appends text that is no continuation of what is there.
    fn text(&mut self, s: &[u8]) {
        let Some(&c) = s.last() else { return };
        self.length += s.len();
        self.digit = digit(c).is_some();
        if !self.only_length {
            self.bytes.extend_from_slice(s);
        }
    }
    /// Appends a field, after a blank if it could be read as a continuation
    /// of the field before.
    fn field(&mut self, s: &[u8]) {
        if self.digit && s.first().is_some_and(|&c| c == b' ' || digit(c).is_some()) {
            self.text(b" ");
        }
        self.text(s);
    }
    fn number(&mut self, n: u64, back: bool) {
        if self.only_length {
            // all digits, and a sign or a blank if that is necessary
            self.length += digits(n) as usize + (back || self.digit) as usize;
            self.digit = true;
            return;
        }
        let mut b = [0; 14];
        let (mut at, mut n) = (b.len(), n);
        loop {
            at -= 1;
            b[at] = DIGITS[n as usize % 32];
            n /= 32;
            if n == 0 {
                break;
            }
        }
        if back {
            at -= 1;
            b[at] = b'-';
        }
        self.field(&b[at..]);
    }
    /// The shorter form of a reference to record `n` when `next` is the
    /// number of the next one.
    fn reference(&mut self, n: u64, next: u64) {
        debug_assert!(n < next, "reference to a record that is not written");
        let back = next - n;
        if self.only_length {
            let (length, digit) = match reference_length(n, next) {
                1 if back <= 10 => (1, false),
                length => (length as usize, true),
            };
            // a blank separates two digits, and a sign is none
            self.length += length + (self.digit && digit && digits(back) >= digits(n)) as usize;
            self.digit = digit;
        } else if back <= 10 {
            self.field(&NEAR[back as usize - 1..back as usize]);
        } else if digits(back) < digits(n) {
            self.number(back, true);
        } else {
            self.number(n, false);
        }
    }
}
