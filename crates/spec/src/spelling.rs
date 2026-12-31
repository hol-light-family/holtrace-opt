//! Numbers and names as bytes, for both HOLTrace formats.
//!
//! # Writing
//!
//! The functions in this file give the bytes for numbers and lists of names.
//! [`crate::v1::write`] and [`crate::compact::write`] build whole lines from them.
//!
//! # Reading
//!
//! [`read`] has the opposite direction: digits, fields and the division of a file
//! into lines. The formats differ in the rest of their number syntax, so
//! [`crate::v1`] and [`crate::compact::wire`] each define their own.
use vstd::prelude::*;
pub mod read;

verus! {
/// n in base 32, with the digits 0-9 and A-V and no leading zeros
pub open spec fn base32(n: nat) -> Seq<u8>
    decreases n
{
    let d = n % 32;
    let c = if d < 10 { (48 + d) as u8 } else { (55 + d) as u8 };
    if n < 32 { seq![c] } else { base32(n / 32).push(c) }
}

/// All bytes are printable ASCII, including blanks. An empty name qualifies too.
pub open spec fn printable_name(n: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < n.len() ==> 32 <= #[trigger] n[i] <= 126
}

/// A number and the blank that separates it from the next field
pub open spec fn field(n: nat) -> Seq<u8> { base32(n).push(b' ') }

/// A field for each number
pub open spec fn numbers(xs: Seq<nat>) -> Seq<u8>
    decreases xs.len()
{
    if xs.len() == 0 { seq![] } else { field(xs[0]) + numbers(xs.skip(1)) }
}

/// Each name followed by `]`, for the names of a type definition
pub open spec fn delimited(ns: Seq<Seq<u8>>) -> Seq<u8>
    decreases ns.len()
{
    if ns.len() == 0 { seq![] } else { ns[0].push(b']') + delimited(ns.skip(1)) }
}

}
