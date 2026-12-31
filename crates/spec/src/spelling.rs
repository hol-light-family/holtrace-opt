//! Byte spellings shared by the ordinary and compact text formats.
use vstd::prelude::*;
pub mod read;

verus! {
pub open spec fn base32(n: nat) -> Seq<u8>
    decreases n
{
    let d = n % 32;
    let c = if d < 10 { (48 + d) as u8 } else { (55 + d) as u8 };
    if n < 32 { seq![c] } else { base32(n / 32).push(c) }
}

pub open spec fn printable_name(n: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < n.len() ==> 32 <= #[trigger] n[i] <= 126
}

pub open spec fn field(n: nat) -> Seq<u8> { base32(n).push(b' ') }

pub open spec fn numbers(xs: Seq<nat>) -> Seq<u8>
    decreases xs.len()
{
    if xs.len() == 0 { seq![] } else { field(xs[0]) + numbers(xs.skip(1)) }
}

pub open spec fn delimited(ns: Seq<Seq<u8>>) -> Seq<u8>
    decreases ns.len()
{
    if ns.len() == 0 { seq![] } else { ns[0].push(b']') + delimited(ns.skip(1)) }
}

}
