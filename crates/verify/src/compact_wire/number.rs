#![allow(unexpected_cfgs)]
#[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
use holtrace_spec::compact::wire as grammar;
#[cfg(feature = "wire-proof")]
use vstd::prelude::*;

#[cfg(feature = "wire-proof")]
verus! {

/// The base-32 value of one compact digit.
pub open spec fn value(c: u8) -> Option<u32> {
    let d = grammar::digit_value(c);
    if d < 0 { None } else { Some(d as u32) }
}

/// Decode the maximal digit prefix, leaving an overflowing digit unread.
pub open spec fn scan(s: Seq<u8>, n: nat) -> (Option<u32>, Seq<u8>)
    decreases s.len()
{
    if s.len() == 0 || value(s[0]) is None { (Some(n as u32),s) }
    else {
        let next = n * 32 + value(s[0])->Some_0;
        if next > u32::MAX { (None,s) } else { scan(s.skip(1),next as nat) }
    }
}

pub open spec fn agrees(s: Seq<u8>) -> bool {
    let (r,rest)=scan(s,0);
    let f=grammar::digits(s,0,0);
    match r { Some(n) => 0<=f.end<=s.len() && f.value==n && rest==s.skip(f.end), None => f.end<0 }
}

}

/// The value of a compact digit.
#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures r == value(c)))]
pub fn digit(c: u8) -> Option<u32> {
    match c {
        b'0'..=b'9' => Some((c - b'0') as u32),
        b'A'..=b'V' => Some((c - b'A') as u32 + 10),
        _ => None,
    }
}

/// Read a digit prefix, returning zero when the prefix is empty.
#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures
    (r, final(s)@) == scan(old(s)@,0),
    final(s)@.len() <= old(s)@.len(),
    match r {
        Some(n) => grammar::digits(old(s)@,0,0).value == n
            && 0 <= grammar::digits(old(s)@,0,0).end <= old(s)@.len()
            && final(s)@ == old(s)@.skip(grammar::digits(old(s)@,0,0).end),
        None => grammar::digits(old(s)@,0,0).end < 0,
    }
))]
pub fn read_number(s: &mut &[u8]) -> Option<u32> {
    #[cfg(feature = "wire-proof")]
    proof! { assert(old(s)@.skip(0) == old(s)@); super::number_proof::scan_grammar(old(s)@,0,0); }
    let mut n = 0u32;
    loop {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(scan(s@, n as nat) == scan(old(s)@, 0) && agrees(old(s)@) && s@.len() <= old(s)@.len())]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((s.len(),));

        let Some((&c, rest)) = s.split_first() else { return Some(n) };
        let Some(d) = digit(c) else { return Some(n) };
        let k = n.checked_mul(32)?.checked_add(d)?;
        *s = rest;
        n = k;
    }
}

#[cfg(all(feature = "wire-proof", verus_keep_ghost))]
pub use holtrace_spec::spelling::base32;

/// The number of digits needed for n.
#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures r == base32(n as nat).len(), r <= 7))]
pub fn digits(n: u32) -> usize {
    if n == 0 {
        return 1;
    }
    let z = n.leading_zeros();
    #[cfg(feature = "wire-proof")]
    proof! { super::number_proof::width(n,z); }
    1 + (31 - z) as usize / 5
}

/// Append the canonical number, most significant digit first.
#[cfg_attr(feature = "wire-proof", verus_spec(ensures final(out)@ == old(out)@ + base32(n as nat) decreases n))]
pub fn write_number(n: u32, out: &mut Vec<u8>) {
    if n >= 32 {
        write_number(n / 32, out);
    }
    let d = (n % 32) as u8;
    let c = if d < 10 { b'0' + d } else { b'A' + (d - 10) };
    out.push(c);
}
