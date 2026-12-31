//! Compact numeral decoding, encoding and width.
#[cfg(verus_keep_ghost)]
use super::number::*;
#[cfg(verus_keep_ghost)]
use holtrace_spec::compact::wire as grammar;
use vstd::prelude::*;

verus! {

/// Reading at byte i agrees with the compact grammar's end position and
/// value. On overflow the grammar reports an invalid field.
pub proof fn scan_grammar(b: Seq<u8>, i: int, n: nat)
    requires 0 <= i <= b.len(), n <= u32::MAX
    ensures {
        let (r,rest)=scan(b.skip(i),n);
        let f=grammar::digits(b,i,n);
        match r {
            Some(x) => i <= f.end <= b.len() && f.value==x && rest==b.skip(f.end),
            None => f.end < 0,
        }
    },
    decreases b.len()-i
{
    assert(b.skip(i).len() == b.len()-i);
    if i < b.len() {
        assert(b.skip(i)[0] == b[i]);
        let f=grammar::digits(b,i,n);
        if let Some(d)=value(b[i]) {
            assert(d == grammar::digit_value(b[i]));
            assert(b.skip(i).skip(1) == b.skip(i+1));
            let next=n*32+d;
            assert(f == grammar::digits(b,i+1,next as nat));
            if next <= u32::MAX { scan_grammar(b,i+1,next as nat); }
            else { assert(f.end == -1); }
        } else {
            assert(f.end == i && f.value == n);
        }
    }
}

proof fn scan_encoding(n: nat, rest: Seq<u8>)
    requires n <= u32::MAX
    ensures scan(base32(n) + rest, 0) == scan(rest, n)
    decreases n
{
    let d = n % 32;
    let c = if d < 10 { (48 + d) as u8 } else { (55 + d) as u8 };
    assert(value(c) == Some(d as u32));
    let tail = seq![c] + rest;
    assert(tail.skip(1) == rest);
    if n < 32 {
        assert(d == n);
    } else {
        scan_encoding(n / 32, tail);
        assert(base32(n) + rest == base32(n / 32) + tail);
        assert(n == (n / 32) * 32 + d);
    }
}

/// A written number before end of input or a nondigit decodes exactly.
pub proof fn round_trip(n: u32, rest: Seq<u8>)
    requires rest.len() == 0 || value(rest[0]) is None
    ensures scan(base32(n as nat) + rest, 0) == (Some(n), rest)
{
    scan_encoding(n as nat, rest);
}

pub(crate) proof fn width(n: u32, z: u32)
    requires n > 0, z == vstd::std_specs::bits::u32_leading_zeros(n)
    ensures z <= 31, base32(n as nat).len() == 1 + (31 - z) / 5
{
    vstd::std_specs::bits::axiom_u32_leading_zeros(n);
    assert(z <= 31);
    assert((n >> ((31u32 - z) as u32)) & 1 != 0);
    assert(n >> ((32u32 - z) as u32) == 0);
    assert((n < 32 <==> 27 <= z) && (n < 1024 <==> 22 <= z)
        && (n < 32768 <==> 17 <= z) && (n < 1048576 <==> 12 <= z)
        && (n < 33554432 <==> 7 <= z) && (n < 1073741824 <==> 2 <= z)) by (bit_vector)
        requires z<=31, ((n>>((31u32-z) as u32))&1)!=0, n>>((32u32-z) as u32)==0;
    if n < 32 {}
    else if n < 1024 { reveal_with_fuel(base32,2); }
    else if n < 32768 { reveal_with_fuel(base32,3); }
    else if n < 1048576 { reveal_with_fuel(base32,4); }
    else if n < 33554432 { reveal_with_fuel(base32,5); }
    else if n < 1073741824 { reveal_with_fuel(base32,6); }
    else { reveal_with_fuel(base32,7); }
}

}
