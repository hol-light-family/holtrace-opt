//! Reading digits, delimited names and lines, for both formats.
use vstd::prelude::*;

verus! {

/// The value of a base-32 digit, or -1 for any other byte
pub open spec fn digit(c: u8) -> int {
    if 48 <= c <= 57 { c - 48 } else if 65 <= c <= 86 { c - 55 } else { -1 }
}

/// A negative end position denotes a syntax error and propagates to later fields.
pub struct Field { pub end: int, pub value: nat }
pub open spec fn invalid() -> Field { Field { end: -1, value: 0 } }

/// Names between consecutive ']' delimiters, including empty names.
pub open spec fn names(b: Seq<u8>, start: int, i: int, acc: Seq<Seq<u8>>) -> Option<Seq<Seq<u8>>>
    decreases b.len() - i
{
    if !(0 <= start <= i <= b.len()) { None }
    else if i == b.len() { if start == i { Some(acc) } else { None } }
    else if b[i] == 93 { names(b, i + 1, i + 1, acc.push(b.subrange(start, i))) }
    else { names(b, start, i + 1, acc) }
}

/// One record as supplied by an LF-delimited byte reader.
pub open spec fn lf_record(line: Seq<u8>) -> bool {
    line.len() > 0 && line.last() == 10 &&
        forall|i: int| 0 <= i < line.len() - 1 ==> #[trigger] line[i] != 10
}

/// A line of printable ASCII with its LF
pub open spec fn framed(line: Seq<u8>) -> bool {
    line.len() > 0 && line.last() == 10 &&
        forall|i: int| 0 <= i < line.len() - 1 ==> 32 <= #[trigger] line[i] <= 126
}

/// LF framing makes the record boundaries in a byte prefix unique.
pub proof fn record_prefix(rs: Seq<Seq<u8>>, ss: Seq<Seq<u8>>)
    requires rs.flatten().is_prefix_of(ss.flatten()),
        forall|i: int| 0 <= i < rs.len() ==> lf_record(#[trigger] rs[i]),
        forall|i: int| 0 <= i < ss.len() ==> lf_record(#[trigger] ss[i])
    ensures rs.is_prefix_of(ss)
    decreases rs.len()
{
    if rs.len() == 0 { return; }
    reveal(Seq::flatten);
    let a=rs[0];
    assert(lf_record(a));
    assert(rs.flatten() == a + rs.drop_first().flatten());
    if ss.len() == 0 { assert(ss.flatten().len() == 0); return; }
    let b=ss[0];
    assert(lf_record(b));
    assert(ss.flatten() == b + ss.drop_first().flatten());
    if a.len() < b.len() {
        let i=a.len()-1; assert(rs.flatten()[i]==a[i] && ss.flatten()[i]==b[i]);
    }
    if b.len() < a.len() {
        let i=b.len()-1; assert(rs.flatten()[i]==a[i] && ss.flatten()[i]==b[i]);
    }
    assert(a =~= b) by {
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==b[i] by {
            assert(rs.flatten()[i]==a[i] && ss.flatten()[i]==b[i]);
        }
    }
    let p=rs.drop_first(); let q=ss.drop_first();
    assert(p.flatten().is_prefix_of(q.flatten())) by {
        assert forall|i:int| 0<=i<p.flatten().len() implies #[trigger] p.flatten()[i]==q.flatten()[i] by {
            assert(rs.flatten()[a.len()+i]==p.flatten()[i] && ss.flatten()[b.len()+i]==q.flatten()[i]);
        }
    }
    assert forall|i:int| 0<=i<p.len() implies lf_record(#[trigger] p[i]) by { assert(p[i]==rs[i+1]); }
    assert forall|i:int| 0<=i<q.len() implies lf_record(#[trigger] q[i]) by { assert(q[i]==ss[i+1]); }
    record_prefix(p,q);
    assert forall|i:int| 0<=i<rs.len() implies #[trigger] rs[i]==ss[i] by {
        if i>0 { assert(p[i-1]==rs[i] && q[i-1]==ss[i]); }
    }
}
}
