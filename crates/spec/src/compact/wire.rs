//! The bytes of HOLTrace-c files. `parses` relates a file to its `Command`s.
//! For a line with an expression, this gives only the sequence of symbols. Goals and
//! macros determine where each argument ends, so `eval.rs` groups them.
use crate::spelling::read::{self, Field};
use vstd::prelude::*;
use vstd::string::*;

verus! {

/// A symbol of an expression, with its number if it has one
pub struct Symbol { pub op: u8, pub number: nat }
pub type Symbols = Seq<Symbol>;

/// A line. The numbers are references, and expressions are not yet grouped.
pub enum Command {
    TyVar(Seq<u8>), TyApp(Seq<u8>, Seq<nat>),
    Const(Seq<u8>, nat), Var(Seq<u8>, nat),
    Axiom(nat), Def(Seq<u8>, nat), TyDef(nat, nat, nat, Seq<Seq<u8>>),
    TyDef2(nat), Name(Seq<u8>, nat),
    Term(Symbols), Proof(Symbols), Macro(Symbols), Digits(Symbols), Mp(nat),
}

/// A file: the number in its first line, and the other lines
pub struct File { pub recent: nat, pub commands: Seq<Command> }

/// Symbols that are followed by a number
pub open spec fn numbered(op: u8) -> bool {
    matches!(op, b'#' | b'-' | b's' | b'o' | b't' | b'a' | b'i' | b'j' | b'k' | b'l'
        | b'{' | b'}' | b'[' | b']' | b'%' | b'~' | b'$' | b'X' | b'Y' | b'&' | b'!')
}

/// Symbols without a number
pub open spec fn unnumbered(op: u8) -> bool {
    matches!(op, b'.' | b'*' | b'_' | b'r' | b'u' | b'b' | b'e' | b'f' | b'v' | b'w'
        | b'p' | b'q' | b'z' | b'y' | b'h' | b'g' | b'x' | b'm' | b'n'
        | b';' | b',' | b'@' | b'\\' | b'?')
}

pub open spec fn digit_value(c:u8) -> int { read::digit(c) }

pub open spec fn digits(b: Seq<u8>, i: int, acc: nat) -> Field
    decreases b.len() - i
{
    if acc >= 0x1_0000_0000nat { read::invalid() }
    else if 0 <= i < b.len() && read::digit(b[i]) >= 0 {
        digits(b, i+1, (32 * acc + read::digit(b[i])) as nat)
    } else { Field { end: i, value: acc } }
}

pub open spec fn number(b: Seq<u8>, i: int, blank: bool) -> Field {
    if !(0 <= i < b.len()) || read::digit(b[i]) < 0 { read::invalid() }
    else {
        let f = digits(b, i, 0);
        if blank && 0 <= f.end < b.len() && b[f.end] == b' ' {
            Field { end: f.end + 1, value: f.value }
        } else { f }
    }
}

pub open spec fn token(b: Seq<u8>, i: int) -> Option<(Symbol,int)> {
    if !(0 <= i < b.len()) { None } else {
        let op = b[i];
        let f = if numbered(op) { number(b,i+1,false) }
                else if unnumbered(op) { Field { end:i+1,value:0 } }
                else { read::invalid() };
        if i < f.end <= b.len() && (op != b'Y' || f.value < 0x4000_0000nat) {
            Some((Symbol { op,number:f.value },f.end))
        } else { None }
    }
}

pub open spec fn symbols(b: Seq<u8>, i: int) -> Option<Symbols>
    decreases b.len() - i
{
    if i == b.len() { Some(seq![]) } else {
        match token(b,i) {
            Some((x,j)) if i < j => match symbols(b,j) {
                Some(xs) => Some(seq![x]+xs), None => None,
            },
            _ => None,
        }
    }
}

pub proof fn digit_suffix(b: Seq<u8>, at:int, i:int, n:nat)
    requires 0 <= at <= i <= b.len()
    ensures ({ let f=digits(b,i,n); let z=digits(b.skip(at),i-at,n);
        z.value==f.value && (z.end<0 <==> f.end<0) && z.end==(if f.end<0 { -1 } else { f.end-at }) })
    decreases b.len()-i
{
    digit_bounds(b,i,n);
    if i < b.len() {
        assert(b.skip(at)[i-at]==b[i]);
        if n < 0x1_0000_0000nat && read::digit(b[i]) >= 0 { digit_suffix(b,at,i+1,(32*n+read::digit(b[i])) as nat); }
    }
}

pub proof fn number_suffix(b: Seq<u8>, at:int, i:int, blank:bool)
    requires 0 <= at <= i <= b.len()
    ensures ({ let f=number(b,i,blank); let z=number(b.skip(at),i-at,blank);
        z.value==f.value && (z.end<0 <==> f.end<0) && z.end==(if f.end<0 { -1 } else { f.end-at }) })
{
    if i < b.len() {
        assert(b.skip(at)[i-at]==b[i]);
        digit_suffix(b,at,i,0);
        let j=digits(b,i,0).end;
        if at<=j<b.len() { assert(b.skip(at)[j-at]==b[j]); }
        if j>=0 { digit_bounds(b,i,0); }
    }
}

pub proof fn digit_bounds(b:Seq<u8>, i:int, n:nat)
    requires 0<=i<=b.len()
    ensures digits(b,i,n).end == -1 || i<=digits(b,i,n).end<=b.len()
    decreases b.len()-i
{
    if n < 0x1_0000_0000nat && i<b.len() && read::digit(b[i])>=0 {
        digit_bounds(b,i+1,(32*n+read::digit(b[i])) as nat);
    }
}

pub proof fn token_suffix(b:Seq<u8>,i:int)
    requires 0<=i<=b.len()
    ensures ({ let r=token(b,i); let q=token(b.skip(i),0);
        match r { Some((x,j)) => q==Some((x,j-i)), None => q is None } })
{
    if i<b.len() {
        assert(b.skip(i)[0]==b[i]);
        number_suffix(b,i,i+1,false);
    }
}

/// Tokenization is independent of the bytes preceding an expression.
pub proof fn symbols_suffix(b: Seq<u8>, start: int, i: int)
    requires 0 <= start <= i <= b.len()
    ensures symbols(b,i) == symbols(b.skip(start),i-start)
    decreases b.len()-i
{
    if i < b.len() {
        token_suffix(b,i);
        token_suffix(b.skip(start),i-start);
        assert(b.skip(start).skip(i-start) =~= b.skip(i));
        if let Some((_,j)) = token(b,i) {
            symbols_suffix(b,start,j);
        }
    }
}

proof fn printable_digits(b: Seq<u8>, i: int, acc: nat, at: int)
    requires 0 <= i <= at < digits(b,i,acc).end, i <= b.len()
    ensures 32 <= b[at] <= 126
    decreases b.len()-i
{
    if i < at {
        printable_digits(b,i+1,(32*acc+read::digit(b[i])) as nat,at);
    }
}

proof fn printable_symbol_byte(b: Seq<u8>, i: int, at: int)
    requires 0 <= i <= at < b.len(), symbols(b,i) is Some
    ensures 32 <= b[at] <= 126
    decreases b.len()-i
{
    let (_,j) = token(b,i)->Some_0;
    if at >= j { printable_symbol_byte(b,j,at); }
    else if at > i { printable_digits(b,i+1,0,at); }
}

/// All bytes of a tokenized expression fit the compact record alphabet.
pub proof fn expression_printable(b: Seq<u8>)
    requires b.len()>0, 32<=b[0]<=126, symbols(b,1) is Some
    ensures printable(b)
{
    assert forall|i:int| 0<=i<b.len() implies 32<=#[trigger] b[i]<=126 by {
        if i>0 { printable_symbol_byte(b,1,i); }
    }
}

pub open spec fn arguments(b: Seq<u8>, i: int, count: nat) -> Option<(Seq<nat>, int)>
    decreases count
{
    if count == 0 { Some((seq![], i)) } else {
        let f = number(b, i, true);
        if f.end < 0 { None } else {
            match arguments(b, f.end, (count-1) as nat) {
                Some((xs, j)) => Some((seq![f.value] + xs, j)),
                None => None,
            }
        }
    }
}

pub open spec fn delimited(b: Seq<u8>, start: int, i: int, acc: Seq<Seq<u8>>) -> Option<Seq<Seq<u8>>> {
    read::names(b,start,i,acc)
}

pub proof fn delimited_suffix(b:Seq<u8>,at:int,start:int,i:int,acc:Seq<Seq<u8>>)
    requires 0<=at<=start<=i<=b.len()
    ensures delimited(b,start,i,acc)==delimited(b.skip(at),start-at,i-at,acc)
    decreases b.len()-i
{
    if i<b.len() {
        assert(b.skip(at)[i-at]==b[i]);
        if b[i]==b']' {
            assert(b.subrange(start,i) =~= b.skip(at).subrange(start-at,i-at));
            delimited_suffix(b,at,i+1,i+1,acc.push(b.subrange(start,i)));
        } else { delimited_suffix(b,at,start,i+1,acc); }
    }
}

pub proof fn delimited_step(b: Seq<u8>, start: int, i: int, acc: Seq<Seq<u8>>)
    requires 0 <= start <= i <= b.len()
    ensures delimited(b,start,i,acc) == if i == b.len() {
        if start == i { Some(acc) } else { None }
    } else if b[i]==b']' { delimited(b,i+1,i+1,acc.push(b.subrange(start,i))) }
    else { delimited(b,start,i+1,acc) }
{}

#[verifier::opaque]
pub open spec fn command_body(b: Seq<u8>) -> Option<Command> {
    if b.len()==0 { None } else {
        let op=b[0];
        match op {
            b'=' | b':' | b'!' | b'N' | b'M' => match symbols(b, 1) {
                Some(xs) => match op {
                    b'=' => Some(Command::Proof(xs)), b':' => Some(Command::Term(xs)),
                    b'!' => Some(Command::Macro(xs)), b'N' => Some(Command::Digits(xs)),
                    _ => if xs.len() == 1 && xs[0].op == b'#' {
                        Some(Command::Mp(xs[0].number))
                    } else { None },
                },
                None => None,
            },
            b'a' => if b.len() > 1 { Some(Command::TyVar(b.skip(1))) } else { None },
            b'b' => {
                let f = number(b, 1, true);
                if f.end < 0 { None } else {
                    match arguments(b, f.end, f.value) {
                        Some((xs, i)) if 0 <= i < b.len() => Some(Command::TyApp(b.skip(i), xs)),
                        _ => None,
                    }
                }
            },
            b'c' | b'd' | b'C' | b'/' => {
                let f = number(b, 1, true);
                if 0 <= f.end < b.len() {
                    let n = b.skip(f.end);
                    Some(match op {
                        b'c' => Command::Const(n, f.value), b'd' => Command::Var(n, f.value),
                        b'C' => Command::Def(n, f.value), _ => Command::Name(n, f.value),
                    })
                } else { None }
            },
            b'X' | b'D' => {
                let f = number(b, 1, true);
                if f.end == b.len() {
                    Some(if op == b'X' { Command::Axiom(f.value) } else { Command::TyDef2(f.value) })
                } else { None }
            },
            b'A' => {
                let y = number(b, 1, true);
                let t = number(b, y.end, true);
                let h = number(b, t.end, true);
                if 0 <= h.end < b.len() && b[h.end] == b']' {
                    match delimited(b, h.end+1, h.end+1, seq![]) {
                        Some(ns) if ns.len() >= 3 => Some(Command::TyDef(y.value,t.value,h.value,ns)),
                        _ => None,
                    }
                } else { None }
            },
            _ => None,
        }
    }
}

pub open spec fn plain_tag(c:u8) -> bool {
    matches!(c,b'a'|b'b'|b'c'|b'd'|b'X'|b'C'|b'A'|b'D'|b'/')
}

pub open spec fn printable(b:Seq<u8>) -> bool {
    forall|i:int| 0<=i<b.len() ==> 32<=#[trigger] b[i]<=126
}

/// Each command record ends with LF and its payload consists of printable bytes.
pub open spec fn command(line: Seq<u8>) -> Option<Command> {
    if read::framed(line) { command_body(line.drop_last()) } else { None }
}

pub const HEADER: &str = "HOLTrace-c ";
pub open spec fn header_body(b: Seq<u8>) -> Option<nat> {
    let prefix = HEADER.spec_bytes();
    if b.len() < prefix.len() || b.take(prefix.len() as int) != prefix { None } else {
        let f = number(b,prefix.len() as int,false);
        if f.end == b.len() { Some(f.value) } else { None }
    }
}

pub proof fn header_printable(b:Seq<u8>)
    requires header_body(b) is Some
    ensures printable(b)
{
    reveal_strlit("HOLTrace-c ");
    is_ascii_spec_bytes(HEADER);
    assert(is_ascii(HEADER));
    let prefix=HEADER.spec_bytes();
    let i=prefix.len() as int;
    assert(b.take(i)==prefix);
    assert forall|j:int| 0<=j<b.len() implies 32<=#[trigger] b[j]<=126 by {
        if j<i {
            assert(b[j]==prefix[j] && prefix[j]==HEADER@[j] as u8);
        } else {
            printable_digits(b,i,0,j);
        }
    }
}

pub open spec fn header(line: Seq<u8>) -> Option<nat> {
    if read::framed(line) { header_body(line.drop_last()) } else { None }
}

pub open spec fn decode(records: Seq<Seq<u8>>) -> Option<File>
    decreases records.len()
{
    if records.len() == 0 { None }
    else if records.len() == 1 {
        match header(records[0]) { Some(n) => Some(File { recent: n, commands: seq![] }), None => None }
    } else {
        match (decode(records.drop_last()), command(records.last())) {
            (Some(f), Some(c)) => Some(File { commands: f.commands.push(c), ..f }),
            _ => None,
        }
    }
}

pub open spec fn parses(bytes: Seq<u8>, file: File) -> bool {
    exists|records: Seq<Seq<u8>>| #[trigger] decode(records) == Some(file) && records.flatten() == bytes
}

/// Every record in a decoded file ends in exactly one LF.
proof fn decoded_framing(rs: Seq<Seq<u8>>)
    requires decode(rs) is Some
    ensures rs.len()>0, forall|i:int| 0<=i<rs.len() ==> read::lf_record(#[trigger] rs[i])
    decreases rs.len()
{
    if rs.len()>1 { decoded_framing(rs.drop_last()); }
    if rs.len()==1 { assert(header(rs[0]) is Some); }
    let last=rs.last();
    assert(read::framed(last));
    assert(read::lf_record(last));
    assert forall|i:int| 0<=i<rs.len() implies read::lf_record(#[trigger] rs[i]) by {
        if i+1<rs.len() { assert(rs.drop_last()[i]==rs[i]); }
    }
}

/// The bytes determine both the record boundaries and the decoded commands.
pub proof fn parse_unique(bytes: Seq<u8>, a: File, b: File)
    requires parses(bytes, a), parses(bytes, b)
    ensures a == b
{
    let xs = choose|rs: Seq<Seq<u8>>| #[trigger] decode(rs) == Some(a) && rs.flatten() == bytes;
    let ys = choose|rs: Seq<Seq<u8>>| #[trigger] decode(rs) == Some(b) && rs.flatten() == bytes;
    decoded_framing(xs);
    decoded_framing(ys);
    read::record_prefix(xs, ys);
    read::record_prefix(ys, xs);
    assert(xs =~= ys);
}

pub proof fn parsed_ends_in_lf(bytes: Seq<u8>, f: File)
    requires parses(bytes,f)
    ensures bytes.len()>0 && bytes.last()==10u8
{
    let rs=choose|rs:Seq<Seq<u8>>| #[trigger] decode(rs)==Some(f) && rs.flatten()==bytes;
    decoded_framing(rs);
    let pre=rs.drop_last();
    let last=rs.last();
    assert(rs =~= pre.push(last));
    pre.lemma_flatten_push(last);
    assert(read::lf_record(rs[rs.len()-1]));
    assert(bytes.last()==last.last());
}

proof fn decoded_prefix(prefix: Seq<Seq<u8>>, rs: Seq<Seq<u8>>)
    requires prefix.len()>0, prefix.is_prefix_of(rs), decode(rs) is Some
    ensures decode(prefix) matches Some(p) && decode(rs) matches Some(f)
        && p.recent == f.recent && p.commands.is_prefix_of(f.commands)
    decreases rs.len()-prefix.len()
{
    if prefix.len()==rs.len() { assert(prefix =~= rs); } else {
        assert(prefix.is_prefix_of(rs.drop_last()));
        decoded_prefix(prefix,rs.drop_last());
        let p = decode(prefix)->Some_0;
        let f = decode(rs.drop_last())->Some_0;
        let full = decode(rs)->Some_0;
        assert(f.commands.is_prefix_of(full.commands));
        assert(p.commands.is_prefix_of(full.commands));

    }
}

/// A parsed file starts with the commands decoded from any complete
/// record prefix of its bytes, with the same recent-theorem window.
pub proof fn parsed_prefix(rs: Seq<Seq<u8>>, p: File, bytes: Seq<u8>, f: File)
    requires decode(rs) == Some(p), rs.flatten().is_prefix_of(bytes), parses(bytes,f)
    ensures p.recent == f.recent, p.commands.is_prefix_of(f.commands)
{
    let full = choose|ss:Seq<Seq<u8>>| #[trigger] decode(ss)==Some(f) && ss.flatten()==bytes;
    decoded_framing(rs);
    decoded_framing(full);
    read::record_prefix(rs,full);
    decoded_prefix(rs,full);
}

/// The syntax error at this record persists in any extension of its bytes.
pub proof fn rejected_prefix(rs: Seq<Seq<u8>>, bytes: Seq<u8>)
    requires rs.len()>0, decode(rs) is None, rs.flatten().is_prefix_of(bytes),
        forall|i:int| 0<=i<rs.len() ==> read::lf_record(#[trigger] rs[i])
    ensures forall|f:File| !#[trigger] parses(bytes,f)
{
    assert forall|f:File| !#[trigger] parses(bytes,f) by {
        if parses(bytes,f) {
            let full=choose|ss:Seq<Seq<u8>>| #[trigger] decode(ss)==Some(f) && ss.flatten()==bytes;
            decoded_framing(full);
            read::record_prefix(rs,full);
            decoded_prefix(rs,full);
        }
    }
}

}
