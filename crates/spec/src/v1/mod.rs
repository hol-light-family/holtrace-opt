//! The bytes of HOLTrace 1 files, with and without claims.
//!
//! `instruction` decodes one line and `decode` a file. The result is a sequence
//! of `Line`s, whose meaning `trace/mod.rs` defines. `accepts_bytes` combines
//! both: the file decodes, replays, and names the requested theorems.
//!
//! Positions and table indices are mathematical integers, so the specification has
//! no size limits. In a file with claims, theorem references count the claims.
use crate::trace::*;
use crate::trace::state::St;
use vstd::prelude::*;
use vstd::string::*;

pub use crate::spelling::read::*;
pub mod completeness;
pub mod soundness;
pub mod spelling;
pub mod write;

verus! {

/// The numbers of objects so far, which relative references need
pub struct State {
    pub types: nat, pub terms: nat, pub inferences: nat, pub definitions: nat,
    /// None selects inference numbering. Some maps claim numbers to inferences.
    pub claims: Option<Seq<nat>>,
}

pub open spec fn initial(claimed: bool) -> State {
    State { types: 0, terms: 0, inferences: 0, definitions: 0,
            claims: if claimed { Some(Seq::empty()) } else { None } }
}

/// The distance that one of the characters `!@#$%^&*()` stands for
pub open spec fn relative(c: u8) -> nat {
    match c { 33 => 1, 64 => 2, 35 => 3, 36 => 4, 37 => 5,
              94 => 6, 38 => 7, 42 => 8, 40 => 9, 41 => 10, _ => 0 }
}

/// A base-32 number and the blank after it, if there is one
pub open spec fn digits(b: Seq<u8>, i: int, value: nat) -> Field
    decreases b.len() - i
{
    if 0 <= i < b.len() && digit(b[i]) >= 0 {
        digits(b, i + 1, (32 * value + digit(b[i])) as nat)
    } else {
        Field { end: if 0 <= i < b.len() && b[i] == 32 { i + 1 } else { i }, value }
    }
}
/// Both workspace readers accept a lone separator as an encoding of zero.
pub open spec fn number(b: Seq<u8>, i: int) -> Field {
    if 0 <= i < b.len() && (digit(b[i]) >= 0 || b[i] == 32) { digits(b, i, 0) } else { invalid() }
}
/// A reference into a table with `count` entries: a character for 1 to 10 back,
/// `-n` for n back, or an absolute number
pub open spec fn reference(b: Seq<u8>, i: int, count: nat) -> Field {
    let k = if 0 <= i < b.len() { relative(b[i]) } else { 0 };
    if !(0 <= i < b.len()) { invalid() }
    else if k != 0 {
        if k <= count { Field { end: i + 1, value: (count - k) as nat } } else { invalid() }
    } else if b[i] == 45 {
        let f = number(b, i + 1);
        if f.end >= 0 && 0 < f.value <= count { Field { end: f.end, value: (count - f.value) as nat } }
        else { invalid() }
    } else {
        let f = number(b, i);
        if f.value < count { f } else { invalid() }
    }
}
/// A theorem reference, as the number of its inference
pub open spec fn theorem(b: Seq<u8>, i: int, s: State) -> Field {
    match s.claims {
        None => reference(b, i, s.inferences),
        Some(ids) => { let f = reference(b, i, ids.len());
            if f.end >= 0 { Field { end: f.end, value: ids[f.value as int] } } else { invalid() } },
    }
}
/// Reads exactly n references (type arguments).
pub open spec fn arguments(b: Seq<u8>, i: int, n: nat, count: nat) -> (int, Seq<nat>)
    decreases n
{
    if n == 0 { (i, seq![]) } else {
        let (end, a) = arguments(b, i, (n - 1) as nat, count);
        let f = reference(b, end, count);
        (f.end, a.push(f.value))
    }
}
/// Reads the term references of a claim to the end of the line.
pub open spec fn claim_args(b: Seq<u8>, i: int, count: nat, acc: Seq<nat>) -> Option<Seq<nat>>
    decreases b.len() - i
{
    if i == b.len() { Some(acc) } else {
        let f = reference(b, i, count);
        if i < f.end <= b.len() { claim_args(b, f.end, count, acc.push(f.value)) } else { None }
    }
}
/// Reads pairs of references to the end of the line.
pub open spec fn pairs(b: Seq<u8>, i: int, count: nat, acc: Seq<(nat, nat)>) -> Option<Seq<(nat, nat)>>
    decreases b.len() - i
{
    if i == b.len() { Some(acc) } else {
        let a = reference(b, i, count);
        let z = reference(b, a.end, count);
        if i < a.end < z.end <= b.len() { pairs(b, z.end, count, acc.push((a.value, z.value))) } else { None }
    }
}
/// The tag selects the table for each operand. A name occupies the remaining bytes.
#[verifier::opaque]
pub open spec fn instruction(s: State, b: Seq<u8>) -> Option<Line> {
    if b.len() == 0 { None } else { match b[0] {
        b'a' => if b.len() > 1 { Some(Line::TyVar(b.skip(1))) } else { None },
        b'b' => {
            let arity = number(b, 1);
            let (end, args) = arguments(b, arity.end, arity.value, s.types);
            if 0 <= end < b.len() { Some(Line::TyApp(b.skip(end), args)) } else { None }
        }
        b'c' | b'd' => {
            let ty = reference(b, 1, s.types);
            if 0 <= ty.end < b.len() {
                let name = b.skip(ty.end);
                Some(if b[0] == b'c' { Line::Const(name, ty.value) } else { Line::Var(name, ty.value) })
            } else { None }
        }
        b'e' | b'f' => {
            let ty = reference(b, 1, s.types);
            let first = reference(b, ty.end, s.terms);
            let second = reference(b, first.end, s.terms);
            if second.end != b.len() { None }
            else if b[0] == b'e' { Some(Line::Comb(ty.value, first.value, second.value)) }
            else { Some(Line::Abs(ty.value, first.value, second.value)) }
        }
        b'R' | b'U' | b'B' | b'X' => {
            let t = reference(b, 1, s.terms);
            if t.end != b.len() { None } else { Some(match b[0] {
                b'R' => Line::Refl(t.value), b'U' => Line::Assume(t.value),
                b'B' => Line::Beta(t.value), _ => Line::Axiom(t.value),
            }) }
        }
        b'E' | b'V' | b'P' | b'Z' => {
            let a = theorem(b, 1, s);
            let z = theorem(b, a.end, s);
            if z.end != b.len() { None } else { Some(match b[0] {
                b'E' => Line::MkComb(a.value, z.value), b'V' => Line::Trans(a.value, z.value),
                b'P' => Line::EqMp(a.value, z.value), _ => Line::Deduct(a.value, z.value),
            }) }
        }
        b'F' => {
            let v = reference(b, 1, s.terms);
            let a = theorem(b, v.end, s);
            if a.end == b.len() { Some(Line::AbsR(v.value, a.value)) } else { None }
        }
        b'S' | b'T' => {
            let a = theorem(b, 1, s);
            let count = if b[0] == b'S' { s.terms } else { s.types };
            if a.end < 0 { None } else { match pairs(b, a.end, count, seq![]) {
                Some(ps) => Some(if b[0] == b'S' { Line::Inst(a.value, ps) } else { Line::InstType(a.value, ps) }),
                None => None,
            } }
        }
        b'C' => {
            let t = reference(b, 1, s.terms);
            if 0 <= t.end < b.len() { Some(Line::Def(b.skip(t.end), t.value)) } else { None }
        }
        b'A' => {
            let ty = reference(b, 1, s.types);
            let pred = reference(b, ty.end, s.terms);
            let thm = theorem(b, pred.end, s);
            if !(0 <= thm.end < b.len()) || b[thm.end] != b']' { None }
            else { match names(b, thm.end + 1, thm.end + 1, seq![]) {
                Some(ns) if ns.len() >= 3 =>
                    Some(Line::TyDef(ty.value, pred.value, thm.value, ns[0], ns[1], ns[2], ns.skip(3))),
                _ => None,
            } }
        }
        b'D' => {
            let d = reference(b, 1, s.definitions);
            if d.end == b.len() { Some(Line::TyDef2(d.value)) } else { None }
        }
        b'/' => {
            let a = theorem(b, 1, s);
            if 0 <= a.end < b.len() { Some(Line::Name(b.skip(a.end), a.value)) } else { None }
        }
        b't' => {
            if s.claims is None || s.inferences == 0 || b.len() == 1 { None }
            else { match claim_args(b, 1, s.terms, seq![]) { Some(ts) => Some(Line::Claim(ts)), None => None } }
        }
        _ => None,
    } }
}

/// The numbers of objects after a line
pub open spec fn after(s: State, l: Line) -> State {
    match l {
        Line::TyVar(..) | Line::TyApp(..) => State { types: s.types + 1, ..s },
        Line::Const(..) | Line::Var(..) | Line::Comb(..) | Line::Abs(..) => State { terms: s.terms + 1, ..s },
        Line::Claim(_) => State { claims: Some(s.claims->Some_0.push((s.inferences - 1) as nat)), ..s },
        Line::Name(..) => s,
        Line::TyDef(..) => State { definitions: s.definitions + 1, inferences: s.inferences + 1, ..s },
        _ => State { inferences: s.inferences + 1, ..s },
    }
}

pub const CLAIMED_HEADER: &str = "HOLTrace 1\n";
pub const NOCLAIMS_HEADER: &str = "HOLTrace 1 noclaims\n";

pub open spec fn header_bytes(claimed: bool) -> Seq<u8> {
    if claimed { CLAIMED_HEADER.spec_bytes() } else { NOCLAIMS_HEADER.spec_bytes() }
}

pub proof fn headers_differ()
    ensures header_bytes(true) != header_bytes(false), framed(header_bytes(true)), framed(header_bytes(false))
{
    reveal_strlit("HOLTrace 1\n"); reveal_strlit("HOLTrace 1 noclaims\n");
    is_ascii_spec_bytes(CLAIMED_HEADER); is_ascii_spec_bytes(NOCLAIMS_HEADER);
    assert(is_ascii(CLAIMED_HEADER) && is_ascii(NOCLAIMS_HEADER));
    assert forall|i: int| 0 <= i < header_bytes(true).len()-1 implies 32 <= #[trigger] header_bytes(true)[i] <= 126 by {
        assert(header_bytes(true)[i] == CLAIMED_HEADER@[i] as u8);
    }
    assert forall|i: int| 0 <= i < header_bytes(false).len()-1 implies 32 <= #[trigger] header_bytes(false)[i] <= 126 by {
        assert(header_bytes(false)[i] == NOCLAIMS_HEADER@[i] as u8);
    }
}

/// Whether the first line announces claims, or None for any other first line
pub open spec fn header(line: Seq<u8>) -> Option<bool> {
    if line == header_bytes(true) { Some(true) }
    else if line == header_bytes(false) { Some(false) }
    else { None }
}
/// Some(None) for the lines `;` and `,`, which have no effect
pub open spec fn decode_line(s: State, line: Seq<u8>) -> Option<Option<Line>> {
    if !framed(line) || line.len() < 2 { None }
    else if line[0] == 59 || line[0] == 44 { Some(None) }
    else { match instruction(s, line.drop_last()) { Some(l) => Some(Some(l)), None => None } }
}

/// The decoded instructions of a sequence of LF-terminated records.
pub open spec fn decode(records: Seq<Seq<u8>>) -> Option<(State, Trace)>
    decreases records.len()
{
    if records.len() == 0 { None }
    else if records.len() == 1 {
        match header(records[0]) { Some(m) => Some((initial(m), seq![])), None => None }
    } else {
        match decode(records.drop_last()) {
            Some((s, t)) => match decode_line(s, records.last()) {
                Some(Some(l)) => Some((after(s, l), t.push(l))),
                Some(None) => Some((s, t)),
                None => None,
            },
            None => None,
        }
    }
}
/// The tables after replay, or None for an invalid file
pub open spec fn validate(records: Seq<Seq<u8>>) -> Option<St> {
    match decode(records) { Some((_, t)) => replay(t), None => None }
}
/// File accepted for the requested theorem names by the single-file checker.
pub open spec fn accepts(records: Seq<Seq<u8>>, requested: Seq<Seq<u8>>, state: St) -> bool {
    &&& validate(records) == Some(state)
    &&& state.names.len() > 0
    &&& forall|i: int| 0 <= i < requested.len() ==> crate::trace::state::has_name(state, #[trigger] requested[i])
}

/// Decoding relates an LF-delimited file to a sequence of instructions.
pub open spec fn decodes_bytes(data:Seq<u8>, t:Trace) -> bool {
    exists|rs:Seq<Seq<u8>>| (#[trigger] decode(rs) matches Some((_,u)) && u==t) && rs.flatten()==data
}

/// The theorem names in file order, including repeated name records.
pub open spec fn names_in(t: Trace) -> Seq<Seq<u8>>
    decreases t.len()
{
    if t.len()==0 { seq![] }
    else { match t.last() {
        Line::Name(n,_) => names_in(t.drop_last()).push(n),
        _ => names_in(t.drop_last()),
    }}
}

/// The file decodes, and these are its theorem names.
pub open spec fn lists_names(data:Seq<u8>,names:Seq<Seq<u8>>)->bool {
    exists|t:Trace| #[trigger] decodes_bytes(data,t) && names==names_in(t)
}

/// Replay all declarations and inferences, including files with no named theorem.
pub open spec fn replays_bytes(file: Seq<u8>, state: St) -> bool {
    exists|records:Seq<Seq<u8>>| #[trigger] validate(records)==Some(state) && records.flatten()==file
}

/// The records include their terminating LF, so concatenation recovers the file.
pub open spec fn accepts_bytes(file: Seq<u8>, requested: Seq<Seq<u8>>, state: St) -> bool {
    exists|records: Seq<Seq<u8>>| #[trigger] accepts(records, requested, state) && records.flatten() == file
}

}
