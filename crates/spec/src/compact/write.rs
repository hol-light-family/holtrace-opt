//! The bytes of HOLTrace-c commands. `conversion/wire.rs` proves that reading them
//! gives the same commands.
use super::wire::*;
use crate::spelling;
use vstd::prelude::*;
use vstd::string::*;

verus! {

/// The bytes of an expression
pub open spec fn tokens(xs: Symbols) -> Seq<u8>
    decreases xs.len()
{
    if xs.len() == 0 { seq![] } else {
        let x = xs[0];
        seq![x.op] + (if numbered(x.op) { spelling::base32(x.number) } else { seq![] })
            + tokens(xs.drop_first())
    }
}

pub open spec fn writable_tokens(xs: Symbols) -> bool {
    forall|i:int| 0<=i<xs.len() ==> ({
        let x = #[trigger] xs[i];
        (unnumbered(x.op) && x.number == 0 || numbered(x.op) && x.number < 0x1_0000_0000nat)
            && (x.op != b'Y' || x.number < 0x4000_0000nat)
    })
}

/// The numbers and names of a command fit the format.
pub open spec fn writable(c: Command) -> bool {
    let name = |n: Seq<u8>| n.len()>0 && spelling::printable_name(n);
    match c {
        Command::TyVar(n) => name(n),
        Command::TyApp(n,ys) => name(n) && ys.len() < 0x1_0000_0000nat
            && forall|i:int| 0<=i<ys.len() ==> #[trigger] ys[i] < 0x1_0000_0000nat,
        Command::Const(n,i) | Command::Var(n,i) | Command::Def(n,i) | Command::Name(n,i) =>
            name(n) && i < 0x1_0000_0000nat,
        Command::Axiom(i) | Command::TyDef2(i) | Command::Mp(i) => i < 0x1_0000_0000nat,
        Command::TyDef(a,b,c,ns) => a < 0x1_0000_0000nat && b < 0x1_0000_0000nat && c < 0x1_0000_0000nat
            && ns.len()>=3 && forall|i:int| 0<=i<ns.len() ==> spelling::printable_name(#[trigger] ns[i]) && !ns[i].contains(b']'),
        Command::Proof(xs) | Command::Term(xs) | Command::Macro(xs) | Command::Digits(xs) => writable_tokens(xs),
    }
}

/// A line without its LF
pub open spec fn body(c: Command) -> Seq<u8> {
    match c {
        Command::TyVar(n) => seq![b'a'] + n,
        Command::TyApp(n,ys) => seq![b'b'] + spelling::field(ys.len()) + spelling::numbers(ys) + n,
        Command::Const(n,i) | Command::Var(n,i) | Command::Def(n,i) | Command::Name(n,i) => {
            let tag = match c { Command::Const(..) => b'c', Command::Var(..) => b'd', Command::Def(..) => b'C', _ => b'/' };
            seq![tag] + spelling::field(i) + n
        },
        Command::Axiom(i) | Command::TyDef2(i) =>
            seq![if c is Axiom { b'X' } else { b'D' }] + spelling::base32(i),
        Command::TyDef(a,b,c,ns) => seq![b'A'] + spelling::field(a) + spelling::field(b) + spelling::field(c) + seq![b']'] + spelling::delimited(ns),
        Command::Proof(xs) | Command::Term(xs) | Command::Macro(xs) | Command::Digits(xs) => {
            let tag = match c { Command::Proof(_) => b'=', Command::Term(_) => b':', Command::Macro(_) => b'!', _ => b'N' };
            seq![tag] + tokens(xs)
        },
        Command::Mp(i) => seq![b'M', b'#'] + spelling::base32(i),
    }
}

/// The lines of a file, with their LFs
pub open spec fn lines(f: File) -> Seq<Seq<u8>> {
    let header = HEADER.spec_bytes() + spelling::base32(f.recent);
    seq![header.push(b'\n')] + f.commands.map_values(|c: Command| body(c).push(b'\n'))
}

pub open spec fn writable_file(f: File) -> bool {
    f.recent < 0x1_0000_0000nat && forall|i:int| 0<=i<f.commands.len() ==> writable(#[trigger] f.commands[i])
}

}
