//! Records written as HOLTrace-c commands in the plainest form: one rule for each
//! line and all references absolute.
use super::{Record, Proof};
use crate::trace::state::St;
use super::wire::{Command, File, Symbol, Symbols};
use vstd::prelude::*;
verus! {
pub open spec fn sym(op:u8,n:nat) -> Symbol { Symbol { op,number:n } }

pub open spec fn operands(op:u8,ps:Seq<(nat,nat)>) -> Symbols {
    ps.map_values(|p:(nat,nat)| seq![sym(op,p.0),sym(op,p.1)]).flatten()
}

pub open spec fn proof_tokens(p:Proof) -> Symbols {
    match p {
        Proof::Refl(t) | Proof::Assume(t) | Proof::Beta(t) =>
            seq![sym(match p { Proof::Refl(_) => b'r', Proof::Assume(_) => b'u', _ => b'b' },0),sym(b'%',t)],
        Proof::Abs(v,a) => seq![sym(b'f',0),sym(b'%',v),sym(b'#',a)],
        Proof::MkComb(a,b) | Proof::Trans(a,b) | Proof::EqMp(a,b) | Proof::Deduct(a,b) =>
            seq![sym(match p { Proof::MkComb(..) => b'e',Proof::Trans(..) => b'v',Proof::EqMp(..) => b'q',_ => b'z' },0),
                sym(b'#',a),sym(b'#',b)],
        Proof::Inst(a,ps) | Proof::InstType(a,ps) =>
            seq![sym(if p is Inst { b's' } else { b't' },ps.len()),sym(b'#',a)]
              + operands(if p is Inst { b'%' } else { b'&' },ps),
    }
}

pub open spec fn command(r:Record) -> Command {
    match r {
        Record::TyVar(n) => Command::TyVar(n),
        Record::TyApp(n,ys) => Command::TyApp(n,ys),
        Record::Const(n,y) => Command::Const(n,y), Record::Var(n,y) => Command::Var(n,y),
        Record::App(f,x) | Record::Abs(f,x) =>
            Command::Term(seq![sym(if r is App {b'@'} else {b'\\'},0),sym(b'%',f),sym(b'%',x)]),
        Record::Prove(p) => Command::Proof(proof_tokens(p)),
        Record::Name(n,i) => Command::Name(n,i), Record::Def(n,i) => Command::Def(n,i),
        Record::Axiom(i) => Command::Axiom(i), Record::TyDef2(i) => Command::TyDef2(i),
        Record::TyDef(y,p,h,n,a,b,vs) => Command::TyDef(y,p,h,seq![n,a,b]+vs),
    }
}

pub open spec fn ordered(s:St,r:Record)->bool {
    match r {
        Record::Prove(Proof::Inst(_,pairs)) => !pairs.map_values(|p:(nat,nat)|s.tms[p.0 as int]).no_duplicates(),
        _ => false,
    }
}

pub open spec fn command_in(s:St,r:Record)->Command {
    match r {
        Record::Prove(Proof::Inst(i,ps)) if ordered(s,r) => Command::Proof(
            seq![sym(b'o',ps.len()),sym(b'#',i)] + operands(b'%',ps)),
        _=>command(r),
    }
}

pub open spec fn file(rs:Seq<Record>) -> File
    decreases rs.len()
{
    if rs.len()==0 { File {recent:0,commands:seq![]} } else {
        let prefix=rs.drop_last();
        let s=super::replay(prefix)->Some_0;
        File {recent:0,commands:file(prefix).commands.push(command_in(s,rs.last()))}
    }
}

}
