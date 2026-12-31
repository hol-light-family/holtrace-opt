//! HOLTrace-c after evaluation: a sequence of primitive records.
//!
//! A `Record` declares one object or applies one primitive rule, and refers to
//! others by absolute number. `replay` gives its meaning through the steps of
//! `trace/mod.rs`. Applications and abstractions have no type here.
//!
//! A file contains nested expressions instead. `wire.rs` defines its bytes, and
//! `file.rs` evaluates it to such records. `encode` gives the records for a
//! HOLTrace 1 trace.
use crate::trace::{self, Line, Trace};
use crate::trace::state::*;
use crate::trace::syntax::*;
use vstd::prelude::*;

pub mod wire;
pub mod explicit;
pub mod write;
pub mod cursor;
pub mod compression;
pub mod goals;
pub mod machine;
pub mod terms;
pub mod derived;
pub mod eval;
pub mod file;
pub mod fuel;
pub mod lemma;

verus! {

/// An expression after '=' with no goal. Each letter here stands for a term
/// reference %n, a type reference &n, or a theorem reference #n as indicated.
pub enum Proof {
    Refl(nat), Assume(nat), Beta(nat),             // r%t, u%t, b%t
    MkComb(nat, nat), Trans(nat, nat),             // e#a#b, v#a#b
    EqMp(nat, nat), Deduct(nat, nat), Abs(nat, nat), // q#a#b, z#a#b, f%v#a
    Inst(nat, Seq<(nat, nat)>),                   // s<count>#a(%v%t)*
    InstType(nat, Seq<(nat, nat)>),               // t<count>#a(&v&y)*
}

pub enum Record {
    TyVar(Name), TyApp(Name, Seq<nat>), Const(Name, nat), Var(Name, nat),
    App(nat, nat), Abs(nat, nat),                 // :@%f%x, :\%v%b
    Prove(Proof),
    Axiom(nat), Def(Name, nat), TyDef(nat, nat, nat, Name, Name, Name, Seq<Name>),
    TyDef2(nat), Name(Name, nat),
}

pub open spec fn rule(p: Proof) -> Line {
    match p {
        Proof::Refl(t) => Line::Refl(t), Proof::Assume(t) => Line::Assume(t),
        Proof::Beta(t) => Line::Beta(t), Proof::Abs(v, a) => Line::AbsR(v, a),
        Proof::MkComb(a, b) => Line::MkComb(a, b), Proof::Trans(a, b) => Line::Trans(a, b),
        Proof::EqMp(a, b) => Line::EqMp(a, b), Proof::Deduct(a, b) => Line::Deduct(a, b),
        Proof::Inst(a, xs) => Line::Inst(a, xs), Proof::InstType(a, xs) => Line::InstType(a, xs),
    }
}

/// Compact applications and abstractions carry no result type annotation.
pub open spec fn step(s: St, r: Record) -> Option<St> {
    match r {
        Record::App(f, x) => {
            if f < s.tms.len() && x < s.tms.len() {
                let fun = s.tms[f as int];
                let arg = s.tms[x as int];
                if is_fun(type_of(fun)) && dom(type_of(fun)) == type_of(arg) {
                    Some(add_tm(s, comb(fun, arg)))
                } else { None }
            } else { None }
        }
        Record::Abs(v, b) => {
            if v < s.tms.len() && b < s.tms.len() {
                match s.tms[v as int] {
                    Tm::Var(n, ty) => Some(add_tm(s, abs(n, ty, s.tms[b as int]))),
                    _ => None,
                }
            } else { None }
        }
        Record::Name(n, _) if n.len() == 0 => None,
        _ => match instruction(r) { Some(l) => trace::step(s, l), None => None },
    }
}

/// Compact declarations and primitive rules with the same operands as ordinary replay.
pub open spec fn instruction(r: Record) -> Option<Line> {
    match r {
        Record::Abs(..) | Record::App(..) => None,
        Record::TyVar(n) => Some(Line::TyVar(n)),
        Record::TyApp(n, tys) => Some(Line::TyApp(n, tys)),
        Record::Const(n, y) => Some(Line::Const(n, y)),
        Record::Var(n, y) => Some(Line::Var(n, y)),
        Record::Prove(p) => Some(rule(p)),
        Record::Axiom(t) => Some(Line::Axiom(t)),
        Record::Def(n, t) => Some(Line::Def(n, t)),
        Record::TyDef(y, p, a, n, abs, rep, vs) =>
            Some(Line::TyDef(y, p, a, n, abs, rep, vs)),
        Record::TyDef2(i) => Some(Line::TyDef2(i)),
        Record::Name(n, h) => Some(Line::Name(n, h)),
    }
}

pub open spec fn replay(records: Seq<Record>) -> Option<St>
    decreases records.len()
{
    if records.len() == 0 { Some(init()) } else {
        match replay(records.drop_last()) {
            Some(s) => step(s, records.last()), None => None,
        }
    }
}

/// A claim checks the last inference but allocates no object in the decoded
/// replay tables. Its theorem number was resolved when the ordinary file was read.
pub open spec fn explicit(l: Line) -> Option<Record> {
    match l {
        Line::Claim(_) => None,
        Line::TyVar(n) => Some(Record::TyVar(n)), Line::TyApp(n, a) => Some(Record::TyApp(n, a)),
        Line::Const(n, y) => Some(Record::Const(n, y)), Line::Var(n, y) => Some(Record::Var(n, y)),
        Line::Comb(_, f, x) => Some(Record::App(f, x)), Line::Abs(_, v, b) => Some(Record::Abs(v, b)),
        Line::Refl(t) => Some(Record::Prove(Proof::Refl(t))),
        Line::Assume(t) => Some(Record::Prove(Proof::Assume(t))),
        Line::Beta(t) => Some(Record::Prove(Proof::Beta(t))),
        Line::AbsR(v, a) => Some(Record::Prove(Proof::Abs(v, a))),
        Line::MkComb(a, b) => Some(Record::Prove(Proof::MkComb(a, b))),
        Line::Trans(a, b) => Some(Record::Prove(Proof::Trans(a, b))),
        Line::EqMp(a, b) => Some(Record::Prove(Proof::EqMp(a, b))),
        Line::Deduct(a, b) => Some(Record::Prove(Proof::Deduct(a, b))),
        Line::Inst(a, ps) => Some(Record::Prove(Proof::Inst(a, ps))),
        Line::InstType(a, ps) => Some(Record::Prove(Proof::InstType(a, ps))),
        Line::Axiom(t) => Some(Record::Axiom(t)), Line::Def(n, t) => Some(Record::Def(n, t)),
        Line::TyDef(y, p, a, n, abs, rep, vs) => Some(Record::TyDef(y, p, a, n, abs, rep, vs)),
        Line::TyDef2(i) => Some(Record::TyDef2(i)), Line::Name(n, h) => Some(Record::Name(n, h)),
    }
}

pub open spec fn encode(t: Trace) -> Seq<Record>
    decreases t.len()
{
    if t.len() == 0 { seq![] } else {
        let prefix = encode(t.drop_last());
        match explicit(t.last()) { Some(r) => prefix.push(r), None => prefix }
    }
}
pub open spec fn file_bytes(rs: Seq<Record>) -> Seq<u8> {
    write::lines(explicit::file(rs)).flatten()
}

pub open spec fn writable_file(rs: Seq<Record>) -> bool {
    write::writable_file(explicit::file(rs))
}

/// Grammar and validity of canonical, fully explicit files.
pub open spec fn canonical_file(file: Seq<u8>, s: St) -> bool {
    exists|rs: Seq<Record>| #[trigger] file_bytes(rs) == file && writable_file(rs) && replay(rs) == Some(s)
}

}
