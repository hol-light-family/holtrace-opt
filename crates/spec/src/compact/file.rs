//! Evaluation of a HOLTrace-c file, line by line. This is the starting point of its
//! semantics: `validates` relates the bytes to the final replay tables, and
//! `accepts_bytes` also asks for theorem names.
use super::Record;
use super::lemma;
use super::cursor::*;
use super::eval::*;
use super::goals::*;
use super::machine::*;
use super::terms::*;
use super::wire::*;
use crate::trace::syntax::*;
use crate::trace::state::St;
use vstd::prelude::*;

verus! {

pub open spec fn ended<A>(r: Out<A>) -> Out<A> {
    match r { Some((s,_)) if finished(s.macros,s.input) => r, _ => None }
}

pub open spec fn save_numbered_type(s: State, r: Record) -> Option<State> {
    match push_type(s,r) {
        Some((k,i)) => Some(State { types: k.types.push(kernel(k).tys[i as int]), ..k }), None => None,
    }
}
pub open spec fn save_numbered_term(s: State, r: Record) -> Option<State> {
    match push_term(s,r) {
        Some((k,i)) => Some(State { terms: k.terms.push(kernel(k).tms[i as int]), ..k }), None => None,
    }
}
pub open spec fn declaration(s: State, r: Record) -> Option<State> {
    match append(s,r) {
        Some(k) => Some(number_thm(k,kernel(s).ths.len())), None => None,
    }
}

pub open spec fn line(s: State, c: Command, run: Run, fuel: nat) -> Option<State> {
    match c {
        Command::TyVar(n) => save_numbered_type(s,Record::TyVar(n)),
        Command::TyApp(n,args) =>
            if forall|i:int| 0 <= i < args.len() ==> #[trigger] args[i] < s.types.len() {
                match save_types(s,args.map_values(|i:nat| s.types[i as int]),0) {
                    Some((s,ys)) => save_numbered_type(s,Record::TyApp(n,ys)), None => None,
                }
            } else { None },
        Command::Const(n,y) | Command::Var(n,y) => if y < s.types.len() {
            match save_type(s,s.types[y as int]) {
                Some((s,a)) => save_numbered_term(s,if c is Const { Record::Const(n,a) } else { Record::Var(n,a) }),
                None => None,
            }
        } else { None },
        Command::Axiom(t) | Command::Def(_,t) => if t < s.terms.len() {
            match save_term(s,s.terms[t as int]) {
                Some((s,a)) => declaration(s,match c { Command::Def(n,_) => Record::Def(n,a), _ => Record::Axiom(a) }),
                None => None,
            }
        } else { None },
        Command::TyDef(y,t,h,ns) =>
            if y < s.types.len() && t < s.terms.len() && h < s.thms.len() && ns.len() >= 3 {
                let q = and_then(save_type(s,s.types[y as int]), |s: State, a: nat|
                    and_then(save_term(s,s.terms[t as int]), |s: State, b: nat| Some((s,(a,b)))));
                match q {
                    Some((s,(a,b))) => declaration(s,Record::TyDef(a,b,s.thms[h as int],ns[0],ns[1],ns[2],ns.skip(3))),
                    None => None,
                }
            } else { None },
        Command::TyDef2(i) => declaration(s,Record::TyDef2(i)),
        Command::Name(n,h) =>
            if h < s.thms.len() { append(s,Record::Name(n,s.thms[h as int])) } else { None },
        Command::Macro(xs) => Some(State { macros: s.macros.push(xs), ..s }),
        Command::Term(xs) => match ended(term(State { input: start(xs), ..s },fuel)) {
            Some((s,t)) => Some(State { terms:s.terms.push(t), ..s }), None => None,
        },
        Command::Proof(xs) => match ended(run(State { input: start(xs), ..s },Goal::Any)) {
            Some((s,h)) => Some(number_thm(s,h)), None => None,
        },
        Command::Mp(i) => if s.mp is None && i < s.thms.len() {
            match declare_mp(s,s.thms[i as int]) { Some(m) => Some(State { mp:Some(m), ..s }), None => None }
        } else { None },
        Command::Digits(xs) => if s.digits is None {
            let r = and_then(term(State { input:start(xs), ..s },fuel), |s: State, z: Tm|
                and_then(term(s,fuel), |s: State, o: Tm|
                    and_then(term(s,fuel), |s: State, e: Tm| Some((s,(z,o,e))))));
            match ended(r) { Some((s,d)) => Some(State { digits:Some(d), ..s }), None => None }
        } else { None },
    }
}


pub open spec fn commands(xs: Seq<Command>, size: nat, use_rule: UseRule, find: FindRule, fuel: nat) -> Option<State>
    decreases xs.len()
{
    if xs.len()==0 { Some(initial(size)) } else {
        match commands(xs.drop_last(),size,use_rule,find,fuel) {
            Some(s) => line(s,xs.last(),|s:State,g:Goal| expression(s,g,use_rule,find,fuel),fuel),
            None => None,
        }
    }
}


/// Evaluate exactly the expressions of this file. Fuel can be arbitrarily
/// large and is used only to describe finite parsing and evaluation.
pub open spec fn evaluate(f: File, fuel: nat) -> Option<State> {
    commands(f.commands,f.recent,
        |s:State,op:u8,n:nat,g:Goal,e:bool,r:Run,from:RunFrom,f:nat| lemma::family(s,op,n,g,e,r,from,f),
        |s:State,g:Goal,r:Run,from:RunFrom,f:nat| lemma::find(s,g,r,from,f),
        fuel)
}

/// Validity of the supplied bytes, recording the resulting declarations and
/// named theorems even for a file with no named conclusions.
pub open spec fn validates(bytes: Seq<u8>, out: St) -> bool {
    exists|f:File,fuel:nat| #[trigger] parses(bytes,f) && (#[trigger] evaluate(f,fuel) matches Some(s) && kernel(s)==out)
}

/// Accept the file when it validates and contains every requested theorem.
pub open spec fn accepts_bytes(bytes: Seq<u8>, names: Seq<Name>, out: St) -> bool {
    validates(bytes,out) && forall|i:int| 0<=i<names.len() ==>
        crate::trace::state::has_name(out,#[trigger] names[i])
}

}
