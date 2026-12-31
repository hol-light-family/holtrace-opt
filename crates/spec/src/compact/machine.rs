//! The state of an evaluation: the numbered objects, recent theorems, macros, the
//! remaining input, and the primitive records so far. An expression can add records
//! for objects without a number.
use crate::compact;
use super::{Record, Proof};
use super::cursor::*;
use super::goals::*;
use super::wire::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

/// The theorem of the line `M`, for modus ponens
pub struct Mp { pub thm: nat, pub p: Tm, pub q: Tm, pub implies: Tm }
/// A theorem in the rule table
pub struct Entry { pub op: u8, pub count: nat, pub lemma: nat, pub side: Side, pub pattern: Tm }
/// A computation can only construct a history by following its previous
/// history. A failed primitive instruction contributes no record.
pub enum History { Empty, Append(Box<History>, Record) }

pub open spec fn records(h: History) -> Seq<Record>
    decreases h
{
    match h {
        History::Empty => seq![],
        History::Append(prev,r) => {
            let xs = records(*prev);
            if compact::step(compact::replay(xs)->Some_0,r) is Some { xs.push(r) } else { xs }
        },
    }
}

pub proof fn records_replay(h: History)
    ensures compact::replay(records(h)) is Some
    decreases h
{
    match h {
        History::Empty => {},
        History::Append(prev,r) => {
            records_replay(*prev);
            let xs = records(*prev);
            assert(xs.push(r).drop_last() == xs);
        },
    }
}

/// `types`, `terms` and `thms` are the numbered objects. `thms`, `recent` and
/// `history` refer to theorems by inference.
pub struct State {
    pub history: History, pub types: Seq<Ty>, pub terms: Seq<Tm>, pub thms: Seq<nat>,
    pub recent: Seq<nat>, pub size: nat, pub scope: Seq<Tm>, pub macros: Macros,
    pub input: Cursor, pub digits: Option<(Tm,Tm,Tm)>, pub mp: Option<Mp>, pub rules: Seq<Entry>,
}

/// A new state and a result, or None for an invalid file
pub type Out<A> = Option<(State,A)>;

/// The state before the first line. `size` is the number of recent theorems.
pub open spec fn initial(size: nat) -> State {
    State { history: History::Empty, types: seq![], terms: seq![], thms: seq![], recent: seq![], size,
        scope: seq![], macros: seq![], input: start(seq![]), digits: None, mp: None, rules: seq![] }
}

/// The replay tables for the records so far
pub open spec fn kernel(s: State) -> St { compact::replay(records(s.history))->Some_0 }
/// The conclusion of inference h
pub open spec fn concl(s: State, h: nat) -> Tm { kernel(s).ths[h as int].c }

pub open spec fn and_then<A,B>(r: Out<A>, f: spec_fn(State,A)->Out<B>) -> Out<B> {
    match r { Some((s,x)) => f(s,x), None => None }
}
pub open spec fn get<A>(s: State, table: Seq<A>, i: int) -> Out<A> {
    if 0 <= i < table.len() { Some((s,table[i])) } else { None }
}
pub open spec fn read(s: State, fuel: nat) -> Out<Symbol> {
    match next(s.macros,s.input,fuel) {
        Some((x,k)) => Some((State { input: k, ..s }, x)), None => None,
    }
}
pub open spec fn argument<A>(s: State, f: spec_fn(State)->Out<A>) -> Out<A> {
    match leave(s.input) {
        Some((frame,k)) => and_then(f(State { input: k, ..s }),
            |r: State, a: A| Some((State { input: restore(r.macros,r.input,frame), ..r },a))),
        None => None,
    }
}

pub open spec fn number_thm(s: State, h: nat) -> State {
    State { thms: s.thms.push(h), ..s }
}

pub open spec fn note(s: State, h: nat) -> State {
    let xs = s.recent.push(h);
    State { recent: if xs.len() > s.size { xs.skip(1) } else { xs }, ..s }
}

pub open spec fn append(s: State, r: Record) -> Option<State> {
    if compact::step(kernel(s),r) is Some {
        Some(State { history:History::Append(Box::new(s.history),r), ..s })
    } else { None }
}

pub open spec fn push_type(s: State, r: Record) -> Out<nat> {
    match append(s,r) { Some(t) => Some((t,kernel(s).tys.len())), None => None }
}
pub open spec fn push_term(s: State, r: Record) -> Out<nat> {
    match append(s,r) { Some(t) => Some((t,kernel(s).tms.len())), None => None }
}
pub open spec fn infer(s: State, p: Proof) -> Out<nat> {
    match append(s,Record::Prove(p)) { Some(t) => Some((t,kernel(s).ths.len())), None => None }
}

pub open spec fn save_types(s: State, ts: Seq<Ty>, i: int) -> Out<Seq<nat>>
    decreases ts.len() - i
{
    if i >= ts.len() { Some((s,seq![])) } else if i < 0 { None } else {
        and_then(save_type(s,ts[i]), |s: State, a: nat|
            and_then(save_types(s,ts,i+1), |s: State, xs: Seq<nat>| Some((s,seq![a]+xs))))
    }
}

// Traverse a type with its explicit parent as a structural termination bound.
pub open spec fn save_type(s: State, t: Ty) -> Out<nat>
    decreases t, 1nat, 0int
{
    match t {
        Ty::Var(n) => push_type(s,Record::TyVar(n)),
        Ty::App(n,args) => and_then(type_args(s,t,0), |s: State, xs: Seq<nat>| push_type(s,Record::TyApp(n,xs))),
    }
}
pub open spec fn type_args(s: State, parent: Ty, i: int) -> Out<Seq<nat>>
    decreases parent, 0nat, parent->App_1.len() - i
{
    match parent {
        Ty::App(_,ts) if 0 <= i < ts.len() =>
            and_then(save_type(s,ts[i]), |s: State, a: nat| and_then(type_args(s,parent,i+1),
                |s: State, xs: Seq<nat>| Some((s,seq![a]+xs)))),
        _ => Some((s,seq![])),
    }
}

pub open spec fn save_term(s: State, t: Tm) -> Out<nat>
    decreases t
{
    match t {
        Tm::Var(n,y) | Tm::Const(n,y) => and_then(save_type(s,y), |s: State, a: nat|
            push_term(s, if t is Var { Record::Var(n,a) } else { Record::Const(n,a) })),
        Tm::Comb(f,x) => and_then(save_term(s,*f), |s: State, a: nat| and_then(save_term(s,*x),
            |s: State, b: nat| push_term(s,Record::App(a,b)))),
        Tm::Abs(n,y,b) => and_then(save_type(s,y), |s: State, a: nat|
            and_then(push_term(s,Record::Var(n,a)), |s: State, v: nat| and_then(save_term(s,*b),
                |s: State, b: nat| push_term(s,Record::Abs(v,b))))),
    }
}

pub open spec fn apply(s: State, f: Tm, x: Tm) -> Out<Tm> {
    if is_fun(type_of(f)) && dom(type_of(f)) == type_of(x) { Some((s,comb(f,x))) } else { None }
}
pub open spec fn equation(s: State, a: Tm, b: Tm) -> Out<Tm> {
    if type_of(a) == type_of(b) { Some((s,mk_eq(a,b))) } else { None }
}
pub open spec fn eq_sides(s: State, t: Tm) -> Out<(Tm,Tm)> {
    if is_eq(t) { Some((s,(eq_l(t),eq_r(t)))) } else { None }
}

pub open spec fn declare_mp(s: State, h: nat) -> Option<Mp> {
    let t = kernel(s).ths[h as int];
    let l = eq_l(t.c);
    let q = eq_r(t.c);
    match l {
        Tm::Comb(f,z) => match *f {
            Tm::Comb(op,p) if h < kernel(s).ths.len() && is_eq(t.c) && *op is Const
                    && *p is Var && q is Var && *p != q && *z == q && t.hyps == seq![*p] =>
                Some(Mp { thm: h, implies: *op, p: *p, q }),
            _ => None,
        },
        _ => None,
    }
}

pub proof fn append_replays(s: State, r: Record)
    requires append(s,r) is Some
    ensures records(append(s,r)->Some_0.history) == records(s.history).push(r),
        compact::replay(records(append(s,r)->Some_0.history)) == compact::step(kernel(s),r),
        compact::replay(records(append(s,r)->Some_0.history)) is Some
{
    records_replay(s.history);
    let xs = records(s.history);
    assert(xs.push(r).drop_last() == xs);
}

}
