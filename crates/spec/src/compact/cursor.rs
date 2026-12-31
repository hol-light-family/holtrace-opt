//! Reading symbols through macros. At `!`, the reader enters the body of a macro. At
//! `?` in a body, it reads one expression from the caller and then resumes the
//! body, even if `?` was its last symbol.
pub mod work;
use super::wire::*;
use vstd::prelude::*;

verus! {

/// A position in the body of a macro
pub struct Frame { pub body: nat, pub offset: nat }
/// The rest of the line, and the macro bodies being read, the innermost last
pub struct Cursor { pub rest: Symbols, pub stack: Seq<Frame> }
pub type Macros = Seq<Symbols>;

pub open spec fn start(xs: Symbols) -> Cursor { Cursor { rest: xs, stack: seq![] } }

/// Calls to currently undefined macros become edges when their bodies are declared.
pub open spec fn calls(ms: Macros, a: nat, b: nat) -> bool {
    a < ms.len() && b < ms.len() && ms[a as int].contains(Symbol { op: b'!', number: b })
}

/// No macro calls itself, directly or through others.
pub open spec fn acyclic(ms: Macros) -> bool {
    exists|rank: Seq<nat>| rank.len() == ms.len()
        && forall|a: nat, b: nat| #[trigger] calls(ms, a, b) ==> rank[a as int] > rank[b as int]
}

/// Leaves the bodies that have been read to the end.
pub open spec fn resume(ms: Macros, c: Cursor) -> Cursor
    decreases c.stack.len()
{
    if c.stack.len() == 0 { c } else {
        let f = c.stack.last();
        if f.body < ms.len() && f.offset >= ms[f.body as int].len() {
            resume(ms, Cursor { stack: c.stack.drop_last(), ..c })
        } else { c }
    }
}

/// Nothing is left to read.
pub open spec fn finished(ms: Macros, c: Cursor) -> bool {
    c.rest.len() == 0 && resume(ms,c).stack.len() == 0
}

/// The next symbol, with macro calls not yet expanded
pub open spec fn get(ms: Macros, c: Cursor) -> Option<(Symbol, Cursor)> {
    let c = resume(ms,c);
    if c.stack.len() == 0 {
        if c.rest.len() > 0 {
            Some((c.rest[0], Cursor { rest: c.rest.skip(1), ..c }))
        } else { None }
    } else {
        let f = c.stack.last();
        if f.body < ms.len() && f.offset < ms[f.body as int].len() {
            let s = ms[f.body as int][f.offset as int];
            Some((s, Cursor { stack: c.stack.drop_last().push(Frame { offset: f.offset + 1, ..f }), ..c }))
        } else { None }
    }
}

/// The next symbol after expansion of macro calls.
/// Fuel bounds the depth of this expansion only. An accepting derivation can
/// take any finite amount of fuel.
pub open spec fn next(ms: Macros, c: Cursor, fuel: nat) -> Option<(Symbol, Cursor)>
    decreases fuel
{
    if fuel == 0 { None } else {
        match get(ms,c) {
            Some((s,k)) if s.op == b'!' =>
                if acyclic(ms) && s.number < ms.len() {
                    next(ms, Cursor { stack: k.stack.push(Frame { body: s.number, offset: 0 }), ..k },
                         (fuel-1) as nat)
                } else { None },
            r => r,
        }
    }
}

/// At `?`: continue in the caller, and keep the place in the body.
pub open spec fn leave(c: Cursor) -> Option<(Frame, Cursor)> {
    if c.stack.len() == 0 { None }
    else { Some((c.stack.last(), Cursor { stack: c.stack.drop_last(), ..c })) }
}

/// After the argument: continue in the body.
pub open spec fn restore(ms: Macros, c: Cursor, frame: Frame) -> Cursor {
    let k = resume(ms,c);
    Cursor { stack: k.stack.push(frame), ..k }
}

pub proof fn next_stable(ms: Macros, c: Cursor, fuel: nat, more: nat)
    requires next(ms,c,fuel) is Some, fuel <= more
    ensures next(ms,c,fuel) == next(ms,c,more)
    decreases fuel
{
    if let Some((s,k)) = get(ms,c) {
        if s.op == b'!' {
            let body = Cursor { stack: k.stack.push(Frame { body: s.number, offset: 0 }), ..k };
            next_stable(ms,body,(fuel-1) as nat,(more-1) as nat);
        }
    }
}

}
