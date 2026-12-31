//! The stack of macro bodies being read by the compact evaluator.
#![allow(unexpected_cfgs)]
use crate::format::Symbol;
#[cfg(all(feature = "verify", verus_keep_ghost))]
use holtrace_spec::compact::cursor as model;
#[cfg(feature = "verify")]
use vstd::prelude::*;

/// The next symbol to read from one macro body.
#[cfg_attr(feature = "verify", verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Call {
    pub body: u32,
    pub offset: usize,
}

#[cfg(feature = "verify")]
verus! {
impl Call {
    pub(crate) open spec fn view(self) -> model::Frame {
        model::Frame { body: self.body as nat, offset: self.offset as nat }
    }
}
pub(crate) open spec fn bodies(ms: &[Vec<Symbol>]) -> model::Macros {
    ms@.map_values(|body: Vec<Symbol>| body@.map_values(|s: Symbol| s.view()))
}
/// Only the macro stack is consumed here. The caller reads the line itself.
pub(crate) open spec fn cursor(stack: Seq<Call>) -> model::Cursor {
    model::Cursor { rest: seq![], stack: stack.map_values(|f: Call| f.view()) }
}
pub(crate) open spec fn valid(ms: &[Vec<Symbol>], stack: Seq<Call>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> (#[trigger] stack[i]).body < ms.len()
}
proof fn pop_view(stack: Seq<Call>)
    requires stack.len() > 0
    ensures cursor(stack.drop_last()).stack == cursor(stack).stack.drop_last(),
        cursor(stack).stack.last() == stack.last().view()
{
    assert(cursor(stack.drop_last()).stack =~= cursor(stack).stack.drop_last());
}
}

/// Remove finished bodies until a caller has another symbol to read.
#[cfg_attr(feature = "verify", verus_spec(r =>
    requires valid(ms, old(stack)@)
    ensures valid(ms, final(stack)@),
        cursor(final(stack)@) == model::resume(bodies(ms), cursor(old(stack)@)),
        r == (final(stack)@.len() > 0),
        r ==> final(stack)@.last().offset < ms@[final(stack)@.last().body as int].len()
))]
pub(crate) fn resume(ms: &[Vec<Symbol>], stack: &mut Vec<Call>) -> bool {
    while !stack.is_empty() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(valid(ms, stack@)
            && model::resume(bodies(ms), cursor(stack@)) == model::resume(bodies(ms), cursor(old(stack)@)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((stack.len(),));

        let f = stack[stack.len() - 1];
        #[cfg(feature = "verify")]
        proof! { pop_view(stack@); }
        if f.offset < ms[f.body as usize].len() {
            return true;
        }
        stack.pop();
    }
    false
}

/// Take one symbol from the innermost unfinished body.
#[cfg_attr(feature = "verify", verus_spec(r =>
    requires valid(ms, old(stack)@)
    ensures valid(ms, final(stack)@),
        match r {
            Some(s) => model::get(bodies(ms), cursor(old(stack)@)) == Some((s.view(), cursor(final(stack)@))),
            None => model::get(bodies(ms), cursor(old(stack)@)) is None && final(stack)@.len() == 0,
        }
))]
pub(crate) fn read(ms: &[Vec<Symbol>], stack: &mut Vec<Call>) -> Option<Symbol> {
    if !resume(ms, stack) {
        return None;
    }
    let last = stack.len() - 1;
    let f = stack[last];
    let symbol = ms[f.body as usize][f.offset];
    stack[last].offset += 1;
    #[cfg(feature = "verify")]
    proof! {
        let q = model::resume(bodies(ms), cursor(old(stack)@));
        let next = model::Frame { offset: q.stack.last().offset + 1, ..q.stack.last() };
        assert(cursor(stack@).stack =~= q.stack.drop_last().push(next));
    }
    Some(symbol)
}

/// Set aside the active body while its argument is read in the caller.
#[cfg_attr(feature = "verify", verus_spec(r =>
    ensures match r {
        Some(f) => model::leave(cursor(old(stack)@)) == Some((f.view(), cursor(final(stack)@))),
        None => model::leave(cursor(old(stack)@)) is None && final(stack)@ == old(stack)@,
    }
))]
pub(crate) fn leave(stack: &mut Vec<Call>) -> Option<Call> {
    #[cfg(feature = "verify")]
    proof! { if stack@.len() > 0 { pop_view(stack@); } }
    stack.pop()
}

#[cfg_attr(feature = "verify", verus_spec(
    requires valid(ms, old(stack)@), frame.body < ms.len()
    ensures valid(ms, final(stack)@),
        cursor(final(stack)@) == model::restore(bodies(ms), cursor(old(stack)@), frame.view())
))]
pub(crate) fn restore(ms: &[Vec<Symbol>], stack: &mut Vec<Call>, frame: Call) {
    resume(ms, stack);
    stack.push(frame);
    #[cfg(feature = "verify")]
    proof! {
        let k = model::resume(bodies(ms), cursor(old(stack)@));
        assert(cursor(stack@).stack =~= k.stack.push(frame.view()));
    }
}
