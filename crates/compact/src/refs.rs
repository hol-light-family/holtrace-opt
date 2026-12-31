//! Absolute, backwards and assumption-scope references in compact expressions.
#![allow(unexpected_cfgs)]
#[cfg(feature = "verify")]
use vstd::prelude::*;

#[cfg_attr(feature = "verify", verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Origin {
    Absolute,
    /// One denotes the last numbered entry.
    Back,
    /// Zero denotes the innermost assumption in scope.
    InScope,
}

#[cfg(feature = "verify")]
verus! {
impl Origin {
    pub(crate) open spec fn index(self, len: nat, n: nat) -> int {
        match self {
            Origin::Absolute => n as int,
            Origin::Back => len-n,
            Origin::InScope => len-n-1,
        }
    }
}
}

#[cfg_attr(feature = "verify", verus_spec(r => ensures ({
    let i=origin.index(table@.len(), n as nat);
    r == if 0 <= i < table@.len() { Some(table@[i]) } else { None }
})))]
pub(crate) fn reference(table: &[u32], origin: Origin, n: u32) -> Option<u32> {
    let n = n as usize;
    let i = match origin {
        Origin::Absolute => n,
        Origin::Back if n <= table.len() => table.len() - n,
        Origin::InScope if n < table.len() => table.len() - n - 1,
        _ => return None,
    };
    table.get(i).copied()
}

#[cfg(all(feature = "verify", verus_keep_ghost))]
verus! {
use holtrace_spec::compact::machine::{Out, State};
use holtrace_spec::compact::{terms, eval};
use holtrace_spec::compact::wire::Symbol;
use holtrace_spec::trace::syntax::{Tm,Ty};

/// A table contains concrete ids. The state contains their mathematical values.
pub(crate) open spec fn objects<A>(at: spec_fn(u32)->A, id: Option<u32>, s: State) -> Out<A> {
    match id {Some(i)=>Some((s,at(i))), None=>None}
}

/// The raw table lookup at a term, type, or theorem leaf is precisely the
/// lookup performed by the abstract evaluator at the same expression.
pub(crate) proof fn term_reference(s: State, fuel: nat, x: Symbol, ids: Seq<u32>, at: spec_fn(u32)->Tm,
    origin: Origin, result: Option<u32>)
    requires fuel>0, holtrace_spec::compact::machine::read(s,fuel) matches Some((_,sym)) && sym==x,
        match origin {
            Origin::Absolute => x.op==b'%' && ids.map_values(at)==s.terms,
            Origin::Back => x.op==b'~' && ids.map_values(at)==s.terms,
            Origin::InScope => x.op==b'$' && ids.map_values(at)==s.scope,
        },
        { let i=origin.index(ids.len(),x.number); result==if 0<=i<ids.len(){Some(ids[i])}else{None} },
    ensures terms::term(s,fuel) == objects(at,result,holtrace_spec::compact::machine::read(s,fuel)->Some_0.0)
{
    let k=holtrace_spec::compact::machine::read(s,fuel)->Some_0.0;
    assert(k.terms==s.terms && k.scope==s.scope);
    let i=origin.index(ids.len(),x.number);
    if 0<=i<ids.len(){assert(ids.map_values(at)[i]==at(ids[i]));}
}

pub(crate) proof fn type_reference(s: State, fuel: nat, x: Symbol, ids: Seq<u32>, at: spec_fn(u32)->Ty, result: Option<u32>)
    requires fuel>0, holtrace_spec::compact::machine::read(s,fuel) matches Some((_,sym)) && sym==x,
        x.op==b'&', ids.map_values(at)==s.types,
        result==if x.number<ids.len(){Some(ids[x.number as int])}else{None}
    ensures terms::ty(s,fuel) == objects(at,result,holtrace_spec::compact::machine::read(s,fuel)->Some_0.0)
{
    if x.number<ids.len(){assert(ids.map_values(at)[x.number as int]==at(ids[x.number as int]));}
}

pub(crate) proof fn theorem_reference(s: State, x: Symbol, g:holtrace_spec::compact::goals::Goal, run:eval::Run, fuel:nat,
    ids: Seq<u32>, at:spec_fn(u32)->nat, origin:Origin,result:Option<u32>)
    requires ids.map_values(at)==s.thms,
        match origin {Origin::Absolute=>x.op==b'#',Origin::Back=>x.op==b'-',Origin::InScope=>false},
        {let i=origin.index(ids.len(),x.number);result==if 0<=i<ids.len(){Some(ids[i])}else{None}},
    ensures eval::ordinary(s,x,g,run,fuel)==objects(at,result,s)
{
    let i=origin.index(ids.len(),x.number);
    if 0<=i<ids.len(){assert(ids.map_values(at)[i]==at(ids[i]));}
}
}
