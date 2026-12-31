//! The HOL claims denoted by concrete kernel tables. This interpretation is trusted.
use crate::claims::*;
use holtrace_spec::trace::claims::*;
use holtrace_spec::hol::*;
use crate::kernel::arena::{Arena, TmNode, TyNode};
use crate::kernel::replay::Tab;
use crate::kernel::rules::XThm;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::state::*;
use vstd::prelude::*;
verus! {

// A node refers only to nodes before it. (So `arbitrary` never occurs: `read_is` in proof/link.rs.)
pub open spec fn read_ty(a: &Arena, i: int) -> Ty
    decreases i
{
    match a.tys@[i] {
        TyNode::Var(n) => Ty::Var(a.names@[n as int]@),
        TyNode::App(n, l) => Ty::App(a.names@[n as int]@,
            Seq::new(l@.len(), |k: int| if 0 <= l@[k] < i { read_ty(a, l@[k] as int) } else { arbitrary() })),
    }
}
pub open spec fn read(a: &Arena, i: int) -> Term
    decreases i
{
    match a.tms@[i] {
        TmNode::Var(n, y) => Term::Free(a.names@[n as int]@, read_ty(a, y as int)),
        TmNode::Const(n, y) => Term::Const(a.names@[n as int]@, read_ty(a, y as int)),
        TmNode::Comb(f, x) =>
            if f < i && x < i { app(read(a, f as int), read(a, x as int)) } else { arbitrary() },
        TmNode::Abs(v, b) => match a.tms@[v as int] {
            TmNode::Var(n, y) if b < i => lam(a.names@[n as int]@, read_ty(a, y as int), read(a, b as int)),
            _ => arbitrary(),
        },
    }
}
pub open spec fn read_hyps(a: &Arena, t: XThm) -> Set<Term> {
    t.hyps@.map_values(|i: u32| read(a, i as int)).to_set()
}

/// All that the tables of a trace show
pub open spec fn claims(t: &Tab, a: &Arena) -> Claims {
    Claims {
        axioms: ISet::new(|p: Term|
            exists|i: int| 0 <= i < t.ax@.len() && p == read(a, #[trigger] t.ax@[i] as int)),
        definitions: ISet::new(|p: Term| {
            ||| exists|i: int| 0 <= i < t.defs@.len() && p == read(a, (#[trigger] t.defs@[i]).1 as int)
            ||| exists|i: int| 0 <= i < t.tydefs@.len()
                && (p == read(a, (#[trigger] t.tydefs@[i]).ath.c as int)
                    || p == read(a, t.tydefs@[i].rth.c as int))
        }),
        theorems: ISet::new(|x: (Name, Set<Term>, Term)| exists|i: int| {
            let th = t.ths@[(#[trigger] t.names@[i]).1 as int];
            0 <= i < t.names@.len()
                && x == (a.names@[t.names@[i].0 as int]@, read_hyps(a, th), read(a, th.c as int))
        }),
    }
}
pub open spec fn bytes(s: Seq<Vec<u8>>) -> Seq<Name> { s.map_values(|v: Vec<u8>| v@) }
}
