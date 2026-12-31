//! Comparison of the axioms of an output with those of its inputs. An axiom means
//! the same in two traces if the definitions that it depends on are the same.
//! `supplied` requires such an input for each axiom of the output.
use super::{state::St, syntax::{Tm, Ty}, Sym};
use vstd::prelude::*;

verus! {

/// The expression graph includes a symbol as a separate vertex. An edge out
/// of a symbol follows the declaration that introduced it.
pub enum Vertex { Term(Tm), Type(Ty), Symbol(Sym) }

/// c is the conclusion of a definition that introduces x.
pub open spec fn declares(s: St, x: Sym, c: Tm) -> bool {
    ||| exists|i:int| 0<=i<s.defs.len() && #[trigger] s.defs[i] == (x->Const_0,c) && x is Const
    ||| exists|i:int| 0<=i<s.tydefs.len() && {
        let d = #[trigger] s.tydefs[i];
        (x == Sym::Ty(d.ty) || x == Sym::Const(d.abs) || x == Sym::Const(d.rep))
            && (c == d.ath.c || c == d.rth.c)
    }
}

/// `from` refers directly to `to`.
pub open spec fn edge(s: St, from: Vertex, to: Vertex) -> bool {
    match from {
        Vertex::Term(t) => match t {
            Tm::Var(_, y) => to == Vertex::Type(y),
            Tm::Const(n, y) => to == Vertex::Type(y) || to == Vertex::Symbol(Sym::Const(n)),
            Tm::Comb(f, x) => to == Vertex::Term(*f) || to == Vertex::Term(*x),
            Tm::Abs(n, y, b) => to == Vertex::Term(Tm::Var(n,y)) || to == Vertex::Term(*b),
        },
        Vertex::Type(Ty::Var(_)) => false,
        Vertex::Type(Ty::App(n, ys)) => to == Vertex::Symbol(Sym::Ty(n))
            || exists|i:int| 0<=i<ys.len() && to == Vertex::Type(#[trigger] ys[i]),
        Vertex::Symbol(x) => to matches Vertex::Term(c) && declares(s,x,c),
    }
}

/// A set closed under all outgoing dependency edges.
pub open spec fn closed(s: St, inside: spec_fn(Vertex)->bool) -> bool {
    forall|v:Vertex,w:Vertex| inside(v) && #[trigger] edge(s,v,w) ==> inside(w)
}

/// A vertex belongs to the least closed set containing the axiom.
pub open spec fn reachable(s: St, axiom: Tm, v: Vertex) -> bool {
    forall|inside:spec_fn(Vertex)->bool| inside(Vertex::Term(axiom)) && #[trigger] closed(s,inside) ==> inside(v)
}

pub proof fn source(s: St, a: Tm)
    ensures reachable(s,a,Vertex::Term(a))
{}

pub proof fn followed(s: St, a: Tm, v: Vertex, w: Vertex)
    requires reachable(s,a,v), edge(s,v,w)
    ensures reachable(s,a,w)
{
    assert forall|inside:spec_fn(Vertex)->bool| inside(Vertex::Term(a)) && #[trigger] closed(s,inside) implies inside(w) by {
        assert(inside(v));
    }
}

/// A definition counts when its symbol is reached. The initial axiom and
/// unrelated nested expressions do not count merely because they were read.
pub open spec fn uses_definition(s: St, a: Tm, c: Tm) -> bool {
    exists|x:Sym| #[trigger] reachable(s,a,Vertex::Symbol(x)) && declares(s,x,c)
}

/// Axiom a depends on the same definitions in s and t.
pub open spec fn same_ground(s: St, t: St, a: Tm) -> bool {
    forall|c:Tm| #[trigger] uses_definition(s,a,c) == #[trigger] uses_definition(t,a,c)
}

/// Some input has axiom a with the same meaning.
pub open spec fn supplied_axiom(inputs:Seq<St>, output:St, a:Tm) -> bool {
    exists|j:int| 0<=j<inputs.len() && (#[trigger] inputs[j]).axioms.contains(a) && same_ground(output,inputs[j],a)
}

/// Each output axiom must have a single input witness with all of the
/// same definition conclusions. Term equality includes binder names.
pub open spec fn supplied(inputs:Seq<St>, output:St) -> bool {
    forall|i:int| 0<=i<output.axioms.len() ==> supplied_axiom(inputs,output,#[trigger] output.axioms[i])

}

pub open spec fn ordinary(data:Seq<u8>, s:St)->bool {
    crate::v1::replays_bytes(data,s)
}

/// `supplied`, for the bytes of HOLTrace 1 files
pub open spec fn files(inputs:Seq<Seq<u8>>,out:Seq<u8>)->bool {
    exists|ss:Seq<St>,s:St| ss.len()==inputs.len() && #[trigger] ordinary(out,s) &&
        (forall|i:int| 0<=i<inputs.len() ==> ordinary(#[trigger] inputs[i],ss[i])) && #[trigger] supplied(ss,s)
}

}
