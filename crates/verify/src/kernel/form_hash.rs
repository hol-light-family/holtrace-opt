//! A term fingerprint that is invariant under renaming bound variables.
//! Equal fingerprints are followed by an exact alpha-equivalence check.
use super::arena::*;
use super::index::*;
use holtrace_spec::hol::{self, Term};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn form_hash(t: Term) -> u64
    decreases t
{
    match t {
        Term::Free(..) | Term::Bound(..) => 1u64,
        Term::Const(name, _) => mix_spec(2u64, name_hash(name)),
        Term::App(fun, arg) => mix_spec(mix_spec(3u64, form_hash(*fun)), form_hash(*arg)),
        Term::Lam(_, body) => mix_spec(4u64, form_hash(*body)),
    }
}

proof fn bind_preserves_hash(t: Term, depth: nat, name: Name, ty: Ty)
    ensures form_hash(hol::bind(t, depth, name, ty)) == form_hash(t)
    decreases t
{
    match t {
        Term::App(fun, arg) => {
            bind_preserves_hash(*fun, depth, name, ty);
            bind_preserves_hash(*arg, depth, name, ty);
        }
        Term::Lam(_, body) => bind_preserves_hash(*body, depth+1, name, ty),
        _ => {},
    }
}

impl Arena {
    pub open spec fn shapes_view(&self) -> Option<Seq<u64>> {
        match self.form_hashes { Some(hashes) => Some(hashes@), None => None }
    }

    #[verifier::opaque]
    pub open spec fn wf_shapes(&self) -> bool {
        self.shapes_view() matches Some(hashes) ==> {
            &&& hashes.len() == self.mv@.len()
            &&& forall|i: int| 0 <= i < hashes.len() ==>
                #[trigger] hashes[i] == form_hash(nameless(self.mv@[i]))
        }
    }

    pub(crate) fn enable_form_hashes(&mut self)
        requires old(self).wf(), old(self).mv@.len() == 0
        ensures final(self).wf(),
            final(self).nv == old(self).nv, final(self).tv == old(self).tv, final(self).wire == old(self).wire,
            final(self).mv == old(self).mv, final(self).shapes_view() == Some(seq![]),
    {
        self.form_hashes = Some(Vec::new());
        proof {
            reveal(Arena::wf_shapes);
            reveal(Arena::wf_base);
            reveal(Arena::wf_names);
            reveal(Arena::wf_tys);
            reveal(Arena::wf_tms);
            reveal(Arena::wf_vb);
        }
    }

    #[inline]
    pub(crate) fn form_hash(&self, t: u32) -> (out: Option<u64>)
        requires self.wf(), t < self.mv@.len()
        ensures out == if self.shapes_view() is Some {
            Some(form_hash(nameless(self.mv@[t as int])))
        } else { None },
    {
        reveal(Arena::wf_shapes);
        match &self.form_hashes { Some(hashes) => Some(hashes[t as usize]), None => None }
    }

    pub(super) fn new_form_hash(&self, node: TmNode) -> (out: Option<u64>)
        requires self.wf(), tm_ok(self.nv@, self.tv@, self.mv@, node, self.mv@.len() as int),
        ensures out == if self.shapes_view() is Some {
            Some(form_hash(nameless(tm_val(self.nv@, self.tv@, self.mv@, node))))
        } else { None },
    {
        reveal(Arena::wf_shapes);
        let hashes = match &self.form_hashes { Some(hashes) => hashes, None => return None };
        let h = match node {
            TmNode::Var(..) => 1u64,
            TmNode::Const(name, _) => {
                proof { reveal(Arena::wf_names); }
                mix(2, self.nix.hash_at(name))
            }
            TmNode::Comb(fun, arg) => mix(mix(3, hashes[fun as usize]), hashes[arg as usize]),
            TmNode::Abs(var, body) => {
                proof {
                    let v = self.mv@[var as int];
                    bind_preserves_hash(nameless(self.mv@[body as int]), 0, v->Var_0, v->Var_1);
                }
                mix(4, hashes[body as usize])
            }
        };
        Some(h)
    }

    pub(super) proof fn form_hash_pushed(&self, old: &Self, t: Tm)
        requires old.wf_shapes(), self.mv@ == old.mv@.push(t),
            self.shapes_view() == match old.shapes_view() {
                Some(hashes) => Some(hashes.push(form_hash(nameless(t)))), None => None,
            },
        ensures self.wf_shapes(),
    {
        reveal(Arena::wf_shapes);
        if let Some(hashes) = self.shapes_view() {
            assert forall|i: int| 0 <= i < hashes.len() implies
                #[trigger] hashes[i] == form_hash(nameless(self.mv@[i]))
            by {
                if i < old.mv@.len() { assert(self.mv@[i] == old.mv@[i]); }
            }
        }
    }
}
}
