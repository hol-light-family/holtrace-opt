//! Closedness checks only the variable occurrences in the definition's DAG.
use super::*;

verus! {

spec fn checked(t: Tm, root: Tm) -> bool
    decreases t
{
    match t {
        Tm::Var(..) => !vfree_in(t, root),
        Tm::Const(..) => true,
        Tm::Comb(f, x) => checked(*f, root) && checked(*x, root),
        Tm::Abs(_, _, body) => checked(*body, root),
    }
}

spec fn checked_in(root: Tm) -> Rel {
    |t: Tm, _: Tm| checked(t, root)
}

proof fn free_in_checked(v: Tm, t: Tm, root: Tm)
    requires checked(t, root), vfree_in(v, t)
    ensures !vfree_in(v, root)
    decreases t
{
    match t {
        Tm::Comb(f, x) => {
            if vfree_in(v, *f) { free_in_checked(v, *f, root); }
            else { free_in_checked(v, *x, root); }
        }
        Tm::Abs(_, _, body) => free_in_checked(v, *body, root),
        _ => {},
    }
}

impl Arena {
    proof fn free_has_id(&self, x: Tm, t: int)
        requires self.wf(), 0 <= t < self.mv@.len(), vfree_in(x, self.mv@[t])
        ensures exists|v: int| 0 <= v <= t && #[trigger] self.mv@[v] == x && x is Var
        decreases t
    {
        reveal(Arena::wf_tms);
        assert(tm_ok(self.nv@, self.tv@, self.mv@, self.tms@[t], t) && self.mv@[t] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[t]));
        match self.tms@[t] {
            TmNode::Comb(a, b) => { if vfree_in(x, self.mv@[a as int]) { self.free_has_id(x, a as int); } else { self.free_has_id(x, b as int); } }
            TmNode::Abs(a, b) => { self.free_has_id(x, b as int); }
            TmNode::Var(..) => { assert(self.mv@[t] == x); }
            _ => {}
        }
    }

    #[verifier::spinoff_prover]
    fn closed_walk(&self, free: &mut Memo, seen: &mut Memo, walk: u64, root: u32, t: u32)
        -> (out: bool)
        requires self.wf(), root < self.mv@.len(), t < self.mv@.len(),
            old(free).wf(), old(seen).wf(), 1 <= walk <= old(seen).now(),
            old(seen).ok(walk, checked_in(self.mv@[root as int]), self.mv@),
        ensures final(free).wf(), final(seen).wf(), final(seen).now() == old(seen).now(),
            final(seen).ok(walk, checked_in(self.mv@[root as int]), self.mv@),
            out ==> checked(self.mv@[t as int], self.mv@[root as int]),
            !out ==> final(free).exhausted() || !closed(self.mv@[root as int]),
        decreases t
    {
        let ghost root_term = self.mv@[root as int];
        if seen.get(walk, t).is_some() {
            assert(seen.ok(walk, checked_in(root_term), self.mv@));
            assert(seen.has(walk, t as int));
            return true;
        }
        let pass = match self.node(t) {
            TmNode::Var(..) => {
                match self.is_free(free, t, root) {
                    Some(false) => true,
                    Some(true) => {
                        assert(vfree_in(self.mv@[t as int], root_term));
                        false
                    },
                    None => false,
                }
            }
            TmNode::Const(..) => true,
            TmNode::Comb(f, x) => self.closed_walk(free, seen, walk, root, f)
                && self.closed_walk(free, seen, walk, root, x),
            TmNode::Abs(_, body) => self.closed_walk(free, seen, walk, root, body),
        };
        if pass {
            let ghost before = *seen;
            seen.put(walk, t, t);
            assert(seen.ok(walk, checked_in(root_term), self.mv@)) by {
                assert forall|i: int| #[trigger] seen.has(walk, i) implies
                    i < self.mv@.len() && seen.at(i) < self.mv@.len()
                    && checked_in(root_term)(self.mv@[i], self.mv@[seen.at(i) as int])
                by {
                    if i == t { assert(checked(self.mv@[t as int], root_term)); }
                    else { assert(before.has(walk, i)); }
                }
            }
        }
        pass
    }

    pub fn is_closed(&self, free: &mut Memo, seen: &mut Memo, t: u32) -> (out: bool)
        requires self.wf(), t < self.mv@.len(), old(free).wf(), old(seen).wf()
        ensures final(free).wf(), final(seen).wf(), out ==> closed(self.mv@[t as int]),
            !out ==> final(free).exhausted() || final(seen).exhausted() || !closed(self.mv@[t as int])
    {
        let ghost root = self.mv@[t as int];
        proof { reveal(Arena::wf_tms); }
        if self.vb[t as usize] == 0 {
            proof {
                reveal(Arena::wf_vb);
                assert forall|x: Tm| !#[trigger] vfree_in(x, root) by {
                    if vfree_in(x, root) {
                        self.free_has_id(x, t as int);
                        let v = choose|v: int| 0 <= v <= t && #[trigger] self.mv@[v] == x;
                        let b = bit(v as u32);
                        assert(0u64 & b == 0) by (bit_vector);
                        assert(self.vb@[t as int] & bit(v as u32) == 0);
                    }
                }
            }
            return true;
        }
        let walk = match seen.fresh() { Some(walk) => walk, None => return false };
        assert(seen.ok(walk, checked_in(root), self.mv@));
        let pass = self.closed_walk(free, seen, walk, t, t);
        proof {
            if pass {
                assert forall|v: Tm| !#[trigger] vfree_in(v, root) by {
                    if vfree_in(v, root) { free_in_checked(v, root, root); }
                }
            }
        }
        pass
    }
}

}
