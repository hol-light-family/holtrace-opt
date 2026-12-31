//! Interned names, types and terms. Invariant: number i stands for the
//! mathematical object tv[i] / mv[i], and different numbers stand for
//! different objects.
use crate::kernel::index::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

pub proof fn ascii_bytes(s:Seq<u8>)
    requires forall|i:int|0<=i<s.len() ==> 32<=#[trigger] s[i]<=126
    ensures holtrace_spec::spelling::printable_name(s)
{}

pub enum TyNode { Var(u32), App(u32, Vec<u32>) }
#[derive(Clone, Copy)]
pub enum TmNode { Var(u32, u32), Const(u32, u32), Comb(u32, u32), Abs(u32, u32) }  // Abs: variable TERM, body

pub struct Arena {
    pub names: Vec<Vec<u8>>, pub nix: Index,
    pub tys: Vec<TyNode>, pub tix: Index,
    pub tms: Vec<TmNode>, pub mix: Index,
    pub tty: Vec<u32>,      // type of each term
    pub vb: Vec<u64>,       // filter over the free variables: bit clear implies not free
    pub htv: Vec<bool>,     // false implies no type variable
    pub tyv: Vec<bool>,     // the same for types
    pub fun_id: u32, pub eq_id: u32, pub bool_id: u32,   // names fun, =; type bool
    pub wire: Ghost<bool>, // wire arenas admit only printable names, including the empty name
    pub nv: Ghost<Seq<Name>>, pub tv: Ghost<Seq<Ty>>, pub mv: Ghost<Seq<Tm>>,
}

pub open spec fn distinct<T>(s: Seq<T>) -> bool { forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] != #[trigger] s[j] }

pub open spec fn name_hash(s: Seq<u8>) -> u64
    decreases s.len()
{ if s.len() == 0 { 7 } else { mix_spec(name_hash(s.drop_last()), s.last() as u64) } }
pub open spec fn args_hash(h: u64, s: Seq<u32>) -> u64
    decreases s.len()
{ if s.len() == 0 { h } else { mix_spec(args_hash(h, s.drop_last()), s.last() as u64) } }
pub open spec fn ty_hash(n: TyNode) -> u64 {
    match n { TyNode::Var(x) => mix_spec(1, x as u64), TyNode::App(x, a) => args_hash(mix_spec(2, x as u64), a@) }
}
pub open spec fn tm_hash(n: TmNode) -> u64 {
    match n {
        TmNode::Var(a, b) => mix_spec(mix_spec(1, a as u64), b as u64),
        TmNode::Const(a, b) => mix_spec(mix_spec(2, a as u64), b as u64),
        TmNode::Comb(a, b) => mix_spec(mix_spec(3, a as u64), b as u64),
        TmNode::Abs(a, b) => mix_spec(mix_spec(4, a as u64), b as u64),
    }
}
pub open spec fn ty_ok(nv: Seq<Name>, tv: Seq<Ty>, n: TyNode, i: int) -> bool {
    match n { TyNode::Var(x) => x < nv.len(), TyNode::App(x, a) => x < nv.len() && forall|k: int| 0 <= k < a.len() ==> (#[trigger] a@[k]) < i }
}
pub open spec fn ty_val(nv: Seq<Name>, tv: Seq<Ty>, n: TyNode) -> Ty {
    match n { TyNode::Var(x) => Ty::Var(nv[x as int]), TyNode::App(x, a) => Ty::App(nv[x as int], a@.map_values(|k: u32| tv[k as int])) }
}
pub open spec fn tm_ok(nv: Seq<Name>, tv: Seq<Ty>, mv: Seq<Tm>, n: TmNode, i: int) -> bool {
    match n {
        TmNode::Var(x, y) => x < nv.len() && y < tv.len(),
        TmNode::Const(x, y) => x < nv.len() && y < tv.len(),
        TmNode::Comb(f, x) => f < i && x < i,
        TmNode::Abs(v, b) => v < i && b < i && mv[v as int] is Var,
    }
}
pub open spec fn tm_val(nv: Seq<Name>, tv: Seq<Ty>, mv: Seq<Tm>, n: TmNode) -> Tm {
    match n {
        TmNode::Var(x, y) => Tm::Var(nv[x as int], tv[y as int]),
        TmNode::Const(x, y) => Tm::Const(nv[x as int], tv[y as int]),
        TmNode::Comb(f, x) => comb(mv[f as int], mv[x as int]),
        TmNode::Abs(v, b) => abs(mv[v as int]->Var_0, mv[v as int]->Var_1, mv[b as int]),
    }
}
pub open spec fn bit(v: u32) -> u64 { 1u64 << ((v & 63) as u64) }

impl Arena {
    /// An intern table has reached the first identifier reserved by the allocator.
    pub open spec fn full(&self) -> bool {
        self.nv@.len() >= 0xffff_fff0 || self.tv@.len() >= 0xffff_fff0 || self.mv@.len() >= 0xffff_fff0
    }

    pub fn capacity(&self)->(r:Option<crate::Capacity>)
        requires self.wf()
        ensures r is Some <==> self.full(), r matches Some(c) ==> c.reached()
    {
        use crate::{Capacity::Interned, CapacityTable::*};
        proof { reveal(Arena::wf_names); reveal(Arena::wf_tys); reveal(Arena::wf_tms); }
        if self.names.len()>=0xffff_fff0 {Some(Interned(Names,self.names.len()))}
        else if self.tys.len()>=0xffff_fff0 {Some(Interned(Types,self.tys.len()))}
        else if self.tms.len()>=0xffff_fff0 {Some(Interned(Terms,self.tms.len()))}
        else {None}
    }

    #[verifier::opaque]
    pub open spec fn wf_names(&self) -> bool {
        &&& self.nix.wf() && self.names.len() == self.nv@.len() && self.nix.hashes().len() == self.nv@.len()
        &&& self.wire@ ==> forall|i:int| 0<=i<self.nv@.len() ==> holtrace_spec::spelling::printable_name(#[trigger] self.nv@[i])
        &&& distinct(self.nv@)
        &&& forall|i: int| 0 <= i < self.nv@.len() ==> #[trigger] self.names@[i]@ == self.nv@[i]
        &&& forall|i: int| 0 <= i < self.nv@.len() ==> #[trigger] self.nix.hashes()[i] == name_hash(self.nv@[i])
    }
    #[verifier::opaque]
    pub open spec fn wf_tys(&self) -> bool {
        &&& self.tix.wf() && self.tys.len() == self.tv@.len() && self.tix.hashes().len() == self.tv@.len() && self.tyv.len() == self.tv@.len()
        &&& distinct(self.tv@)
        &&& forall|i: int| 0 <= i < self.tv@.len() ==> ty_ok(self.nv@, self.tv@, #[trigger] self.tys@[i], i) && self.tv@[i] == ty_val(self.nv@, self.tv@, self.tys@[i])
        &&& forall|i: int| 0 <= i < self.tv@.len() ==> #[trigger] self.tix.hashes()[i] == ty_hash(self.tys@[i])
        &&& forall|i: int, a: Name| 0 <= i < self.tv@.len() && !self.tyv@[i] ==> !#[trigger] ty_has_var(a, self.tv@[i])
    }
    #[verifier::opaque]
    pub open spec fn wf_tms(&self) -> bool {
        &&& self.mix.wf() && self.tms.len() == self.mv@.len() && self.mix.hashes().len() == self.mv@.len()
        &&& self.tty.len() == self.mv@.len() && self.vb.len() == self.mv@.len() && self.htv.len() == self.mv@.len()
        &&& distinct(self.mv@)
        &&& forall|i: int| 0 <= i < self.mv@.len() ==> tm_ok(self.nv@, self.tv@, self.mv@, #[trigger] self.tms@[i], i) && self.mv@[i] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[i])
        &&& forall|i: int| 0 <= i < self.mv@.len() ==> #[trigger] self.mix.hashes()[i] == tm_hash(self.tms@[i])
        &&& forall|i: int| 0 <= i < self.mv@.len() ==> (#[trigger] self.tty@[i]) < self.tv@.len() && self.tv@[self.tty@[i] as int] == type_of(self.mv@[i])
        &&& forall|i: int, a: Name| 0 <= i < self.mv@.len() && !self.htv@[i] ==> !#[trigger] tm_has_tyvar(a, self.mv@[i])
    }
    #[verifier::opaque]
    pub open spec fn wf_vb(&self) -> bool {
        forall|v: u32, t: int| v < self.mv@.len() && 0 <= t < self.mv@.len() && #[trigger] self.vb@[t] & #[trigger] bit(v) == 0 && self.mv@[v as int] is Var
            ==> !vfree_in(self.mv@[v as int], self.mv@[t])
    }
    #[verifier::opaque]
    pub open spec fn wf_base(&self) -> bool {
        &&& self.fun_id < self.nv@.len() && self.nv@[self.fun_id as int] == n_fun()
        &&& self.eq_id < self.nv@.len() && self.nv@[self.eq_id as int] == n_eq()
        &&& self.bool_id < self.tv@.len() && self.tv@[self.bool_id as int] == bool_ty()
    }
    pub open spec fn wf(&self) -> bool { self.wf_base() && self.wf0() }
    pub open spec fn wf0(&self) -> bool { self.wf_names() && self.wf_tys() && self.wf_tms() && self.wf_vb() }

    /// `self` is an extension of `o`: all old numbers keep their meaning.
    pub open spec fn ext(&self, o: &Arena) -> bool {
        &&& self.wire==o.wire
        &&& o.nv@.len() <= self.nv@.len() && o.tv@.len() <= self.tv@.len() && o.mv@.len() <= self.mv@.len()
        &&& forall|i: int| 0 <= i < o.nv@.len() ==> #[trigger] self.nv@[i] == o.nv@[i]
        &&& forall|i: int| 0 <= i < o.tv@.len() ==> #[trigger] self.tv@[i] == o.tv@[i]
        &&& forall|i: int| 0 <= i < o.mv@.len() ==> #[trigger] self.mv@[i] == o.mv@[i]
    }

    pub fn new() -> (r: Option<Arena>)
        ensures r matches Some(a) && a.wf() && !a.wire@ && a.nv@.len()<=3 && a.tv@.len()<=1 && a.mv@.len()==0
    {Self::with_names(Ghost(false))}

    pub fn with_names(Ghost(wire):Ghost<bool>) -> (r: Option<Arena>)
        ensures r matches Some(a) && a.wf() && a.wire@==wire && a.nv@.len() <= 3 && a.tv@.len() <= 1 && a.mv@.len() == 0
    {
        let mut r = Arena { names: Vec::new(), nix: Index::new(), tys: Vec::new(), tix: Index::new(), tms: Vec::new(), mix: Index::new(),
            tty: Vec::new(), vb: Vec::new(), htv: Vec::new(), tyv: Vec::new(), fun_id: 0, eq_id: 0, bool_id: 0,
            wire:Ghost(wire), nv: Ghost(Seq::empty()), tv: Ghost(Seq::empty()), mv: Ghost(Seq::empty()) };
        proof { reveal(Arena::wf_names); reveal(Arena::wf_tys); reveal(Arena::wf_tms); reveal(Arena::wf_vb); assert(r.wf0()); }
        let s1 = vec![102u8, 117, 110]; let s2 = vec![61u8]; let s3 = vec![98u8, 111, 111, 108];
        proof { holtrace_spec::trace::syntax_facts::names(); assert(s1@ =~= n_fun()); assert(s2@ =~= n_eq()); assert(s3@ =~= n_bool()); }
        proof {ascii_bytes(s1@); ascii_bytes(s2@); ascii_bytes(s3@);}
        let f = match r.name(s1) { Some(x) => x, None => return None };
        let e = match r.name(s2) { Some(x) => x, None => return None };
        let b = match r.name(s3) { Some(x) => x, None => return None };
        let ghost r3 = r;
        let nil: Vec<u32> = Vec::new();
        let n = TyNode::App(b, nil);
        proof { assert(nil@.map_values(|k: u32| r3.tv@[k as int]) =~= seq![]); }
        let t = match r.mk_ty(n) { Some(x) => x, None => return None };
        r.fun_id = f; r.eq_id = e; r.bool_id = t;
        proof { reveal(Arena::wf_base); reveal(Arena::wf_names); reveal(Arena::wf_tys); reveal(Arena::wf_tms); reveal(Arena::wf_vb); assert(r.wf_base()); assert(r.wf0()); }
        Some(r)
    }

    // ------------------------------------------------------------ names
    pub fn hash_name(s: &Vec<u8>) -> (h: u64) ensures h == name_hash(s@) {
        let mut h: u64 = 7;
        let mut i = 0usize;
        proof { assert(s@.take(0) =~= seq![]); }
        while i < s.len()
            invariant i <= s.len(), h == name_hash(s@.take(i as int))
            decreases s.len() - i
        {
            h = mix(h, s[i] as u64);
            proof { assert(s@.take(i + 1).drop_last() =~= s@.take(i as int)); }
            i += 1;
        }
        proof { assert(s@.take(i as int) =~= s@); }
        h
    }
    pub fn find_name(&self, s: &Vec<u8>) -> (r: Option<u32>)
        requires self.wf_names()
        ensures r matches Some(i) ==> i < self.nv@.len() && self.nv@[i as int] == s@,
            r is None ==> !self.nv@.contains(s@)
    {
        proof { reveal(Arena::wf_names); }
        let h = Self::hash_name(s);
        let mut p = self.nix.first(h);
        while p != NONE
            invariant self.nix.wf(), self.nix.hashes().len() == self.nv@.len(), self.names.len() == self.nv@.len(), p == NONE || p < self.nv@.len(),
                forall|i: int| 0 <= i < self.nv@.len() ==> #[trigger] self.names@[i]@ == self.nv@[i],
                forall|i: int| 0 <= i < self.nv@.len() ==> self.nv@[i] != s@ || #[trigger] self.nix.cand(p, i)
            decreases (if p == NONE { 0int } else { p + 1 })
        {
            if eq_bytes(&self.names[p as usize], s) { return Some(p); }
            let q = self.nix.next(p);
            proof { assert forall|i: int| 0 <= i < self.nv@.len() implies self.nv@[i] != s@ || #[trigger] self.nix.cand(q, i) by { if i == p { assert(self.names@[p as int]@ == self.nv@[p as int]); } else { assert(self.nv@[i] != s@ || self.nix.cand(p, i)); } } }
            p = q;
        }
        proof { assert forall|i: int| 0 <= i < self.nv@.len() implies self.nv@[i] != s@ by { self.nix.no_cand(i); assert(self.nv@[i] != s@ || self.nix.cand(NONE, i)); } }
        None
    }
    pub fn name(&mut self, s: Vec<u8>) -> (r: Option<u32>)
        requires old(self).wf0(), old(self).wire@ ==> holtrace_spec::spelling::printable_name(s@)
        ensures final(self).wf0(), old(self).wf() ==> final(self).wf(), final(self).ext(old(self)), r matches Some(i) ==> i < final(self).nv@.len() && final(self).nv@[i as int] == s@,
            final(self).mv == old(self).mv, final(self).tv == old(self).tv,
            final(self).nv@.len() <= old(self).nv@.len() + 1, r is None ==> final(self).nv@.len() >= 0xffff_fff0
    {
        if let Some(i) = self.find_name(&s) { return Some(i); }
        if self.names.len() >= 0xffff_fff0 { proof { reveal(Arena::wf_names); } return None; }
        let h = Self::hash_name(&s);
        let n = self.names.len() as u32;
        proof { reveal(Arena::wf_names); }
        self.nix.push(h);
        let ghost sv = s@;
        self.names.push(s);
        self.nv = Ghost(self.nv@.push(sv));
        proof {
            reveal(Arena::wf_names); reveal(Arena::wf_tys); reveal(Arena::wf_tms); reveal(Arena::wf_vb); reveal(Arena::wf_base);
            let o = old(self);
            if self.wire@ {
                assert forall|i:int|0<=i<self.nv@.len() implies holtrace_spec::spelling::printable_name(#[trigger] self.nv@[i]) by {
                    if i<o.nv@.len(){assert(o.nv@[i]==self.nv@[i]);}
                }
            }
            assert(self.wf_names());
            assert forall|i: int| 0 <= i < self.tv@.len() implies ty_ok(self.nv@, self.tv@, #[trigger] self.tys@[i], i) && self.tv@[i] == ty_val(self.nv@, self.tv@, self.tys@[i]) by {
                assert(ty_ok(o.nv@, o.tv@, o.tys@[i], i));
            }
            assert forall|i: int| 0 <= i < self.mv@.len() implies tm_ok(self.nv@, self.tv@, self.mv@, #[trigger] self.tms@[i], i) && self.mv@[i] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[i]) by {
                assert(tm_ok(o.nv@, o.tv@, o.mv@, o.tms@[i], i));
            }
            assert(self.wf_tys());
            assert(self.wf_tms());
        }
        Some(n)
    }

    // ------------------------------------------------------------ types
    fn hash_ty(n: &TyNode) -> (h: u64) ensures h == ty_hash(*n) {
        match n {
            TyNode::Var(x) => mix(1, *x as u64),
            TyNode::App(x, a) => {
                let ghost h0 = mix_spec(2, *x as u64);
                let mut h = mix(2, *x as u64);
                let mut i = 0usize;
                proof { assert(a@.take(0) =~= seq![]); }
                while i < a.len()
                    invariant i <= a.len(), h == args_hash(h0, a@.take(i as int))
                    decreases a.len() - i
                {
                    h = mix(h, a[i] as u64);
                    proof { assert(a@.take(i + 1).drop_last() =~= a@.take(i as int)); }
                    i += 1;
                }
                proof { assert(a@.take(i as int) =~= a@); }
                h
            }
        }
    }
    fn eq_ty(a: &TyNode, b: &TyNode) -> (r: bool)
        ensures r == match (*a, *b) { (TyNode::Var(x), TyNode::Var(y)) => x == y, (TyNode::App(x, s), TyNode::App(y, t)) => x == y && s@ == t@, _ => false }
    {
        match (a, b) {
            (TyNode::Var(x), TyNode::Var(y)) => *x == *y,
            (TyNode::App(x, s), TyNode::App(y, t)) => *x == *y && eq_u32s(s, t),
            _ => false,
        }
    }
    /// equal values have equal nodes
    proof fn ty_node_inj(&self, i: int, n: TyNode)
        requires self.wf_names(), self.wf_tys(), 0 <= i < self.tv@.len(), ty_ok(self.nv@, self.tv@, n, self.tv@.len() as int), ty_val(self.nv@, self.tv@, n) == self.tv@[i]
        ensures match (self.tys@[i], n) { (TyNode::Var(x), TyNode::Var(y)) => x == y, (TyNode::App(x, s), TyNode::App(y, t)) => x == y && s@ == t@, _ => false }
    {
        reveal(Arena::wf_names); reveal(Arena::wf_tys);
        let m = self.tys@[i];
        assert(ty_ok(self.nv@, self.tv@, m, i) && self.tv@[i] == ty_val(self.nv@, self.tv@, m));
        match (m, n) {
            (TyNode::App(x, s), TyNode::App(y, t)) => {
                let f = |k: u32| self.tv@[k as int];
                assert(s@.map_values(f) == t@.map_values(f));
                assert(s@.len() == s@.map_values(f).len() == t@.len());
                assert forall|k: int| 0 <= k < s@.len() implies s@[k] == t@[k] by {
                    assert(s@.map_values(f)[k] == t@.map_values(f)[k]);
                    assert(self.tv@[s@[k] as int] == self.tv@[t@[k] as int]);
                }
                assert(s@ =~= t@);
            }
            _ => {}
        }
    }
    proof fn ty_push(&self, o: &Arena, n: TyNode, val: Ty, f: bool, h: u64)
        requires o.wf0(), ty_ok(o.nv@, o.tv@, n, o.tv@.len() as int), val == ty_val(o.nv@, o.tv@, n), !o.tv@.contains(val),
            h == ty_hash(n), self.tix.wf(), self.tix.hashes() == o.tix.hashes().push(h),
            self.tv@ == o.tv@.push(val), self.tys@ == o.tys@.push(n), self.tyv@ == o.tyv@.push(f),
            self.wire == o.wire, self.nv == o.nv, self.mv == o.mv, self.names == o.names, self.nix == o.nix, self.tms == o.tms, self.mix == o.mix, self.tty == o.tty, self.vb == o.vb, self.htv == o.htv,
            !f ==> (n matches TyNode::App(_, a) && forall|k: int| 0 <= k < a.len() ==> !o.tyv@[#[trigger] a@[k] as int]),
        ensures self.wf0()
    {
        reveal(Arena::wf_names); reveal(Arena::wf_tys); reveal(Arena::wf_tms); reveal(Arena::wf_vb);
        let id = o.tv@.len() as int;
        assert(distinct(self.tv@)) by { assert forall|i: int, j: int| 0 <= i < j < self.tv@.len() implies #[trigger] self.tv@[i] != #[trigger] self.tv@[j] by { if j == id { assert(o.tv@[i] != val); } else { assert(o.tv@[i] != o.tv@[j]); } } }
        assert forall|i: int| 0 <= i < self.tv@.len() implies #[trigger] self.tix.hashes()[i] == ty_hash(self.tys@[i]) by { if i < id { assert(o.tix.hashes()[i] == ty_hash(o.tys@[i])); } }
            assert forall|i: int| 0 <= i < self.tv@.len() implies ty_ok(self.nv@, self.tv@, #[trigger] self.tys@[i], i) && self.tv@[i] == ty_val(self.nv@, self.tv@, self.tys@[i]) by {
                let m = self.tys@[i];
                if i < id { assert(m == o.tys@[i]); assert(ty_ok(o.nv@, o.tv@, o.tys@[i], i)); }
                match m { TyNode::App(x, a) => { assert(a@.map_values(|k: u32| self.tv@[k as int]) =~= a@.map_values(|k: u32| o.tv@[k as int])); } _ => {} }
            }
            assert forall|i: int, a: Name| 0 <= i < self.tv@.len() && !self.tyv@[i] implies !#[trigger] ty_has_var(a, self.tv@[i]) by {
                if i == id {
                    match self.tys@[i] { TyNode::App(x, l) => {
                        let s = l@.map_values(|k: u32| o.tv@[k as int]);
                        assert(val == Ty::App(self.nv@[x as int], s));
                        assert forall|k: int| 0 <= k < s.len() implies !ty_has_var(a, #[trigger] s[k]) by { assert(!o.tyv@[l@[k] as int]); assert(s[k] == o.tv@[l@[k] as int]); }
                        ty_has_var_app(a, self.nv@[x as int], s);
                    } _ => {} }
                } else { assert(self.tv@[i] == o.tv@[i]); assert(!o.tyv@[i]); }
            }
            assert(self.wf_tys());
            assert forall|i: int| 0 <= i < self.mv@.len() implies tm_ok(self.nv@, self.tv@, self.mv@, #[trigger] self.tms@[i], i) && self.mv@[i] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[i]) by {
                assert(tm_ok(o.nv@, o.tv@, o.mv@, o.tms@[i], i));
            }
            assert(self.wf_tms());
    }
    fn find_ty(&self, n: &TyNode, h: u64) -> (r: Option<u32>)
        requires self.wf0(), ty_ok(self.nv@, self.tv@, *n, self.tv@.len() as int), h == ty_hash(*n)
        ensures match r { Some(i) => i < self.tv@.len() && self.tv@[i as int] == ty_val(self.nv@, self.tv@, *n),
                          None => !self.tv@.contains(ty_val(self.nv@, self.tv@, *n)) }
    {
        let ghost val = ty_val(self.nv@, self.tv@, *n);
        proof { assert(self.tix.wf() && self.tix.hashes().len() == self.tv@.len() && self.tys.len() == self.tv@.len()) by { reveal(Arena::wf_tys); } }
        let mut p = self.tix.first(h);
        proof {
            assert forall|i: int| 0 <= i < self.tv@.len() implies self.tv@[i] != val || #[trigger] self.tix.cand(p, i) by {
                if self.tv@[i] == val { self.ty_node_inj(i, *n); assert(self.tix.hashes()[i] == ty_hash(self.tys@[i])) by { reveal(Arena::wf_tys); } }
            }
        }
        while p != NONE
            invariant self.wf0(), ty_ok(self.nv@, self.tv@, *n, self.tv@.len() as int), p == NONE || p < self.tv@.len(), val == ty_val(self.nv@, self.tv@, *n),
                self.tix.wf(), self.tix.hashes().len() == self.tv@.len(), self.tys.len() == self.tv@.len(),
                forall|i: int| 0 <= i < self.tv@.len() ==> self.tv@[i] != val || #[trigger] self.tix.cand(p, i)
            decreases (if p == NONE { 0int } else { p + 1 })
        {
            if Self::eq_ty(&self.tys[p as usize], n) {
                proof { reveal(Arena::wf_tys); assert(self.tv@[p as int] == ty_val(self.nv@, self.tv@, self.tys@[p as int])); }
                return Some(p);
            }
            let q = self.tix.next(p);
            proof { assert forall|i: int| 0 <= i < self.tv@.len() implies self.tv@[i] != val || #[trigger] self.tix.cand(q, i) by {
                if i == p { if self.tv@[i] == val { self.ty_node_inj(i, *n); } } else { assert(self.tv@[i] != val || self.tix.cand(p, i)); } } }
            p = q;
        }
        proof { assert forall|i: int| 0 <= i < self.tv@.len() implies self.tv@[i] != val by { self.tix.no_cand(i); assert(self.tv@[i] != val || self.tix.cand(NONE, i)); } }
        None
    }
    pub fn mk_ty(&mut self, n: TyNode) -> (r: Option<u32>)
        requires old(self).wf0(), ty_ok(old(self).nv@, old(self).tv@, n, old(self).tv@.len() as int)
        ensures final(self).wf0(), old(self).wf() ==> final(self).wf(), final(self).ext(old(self)), final(self).mv == old(self).mv, final(self).nv == old(self).nv,
            r matches Some(i) ==> i < final(self).tv@.len() && final(self).tv@[i as int] == ty_val(old(self).nv@, old(self).tv@, n),
            final(self).tv@.len() <= old(self).tv@.len() + 1, r is None ==> final(self).tv@.len() >= 0xffff_fff0
    {
        let h = Self::hash_ty(&n);
        if let Some(p) = self.find_ty(&n, h) { return Some(p); }
        let ghost val = ty_val(self.nv@, self.tv@, n);
        proof { assert(self.tys.len() == self.tv@.len() && self.tyv.len() == self.tv@.len() && self.tix.wf() && self.tix.hashes().len() == self.tv@.len()) by { reveal(Arena::wf_tys); } }
        if self.tys.len() >= 0xffff_fff0 { return None; }
        let id = self.tys.len() as u32;
        let f = match &n {
            TyNode::Var(_) => true,
            TyNode::App(_, a) => {
                let mut i = 0usize; let mut f = false;
                while i < a.len()
                    invariant i <= a.len(), self.tyv.len() == self.tv@.len(), forall|k: int| 0 <= k < a.len() ==> (#[trigger] a@[k]) < self.tv@.len(),
                        !f ==> forall|k: int| 0 <= k < i ==> !self.tyv@[#[trigger] a@[k] as int]
                    decreases a.len() - i
                { if self.tyv[a[i] as usize] { f = true; } i += 1; }
                f
            }
        };
        self.tix.push(h);
        self.tys.push(n);
        self.tyv.push(f);
        self.tv = Ghost(self.tv@.push(val));
        proof { self.ty_push(old(self), n, val, f, h); reveal(Arena::wf_base); }
        Some(id)
    }

    // ------------------------------------------------------------ terms
    fn hash_tm(n: &TmNode) -> (h: u64) ensures h == tm_hash(*n) {
        match n {
            TmNode::Var(a, b) => mix(mix(1, *a as u64), *b as u64),
            TmNode::Const(a, b) => mix(mix(2, *a as u64), *b as u64),
            TmNode::Comb(a, b) => mix(mix(3, *a as u64), *b as u64),
            TmNode::Abs(a, b) => mix(mix(4, *a as u64), *b as u64),
        }
    }
    fn eq_tm(a: TmNode, b: TmNode) -> (r: bool) ensures r == (a == b) {
        match (a, b) {
            (TmNode::Var(a, b), TmNode::Var(c, d)) => a == c && b == d,
            (TmNode::Const(a, b), TmNode::Const(c, d)) => a == c && b == d,
            (TmNode::Comb(a, b), TmNode::Comb(c, d)) => a == c && b == d,
            (TmNode::Abs(a, b), TmNode::Abs(c, d)) => a == c && b == d,
            _ => false,
        }
    }
    proof fn tm_node_inj(&self, i: int, n: TmNode)
        requires self.wf(), 0 <= i < self.mv@.len(), tm_ok(self.nv@, self.tv@, self.mv@, n, self.mv@.len() as int), tm_val(self.nv@, self.tv@, self.mv@, n) == self.mv@[i]
        ensures self.tms@[i] == n
    {
        reveal(Arena::wf_names); reveal(Arena::wf_tys); reveal(Arena::wf_tms);
        let m = self.tms@[i];
        assert(tm_ok(self.nv@, self.tv@, self.mv@, m, i) && self.mv@[i] == tm_val(self.nv@, self.tv@, self.mv@, m));
        match (m, n) {
            (TmNode::Abs(v, b), TmNode::Abs(w, c)) => { assert(self.mv@[v as int] == self.mv@[w as int]); }
            _ => {}
        }
    }
    fn flags(&self, n: TmNode, id: u32) -> (r: (u64, bool))
        requires self.wf(), tm_ok(self.nv@, self.tv@, self.mv@, n, self.mv@.len() as int)
        ensures r.0 == (match n { TmNode::Var(..) => bit(id), TmNode::Const(..) => 0u64,
                TmNode::Comb(a, b) => self.vb@[a as int] | self.vb@[b as int], TmNode::Abs(a, b) => self.vb@[b as int] }),
            r.1 == (match n { TmNode::Var(_, y) => self.tyv@[y as int], TmNode::Const(_, y) => self.tyv@[y as int],
                TmNode::Comb(a, b) => self.htv@[a as int] || self.htv@[b as int], TmNode::Abs(a, b) => self.htv@[a as int] || self.htv@[b as int] }),
    {
        proof { reveal(Arena::wf_tys); reveal(Arena::wf_tms); }
        match n {
            TmNode::Var(_, y) => { proof { assert(((id & 63) as u64) < 64) by (bit_vector); } (1u64 << ((id & 63) as u64), self.tyv[y as usize]) },
            TmNode::Const(_, y) => (0u64, self.tyv[y as usize]),
            TmNode::Comb(a, b) => (self.vb[a as usize] | self.vb[b as usize], self.htv[a as usize] || self.htv[b as usize]),
            TmNode::Abs(a, b) => (self.vb[b as usize], self.htv[a as usize] || self.htv[b as usize]),
        }
    }
    fn find_tm(&self, n: TmNode, h: u64) -> (r: Option<u32>)
        requires self.wf(), tm_ok(self.nv@, self.tv@, self.mv@, n, self.mv@.len() as int), h == tm_hash(n)
        ensures match r { Some(i) => i < self.mv@.len() && self.mv@[i as int] == tm_val(self.nv@, self.tv@, self.mv@, n),
                          None => !self.mv@.contains(tm_val(self.nv@, self.tv@, self.mv@, n)) }
    {
        let ghost val = tm_val(self.nv@, self.tv@, self.mv@, n);
        proof { assert(self.mix.wf() && self.mix.hashes().len() == self.mv@.len() && self.tms.len() == self.mv@.len()) by { reveal(Arena::wf_tms); } }
        let mut p = self.mix.first(h);
        proof {
            assert forall|i: int| 0 <= i < self.mv@.len() implies self.mv@[i] != val || #[trigger] self.mix.cand(p, i) by {
                if self.mv@[i] == val { self.tm_node_inj(i, n); assert(self.mix.hashes()[i] == tm_hash(self.tms@[i])) by { reveal(Arena::wf_tms); } }
            }
        }
        while p != NONE
            invariant self.wf(), tm_ok(self.nv@, self.tv@, self.mv@, n, self.mv@.len() as int), p == NONE || p < self.mv@.len(), val == tm_val(self.nv@, self.tv@, self.mv@, n),
                self.mix.wf(), self.mix.hashes().len() == self.mv@.len(), self.tms.len() == self.mv@.len(),
                forall|i: int| 0 <= i < self.mv@.len() ==> self.mv@[i] != val || #[trigger] self.mix.cand(p, i)
            decreases (if p == NONE { 0int } else { p + 1 })
        {
            if Self::eq_tm(self.tms[p as usize], n) {
                proof { reveal(Arena::wf_tms); assert(self.mv@[p as int] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[p as int])); }
                return Some(p);
            }
            let q = self.mix.next(p);
            proof { assert forall|i: int| 0 <= i < self.mv@.len() implies self.mv@[i] != val || #[trigger] self.mix.cand(q, i) by {
                if i == p { if self.mv@[i] == val { self.tm_node_inj(i, n); } } else { assert(self.mv@[i] != val || self.mix.cand(p, i)); } } }
            p = q;
        }
        proof { assert forall|i: int| 0 <= i < self.mv@.len() implies self.mv@[i] != val by { self.mix.no_cand(i); assert(self.mv@[i] != val || self.mix.cand(NONE, i)); } }
        None
    }
    /// Intern node n, whose type is number ty.
    pub fn mk_tm(&mut self, n: TmNode, ty: u32) -> (r: Option<u32>)
        requires old(self).wf(), tm_ok(old(self).nv@, old(self).tv@, old(self).mv@, n, old(self).mv@.len() as int),
            ty < old(self).tv@.len(), old(self).tv@[ty as int] == type_of(tm_val(old(self).nv@, old(self).tv@, old(self).mv@, n))
        ensures final(self).wf(), final(self).ext(old(self)), final(self).tv == old(self).tv, final(self).nv == old(self).nv,
            r matches Some(i) ==> i < final(self).mv@.len() && final(self).mv@[i as int] == tm_val(old(self).nv@, old(self).tv@, old(self).mv@, n),
            r is None ==> final(self).mv@.len() >= 0xffff_fff0
    {
        let h = Self::hash_tm(&n);
        if let Some(p) = self.find_tm(n, h) { return Some(p); }
        let ghost val = tm_val(self.nv@, self.tv@, self.mv@, n);
        proof { assert(self.tms.len() == self.mv@.len() && self.vb.len() == self.mv@.len() && self.htv.len() == self.mv@.len() && self.mix.wf() && self.mix.hashes().len() == self.mv@.len()) by { reveal(Arena::wf_tms); }
            assert(self.tyv.len() == self.tv@.len()) by { reveal(Arena::wf_tys); } }
        if self.tms.len() >= 0xffff_fff0 { return None; }
        let id = self.tms.len() as u32;
        let (f, tvf) = self.flags(n, id);
        self.mix.push(h);
        self.tms.push(n);
        self.tty.push(ty);
        self.vb.push(f);
        self.htv.push(tvf);
        self.mv = Ghost(self.mv@.push(val));
        proof { self.tm_push(old(self), n, val, f, tvf, h, ty); }
        Some(id)
    }
    proof fn tm_push(&self, o: &Arena, n: TmNode, val: Tm, f: u64, tvf: bool, h: u64, ty: u32)
        requires o.wf(), tm_ok(o.nv@, o.tv@, o.mv@, n, o.mv@.len() as int), val == tm_val(o.nv@, o.tv@, o.mv@, n), !o.mv@.contains(val),
            ty < o.tv@.len(), o.tv@[ty as int] == type_of(val), o.mv@.len() < 0xffff_fff0, h == tm_hash(n),
            self.mix.wf(), self.mix.hashes() == o.mix.hashes().push(h),
            self.mv@ == o.mv@.push(val), self.vb@ == o.vb@.push(f), self.tms@ == o.tms@.push(n), self.tty@ == o.tty@.push(ty), self.htv@ == o.htv@.push(tvf),
            self.wire == o.wire, self.nv == o.nv, self.tv == o.tv, self.names == o.names, self.nix == o.nix, self.tys == o.tys, self.tix == o.tix, self.tyv == o.tyv,
            f == (match n { TmNode::Var(..) => bit(o.mv@.len() as u32), TmNode::Const(..) => 0u64,
                TmNode::Comb(a, b) => o.vb@[a as int] | o.vb@[b as int], TmNode::Abs(a, b) => o.vb@[b as int] }),
            tvf == (match n { TmNode::Var(_, y) => o.tyv@[y as int], TmNode::Const(_, y) => o.tyv@[y as int],
                TmNode::Comb(a, b) => o.htv@[a as int] || o.htv@[b as int], TmNode::Abs(a, b) => o.htv@[a as int] || o.htv@[b as int] }),
            self.fun_id == o.fun_id, self.eq_id == o.eq_id, self.bool_id == o.bool_id,
        ensures self.wf()
    {
        reveal(Arena::wf_tys); reveal(Arena::wf_tms); reveal(Arena::wf_base);
        let id = o.mv@.len() as int;
        assert(distinct(self.mv@)) by { assert forall|i: int, j: int| 0 <= i < j < self.mv@.len() implies #[trigger] self.mv@[i] != #[trigger] self.mv@[j] by { if j == id { assert(o.mv@[i] != val); } else { assert(o.mv@[i] != o.mv@[j]); } } }
        assert forall|i: int| 0 <= i < self.mv@.len() implies #[trigger] self.mix.hashes()[i] == tm_hash(self.tms@[i]) by { if i < id { assert(o.mix.hashes()[i] == tm_hash(o.tms@[i])); } }
        assert forall|i: int| 0 <= i < self.mv@.len() implies (#[trigger] self.tty@[i]) < self.tv@.len() && self.tv@[self.tty@[i] as int] == type_of(self.mv@[i]) by { if i < id { assert(o.tty@[i] < o.tv@.len()); } }
            assert forall|i: int| 0 <= i < self.mv@.len() implies tm_ok(self.nv@, self.tv@, self.mv@, #[trigger] self.tms@[i], i) && self.mv@[i] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[i]) by {
                if i < id { assert(tm_ok(o.nv@, o.tv@, o.mv@, o.tms@[i], i)); }
            }
            assert forall|i: int, a: Name| 0 <= i < self.mv@.len() && !self.htv@[i] implies !#[trigger] tm_has_tyvar(a, self.mv@[i]) by {
                if i == id {
                    match n {
                        TmNode::Abs(v, b) => { assert(!tm_has_tyvar(a, o.mv@[v as int])); assert(!tm_has_tyvar(a, o.mv@[b as int])); }
                        TmNode::Comb(v, b) => { assert(!tm_has_tyvar(a, o.mv@[v as int])); assert(!tm_has_tyvar(a, o.mv@[b as int])); }
                        TmNode::Var(_, y) => { assert(!ty_has_var(a, o.tv@[y as int])); }
                        TmNode::Const(_, y) => { assert(!ty_has_var(a, o.tv@[y as int])); }
                    }
                } else { assert(self.mv@[i] == o.mv@[i]); }
            }
            assert(self.wf_tms());
            self.vb_push(o, n, val, f);
            reveal(Arena::wf_names); reveal(Arena::wf_tys);
            assert(self.wf_names()); assert(self.wf_tys());
    }
    /// The filter stays right when node n is added.
    proof fn vb_push(&self, o: &Arena, n: TmNode, val: Tm, f: u64)
        requires o.wf_vb(), o.wf_tms(), self.wf_tms(), self.mv@ == o.mv@.push(val), self.vb@ == o.vb@.push(f), self.tms@ == o.tms@.push(n), o.mv@.len() < 0xffff_fff0,
            self.wire == o.wire, self.nv == o.nv, self.tv == o.tv,
            f == (match n { TmNode::Var(..) => bit(o.mv@.len() as u32), TmNode::Const(..) => 0u64,
                TmNode::Comb(a, b) => o.vb@[a as int] | o.vb@[b as int], TmNode::Abs(a, b) => o.vb@[b as int] })
        ensures self.wf_vb()
    {
        reveal(Arena::wf_vb); reveal(Arena::wf_tms);
        let id = o.mv@.len() as int;
        assert(tm_ok(self.nv@, self.tv@, self.mv@, self.tms@[id], id) && self.mv@[id] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[id]));
        assert forall|v: u32, t: int| v < self.mv@.len() && 0 <= t < self.mv@.len() && #[trigger] self.vb@[t] & #[trigger] bit(v) == 0 && self.mv@[v as int] is Var
            implies !vfree_in(self.mv@[v as int], self.mv@[t]) by {
            let x = self.mv@[v as int];
            if t < id && v < id { assert(o.vb@[t] & bit(v) == 0); }
            else if t < id { self.fresh_not_free(v as int, t); }
            else {
                match n {
                    TmNode::Var(..) => {
                        if v != id { assert(self.mv@[v as int] != self.mv@[id]); }
                        else { let k = (v & 63) as u64; assert(v & 63 < 64) by (bit_vector); assert((1u64 << k) & (1u64 << k) != 0) by (bit_vector) requires k < 64; }
                    }
                    TmNode::Const(..) => {}
                    TmNode::Comb(a, b) => {
                        let (p, q, w) = (o.vb@[a as int], o.vb@[b as int], bit(v));
                        assert(p & w == 0 && q & w == 0) by (bit_vector) requires (p | q) & w == 0;
                        if v < id { assert(o.vb@[a as int] & bit(v) == 0); assert(o.vb@[b as int] & bit(v) == 0); }
                        else { self.fresh_not_free(v as int, a as int); self.fresh_not_free(v as int, b as int); }
                    }
                    TmNode::Abs(a, b) => {
                        if v < id { assert(o.vb@[b as int] & bit(v) == 0); } else { self.fresh_not_free(v as int, b as int); }
                    }
                }
            }
        }
    }
    /// A variable does not occur in terms with smaller numbers.
    proof fn fresh_not_free(&self, v: int, t: int)
        requires self.wf_tms(), 0 <= t < v < self.mv@.len(), self.mv@[v] is Var
        ensures !vfree_in(self.mv@[v], self.mv@[t])
        decreases t
    {
        reveal(Arena::wf_tms);
        assert(tm_ok(self.nv@, self.tv@, self.mv@, self.tms@[t], t) && self.mv@[t] == tm_val(self.nv@, self.tv@, self.mv@, self.tms@[t]));
        assert(self.mv@[t] != self.mv@[v]);
        match self.tms@[t] {
            TmNode::Comb(a, b) => { self.fresh_not_free(v, a as int); self.fresh_not_free(v, b as int); }
            TmNode::Abs(a, b) => { self.fresh_not_free(v, b as int); }
            _ => {}
        }
    }
    pub proof fn ext_trans(&self, b: &Arena, c: &Arena)
        requires self.ext(b), b.ext(c)
        ensures self.ext(c)
    {
        assert forall|i: int| 0 <= i < c.nv@.len() implies #[trigger] self.nv@[i] == c.nv@[i] by { assert(b.nv@[i] == c.nv@[i]); }
        assert forall|i: int| 0 <= i < c.tv@.len() implies #[trigger] self.tv@[i] == c.tv@[i] by { assert(b.tv@[i] == c.tv@[i]); }
        assert forall|i: int| 0 <= i < c.mv@.len() implies #[trigger] self.mv@[i] == c.mv@[i] by { assert(b.mv@[i] == c.mv@[i]); }
    }
}

pub proof fn ty_has_var_app(a: Name, n: Name, s: Seq<Ty>)
    ensures ty_has_var(a, Ty::App(n, s)) <==> exists|i: int| 0 <= i < s.len() && ty_has_var(a, #[trigger] s[i])
{}
pub fn eq_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool) ensures r == (a@ == b@) {
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(), forall|k: int| 0 <= k < i ==> a@[k] == b@[k]
        decreases a.len() - i
    { if a[i] != b[i] { return false; } i += 1; }
    proof { assert(a@ =~= b@); }
    true
}
pub fn eq_u32s(a: &Vec<u32>, b: &Vec<u32>) -> (r: bool) ensures r == (a@ == b@) {
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(), forall|k: int| 0 <= k < i ==> a@[k] == b@[k]
        decreases a.len() - i
    { if a[i] != b[i] { return false; } i += 1; }
    proof { assert(a@ =~= b@); }
    true
}
}
