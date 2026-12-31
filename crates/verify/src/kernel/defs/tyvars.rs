//! Collect the type variables of the reachable term and type nodes.
#![allow(unexpected_cfgs)]
use super::*;
use std::collections::HashSet;

mod proof;
#[cfg(verus_keep_ghost)]
use proof::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

type Variables = (Vec<u32>, Vec<u32>);

/// Keep the names and type IDs in the same order throughout collection.
fn add_variable(a: &Arena, r: &mut Variables, n: u32, y: u32)
    requires a.wf(), collected(a, old(r)), n < a.nv@.len(), y < a.tv@.len(),
        a.tv@[y as int] == Ty::Var(a.nv@[n as int])
    ensures collected(a, final(r)),
        names(a, final(r)).to_set() == names(a, old(r)).to_set().insert(a.nv@[n as int])
{
    reveal(collected);
    let ghost ns = names(a, old(r));
    let ghost name = a.nv@[n as int];
    let mut i = 0;
    while i < r.0.len()
        invariant i <= r.0.len(), *r == *old(r), a.wf(),collected(a, r),
            n < a.nv@.len(), name == a.nv@[n as int], ns == names(a, r),
            forall|j: int| 0 <= j < i ==> cmp_name(#[trigger] ns[j], name) < 0
        ensures i <= r.0.len(), i == r.0.len() || cmp_name(ns[i as int], name) >= 0,
            forall|j: int| 0 <= j < i ==> cmp_name(#[trigger] ns[j], name) < 0
        decreases r.0.len() - i
    {
        proof {
            reveal(collected);
            assert(r.0@[i as int] < a.nv@.len());
        }
        let c = a.ord_name(r.0[i], n);
        if c >= 0 { break; }
        i += 1;
    }
    if i < r.0.len() && r.0[i] == n {
        proof {
            assert(ns[i as int] == name);
            assert(ns.contains(name));
            ns.to_set_ensures();
            assert(ns.to_set().insert(name) =~= ns.to_set());
        }
        return;
    }
    proof { locate_name(a,old(r),n,i as int); }
    r.0.insert(i,n);
    r.1.insert(i,y);
    proof { insert_vars(a,old(r),r,n,y,i as int); }
}

impl Arena {
    #[verifier::spinoff_prover]
    fn collect_tyvars_ty(&self, y: u32, types: &mut HashSet<u32>, r: &mut Variables)
        requires self.wf(), y < self.tv@.len(), collected(self, old(r)),
            vstd::std_specs::hash::hash_set_wf(old(types)),
            accounted_types(self, old(types)@, names(self, old(r)).to_set())
        ensures collected(self, final(r)),vstd::std_specs::hash::hash_set_wf(final(types)),
            accounted_types(self, final(types)@, names(self, final(r)).to_set()),
            covers_ty(self, y as int, names(self, final(r)).to_set()),
            names(self, old(r)).to_set().subset_of(names(self, final(r)).to_set()),
            forall|n: Name| #[trigger] names(self, final(r)).to_set().contains(n) ==>
                names(self, old(r)).to_set().contains(n) || ty_has_var(n, self.tv@[y as int])
        decreases y
    {
        proof { reveal(Arena::wf_tys); }
        if !self.tyv[y as usize] {
            proof { reveal(covers_ty); }
            return;
        }
        if types.contains(&y) {
            proof { reveal(accounted_types); }
            return;
        }
        let ghost start = names(self, r).to_set();
        let ghost root = self.tv@[y as int];
        proof { assert(ty_ok(self.nv@, self.tv@, self.tys@[y as int], y as int)); }
        match &self.tys[y as usize] {
            TyNode::Var(n) => {
                add_variable(self,r,*n,y);
                proof {
                    reveal(covers_ty);
                    extend_seen_types(self,types@,start,names(self,r).to_set());
                }
            }
            TyNode::App(_, args) => {
                let mut i = 0;
                while i < args.len()
                    invariant i <= args.len(),self.wf(),y < self.tv@.len(),root == self.tv@[y as int],
                        root is App,root->App_1 == args@.map_values(|j: u32| self.tv@[j as int]),
                        forall|j: int| 0 <= j < args.len() ==> #[trigger] args@[j] < y,
                        vstd::std_specs::hash::hash_set_wf(types),collected(self,r),
                        start == names(self, old(r)).to_set(),start.subset_of(names(self,r).to_set()),
                        accounted_types(self,types@,names(self,r).to_set()),
                        forall|j: int| 0 <= j < i ==> #[trigger] covers_ty(self,args@[j] as int,names(self,r).to_set()),
                        forall|n: Name| #[trigger] names(self,r).to_set().contains(n) ==>
                            start.contains(n) || ty_has_var(n,root)
                    decreases args.len()-i
                {
                    let ghost before=names(self,r).to_set();
                    let t=args[i];
                    self.collect_tyvars_ty(t,types,r);
                    proof {
                        let after=names(self,r).to_set();
                        assert forall|j: int| 0 <= j <= i implies #[trigger] covers_ty(self,args@[j] as int,after) by {
                            if j<i { extend_type(self,args@[j] as int,before,after); }
                            else { assert(args@[j]==t); }
                        }
                        assert forall|n:Name| #[trigger] after.contains(n) implies start.contains(n)||ty_has_var(n,root) by {
                            if !before.contains(n) { assert(ty_has_var(n,root->App_1[i as int])); }
                        }
                    }
                    i+=1;
                }
                proof {
                    reveal(covers_ty);
                    assert(covers_ty(self,y as int,names(self,r).to_set())) by {
                        assert forall|n:Name| #[trigger] ty_has_var(n,root) implies names(self,r).to_set().contains(n) by {
                            let aspec=root->App_1;
                            let j=choose|j:int| 0<=j<aspec.len() && ty_has_var(n,#[trigger] aspec[j]);
                            assert(covers_ty(self,args@[j] as int,names(self,r).to_set()));
                        }
                    }
                }
            }
        }
        let ghost prev=types@;
        types.insert(y);
        proof {
            reveal(accounted_types);
            assert(accounted_types(self,types@,names(self,r).to_set()));
        }
    }

    #[verifier::spinoff_prover]
    fn collect_tyvars_tm(&self, t: u32, walk: u64, terms: &mut Memo, types: &mut HashSet<u32>, r: &mut Variables)
        requires self.wf(), t < self.mv@.len(), collected(self, old(r)),
            old(terms).wf(),1<=walk<=old(terms).now(),
            vstd::std_specs::hash::hash_set_wf(old(types)),
            accounted_types(self, old(types)@, names(self, old(r)).to_set()),
            accounted_terms(self, old(terms), walk, names(self, old(r)).to_set())
        ensures collected(self, final(r)),vstd::std_specs::hash::hash_set_wf(final(types)),
            final(terms).wf(),final(terms).now()==old(terms).now(),
            accounted_types(self, final(types)@, names(self, final(r)).to_set()),
            accounted_terms(self, final(terms), walk, names(self, final(r)).to_set()),
            covers_tm(self, t as int, names(self, final(r)).to_set()),
            names(self, old(r)).to_set().subset_of(names(self, final(r)).to_set()),
            forall|n: Name| #[trigger] names(self, final(r)).to_set().contains(n) ==>
                names(self, old(r)).to_set().contains(n) || tm_has_tyvar(n, self.mv@[t as int])
        decreases t
    {
        proof { reveal(Arena::wf_tms); }
        if !self.htv[t as usize] {
            proof { reveal(covers_tm); }
            return;
        }
        if terms.get(walk,t).is_some() {
            proof { reveal(accounted_terms); }
            return;
        }
        let ghost start=names(self,r).to_set();
        let ghost root=self.mv@[t as int];
        match self.node(t) {
            TmNode::Var(_,y) | TmNode::Const(_,y) => {
                self.collect_tyvars_ty(y,types,r);
                proof {
                    reveal(covers_ty);
                    reveal(covers_tm);
                    extend_seen_terms(self,terms,walk,start,names(self,r).to_set());
                }
            }
            TmNode::Comb(f,x) | TmNode::Abs(f,x) => {
                self.collect_tyvars_tm(f,walk,terms,types,r);
                let ghost mid=names(self,r).to_set();
                self.collect_tyvars_tm(x,walk,terms,types,r);
                proof {
                    reveal(covers_tm);
                    let end=names(self,r).to_set();
                    extend_term(self,f as int,mid,end);
                    assert forall|n:Name| #[trigger] tm_has_tyvar(n,root) implies end.contains(n) by {
                        if tm_has_tyvar(n,self.mv@[f as int]) {} else { assert(tm_has_tyvar(n,self.mv@[x as int])); }
                    }
                    assert forall|n:Name| #[trigger] end.contains(n) implies start.contains(n)||tm_has_tyvar(n,root) by {}
                }
            }
        }
        let ghost before=*terms;
        terms.put(walk,t,t);
        proof {
            reveal(accounted_terms);
            assert forall|i:int| #[trigger] terms.has(walk,i) implies 0<=i<self.mv@.len() &&
                covers_tm(self,i,names(self,r).to_set()) by {
                if i!=t { assert(before.has(walk,i)); }
            }
        }
    }

    /// Return the type variables of t, in increasing name order.
    pub fn tyvars(&self, m: &mut Memo, t: u32) -> (r: Option<(Vec<u32>, Vec<u32>)>)
        requires self.wf(), t < self.mv@.len(), old(m).wf()
        ensures final(m).wf(), r is None ==> self.full() || final(m).exhausted(),
            r matches Some(p) ==> p.0.len() <= self.tv@.len() &&
                hok2(p.0@, self.nv@.len() as int) && hok2(p.1@, self.tv@.len() as int) &&
                p.0.len() == p.1.len() && sorted_tyvars(self.mv@[t as int], nmv(self.nv@, p.0@)) &&
                (forall|i: int| 0 <= i < p.0.len() ==>
                    self.tv@[#[trigger] p.1@[i] as int] == Ty::Var(self.nv@[p.0@[i] as int]))
    {
        let walk=m.fresh()?;
        let mut types=HashSet::new();
        let mut result=(Vec::new(),Vec::new());
        proof {
            reveal(accounted_types);
            reveal(accounted_terms);
            reveal(collected);
            let ns=names(self,&result);
            assert(ns =~= Seq::<Name>::empty());
            assert(ns.to_set() =~= Set::<Name>::empty()) by { ns.to_set_ensures(); }
        }
        self.collect_tyvars_tm(t,walk,m,&mut types,&mut result);
        proof {
            reveal(covers_tm);
            reveal(collected);
            size_bound(self,&result);
            let ns=names(self,&result);
            ns.to_set_ensures();
            assert forall|n:Name| ns.contains(n) <==> #[trigger] tm_has_tyvar(n,self.mv@[t as int]) by {
                assert(ns.to_set().contains(n) == ns.contains(n));
                assert(covers_tm(self,t as int,ns.to_set()));
            }
            assert(sorted_tyvars(self.mv@[t as int],ns));
        }
        Some(result)
    }
}
}
