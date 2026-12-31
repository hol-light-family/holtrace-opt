//! A visited node's type variables are already in the growing result set.
use super::*;

verus! {

pub(super) open spec fn names(a: &Arena, r: &Variables) -> Seq<Name> { nmv(a.nv@, r.0@) }

#[verifier::opaque]
pub(super) open spec fn collected(a: &Arena, r: &Variables) -> bool {
    &&& r.0.len() == r.1.len()
    &&& hok2(r.0@, a.nv@.len() as int)
    &&& hok2(r.1@, a.tv@.len() as int)
    &&& sorted_names(names(a, r))
    &&& forall|i: int| 0 <= i < r.1.len()
        ==> a.tv@[(#[trigger] r.1@[i]) as int] == Ty::Var(a.nv@[r.0@[i] as int])
}

#[verifier::opaque]
pub(super) open spec fn covers_ty(a: &Arena, y: int, found: Set<Name>) -> bool {
    forall|n: Name| #[trigger] ty_has_var(n, a.tv@[y]) ==> found.contains(n)
}

#[verifier::opaque]
pub(super) open spec fn covers_tm(a: &Arena, t: int, found: Set<Name>) -> bool {
    forall|n: Name| #[trigger] tm_has_tyvar(n, a.mv@[t]) ==> found.contains(n)
}

#[verifier::opaque]
pub(super) open spec fn accounted_types(a: &Arena, seen: Set<u32>, found: Set<Name>) -> bool {
    forall|y: u32| #[trigger] seen.contains(y) ==> y < a.tv@.len() && covers_ty(a, y as int, found)
}

#[verifier::opaque]
pub(super) open spec fn accounted_terms(a: &Arena, m: &Memo, c: u64, found: Set<Name>) -> bool {
    forall|t: int| #[trigger] m.has(c, t) ==> 0 <= t < a.mv@.len() && covers_tm(a, t, found)
}

pub(super) proof fn extend_type(a: &Arena, y: int, before: Set<Name>, after: Set<Name>)
    requires covers_ty(a, y, before), before.subset_of(after)
    ensures covers_ty(a, y, after)
{ reveal(covers_ty); }

pub(super) proof fn extend_term(a: &Arena, t: int, before: Set<Name>, after: Set<Name>)
    requires covers_tm(a, t, before), before.subset_of(after)
    ensures covers_tm(a, t, after)
{ reveal(covers_tm); }

pub(super) proof fn extend_seen_types(a: &Arena, seen: Set<u32>, before: Set<Name>, after: Set<Name>)
    requires accounted_types(a, seen, before), before.subset_of(after)
    ensures accounted_types(a, seen, after)
{
    reveal(accounted_types);
    assert forall|y: u32| #[trigger] seen.contains(y) implies y < a.tv@.len() && covers_ty(a, y as int, after)
    by { extend_type(a, y as int, before, after); }
}

pub(super) proof fn extend_seen_terms(a: &Arena, m: &Memo, c: u64, before: Set<Name>, after: Set<Name>)
    requires accounted_terms(a, m, c, before), before.subset_of(after)
    ensures accounted_terms(a, m, c, after)
{
    reveal(accounted_terms);
    assert forall|t: int| #[trigger] m.has(c, t) implies 0 <= t < a.mv@.len() && covers_tm(a, t, after)
    by { extend_term(a, t, before, after); }
}

pub(super) proof fn size_bound(a: &Arena, r: &Variables)
    requires collected(a, r)
    ensures r.1.len() <= a.tv@.len()
{
    reveal(collected);
    let ns = names(a, r);
    let ids = r.1@.map_values(|i: u32| i as int);
    assert(ids.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < ids.len() implies #[trigger] ids[i] != #[trigger] ids[j]
        by {
            if ids[i] == ids[j] {
                assert(ns[i] == ns[j]);
                holtrace_spec::trace::syntax_facts::cmp_name_refl(ns[i]);
            }
        }
    }
    ids.unique_seq_to_set();
    ids.to_set_ensures();
    let range = vstd::set_lib::set_int_range(0, a.tv@.len() as int);
    vstd::set_lib::lemma_int_range(0, a.tv@.len() as int);
    assert(ids.to_set().subset_of(range)) by {
        assert forall|v: int| #[trigger] ids.to_set().contains(v) implies range.contains(v) by {
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == v;
            assert(r.1@[i] == v);
        }
    }
    vstd::set_lib::lemma_len_subset(ids.to_set(), range);
}

pub(super) proof fn locate_name(a:&Arena,o:&Variables,n:u32,i:int)
    requires collected(a,o),n<a.nv@.len(),0<=i<=o.0.len(),
        a.wf(),i<o.0.len() ==> o.0@[i]!=n,
        forall|j:int|0<=j<i ==> cmp_name(#[trigger] names(a,o)[j],a.nv@[n as int])<0,
        i<o.0.len() ==> cmp_name(names(a,o)[i],a.nv@[n as int])>=0
    ensures sorted_names(names(a,o).insert(i,a.nv@[n as int]))
{
    reveal(collected);
    let ns=names(a,o);
    let name = a.nv@[n as int];
    assert forall|j: int| 0 <= j < ns.len() implies #[trigger] ns[j] != name by {
        if j < i {
            holtrace_spec::trace::syntax_facts::cmp_name_refl(name);
        } else {
            assert(i < ns.len());
            a.inj_name(n as int, o.0@[i] as int);
            if j > i {
                assert(cmp_name(ns[i], ns[j]) < 0);
                if ns[j] == name { assert(cmp_name(ns[i], name) < 0); }
            }
        }
    }
    insert_name(ns, name, i);
}

pub(super) proof fn insert_vars(a:&Arena,o:&Variables,r:&Variables,n:u32,y:u32,i:int)
    requires collected(a,o),n<a.nv@.len(),y<a.tv@.len(),
        a.tv@[y as int]==Ty::Var(a.nv@[n as int]),
        0<=i<=o.0.len(),r.0@==o.0@.insert(i,n),r.1@==o.1@.insert(i,y),
        sorted_names(names(a,o).insert(i,a.nv@[n as int]))
    ensures collected(a,r),
        names(a,r).to_set()==names(a,o).to_set().insert(a.nv@[n as int])
{
    reveal(collected);
    let ns=names(a,o);
    let name=a.nv@[n as int];
    let next = names(a, r);
    assert(next =~= ns.insert(i, name));
    assert(next.to_set() =~= ns.to_set().insert(name)) by {
        next.to_set_ensures();
        ns.to_set_ensures();
        assert forall|x:Name| #[trigger] next.contains(x) == (ns.contains(x)||x==name) by {
            if next.contains(x) {
                let j=choose|j:int|0<=j<next.len() && next[j]==x;
                if j<i { assert(ns[j]==x); }
                else if j==i { assert(x==name); }
                else { assert(ns[j-1]==x); }
            } else if x==name {
                assert(next[i]==x);
            } else if ns.contains(x) {
                let j=choose|j:int| 0<=j<ns.len() && ns[j]==x;
                assert(next[if j<i {j} else {j+1}]==x);
            }
        }
    }
    assert forall|j: int| 0 <= j < r.1.len() implies
        (#[trigger] r.1@[j]) < a.tv@.len() && r.0@[j] < a.nv@.len() &&
            a.tv@[r.1@[j] as int] == Ty::Var(a.nv@[r.0@[j] as int]) by {
        if j != i {
            let k = if j < i { j } else { j - 1 };
            assert(r.1@[j] == o.1@[k]);
            assert(r.0@[j] == o.0@[k]);
        }
    }
}
}
