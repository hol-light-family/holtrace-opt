//! Connect interned lookup keys to the newest key match in HOLTrace-c.
use super::{Entry, Keys};
use holtrace_spec::compact::goals::{self as model, Goal, Side};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn code(side: Side, term: u32) -> u64 {
    let tag = match side { Side::Left => 0int, Side::Right => 1, Side::Statement => 2 };
    (4294967296 * tag + term) as u64
}

proof fn code_inj(s1: Side, t1: u32, s2: Side, t2: u32)
    ensures (code(s1,t1) == code(s2,t2)) <==> (s1 == s2 && t1 == t2)
{
    match s1 { _ => { match s2 { _ => {} } } }
}

pub(crate) open spec fn describes(keys: Keys, terms: Seq<Tm>, c: Tm) -> bool {
    if is_eq(c) {
        exists|l: u32, r: u32|
            l < terms.len() && r < terms.len() && terms[l as int] == eq_l(c)
            && terms[r as int] == eq_r(c)
            && keys.first == code(Side::Left,l) && keys.second == Some(code(Side::Right,r))
    } else {
        exists|t: u32| t < terms.len() && terms[t as int] == c
            && keys.first == code(Side::Statement,t) && keys.second is None
    }
}

pub(crate) open spec fn shape(c: Tm) -> u16 {
    let t = if is_eq(c) { eq_l(c) } else { c };
    super::shapes::signature(crate::kernel::form_hash::form_hash(nameless(t)), is_eq(c))
}

pub(crate) proof fn shape_match(c: Tm, side: Side, t: Tm)
    requires side != Side::Right, model::matches_key(c,side,t,true),
    ensures shape(c) == super::shapes::signature(
        crate::kernel::form_hash::form_hash(nameless(t)),side is Left),
{
    match side { _ => {} }
}

pub(crate) open spec fn interpreted(rows: Seq<Entry>, terms: Seq<Tm>, ths: Seq<Thm>) -> bool {
    forall|i: int| 0<=i<rows.len() ==> {
        let row = #[trigger] rows[i];
        row.theorem < ths.len() && describes(row.keys, terms, ths[row.theorem as int].c)
            && row.shape == shape(ths[row.theorem as int].c)
    }
}

pub(crate) proof fn extend(rows: Seq<Entry>, terms: Seq<Tm>, more_terms: Seq<Tm>,
                          ths: Seq<Thm>, more_ths: Seq<Thm>)
    requires interpreted(rows,terms,ths), terms.is_prefix_of(more_terms),
        ths.is_prefix_of(more_ths)
    ensures interpreted(rows,more_terms,more_ths)
{
    assert forall|i: int| 0<=i<rows.len() implies {
        let row = #[trigger] rows[i];
        row.theorem < more_ths.len() && describes(row.keys, more_terms, more_ths[row.theorem as int].c)
            && row.shape == shape(more_ths[row.theorem as int].c)
    } by {
        let row = rows[i];
        let c = ths[row.theorem as int].c;
        assert(describes(row.keys,terms,c));
        if is_eq(c) {
            let (l,r) = choose|l:u32,r:u32| l < terms.len() && r < terms.len()
                && terms[l as int] == eq_l(c) && terms[r as int] == eq_r(c)
                && row.keys.first == code(Side::Left,l) && row.keys.second == Some(code(Side::Right,r));
            assert(more_terms[l as int] == terms[l as int] && more_terms[r as int] == terms[r as int]);
        } else {
            let t = choose|t:u32| t < terms.len() && terms[t as int] == c
                && row.keys.first == code(Side::Statement,t) && row.keys.second is None;
            assert(more_terms[t as int] == terms[t as int]);
        }
    }
}

pub(crate) open spec fn distinct(terms: Seq<Tm>) -> bool {
    forall|i:int,j:int| 0<=i<j<terms.len() ==> #[trigger] terms[i] != #[trigger] terms[j]
}

pub(crate) proof fn same_key(keys: Keys, terms: Seq<Tm>, c: Tm, s: Side, t: u32)
    requires t < terms.len(), describes(keys,terms,c), distinct(terms)
    ensures keys.contains(code(s,t)) == model::matches_key(c,s,terms[t as int],false)
{
    if is_eq(c) {
        let (l,r) = choose|l: u32,r: u32| l < terms.len() && r < terms.len()
            && terms[l as int] == eq_l(c) && terms[r as int] == eq_r(c)
            && keys.first == code(Side::Left,l) && keys.second == Some(code(Side::Right,r));
        code_inj(Side::Left,l,s,t);
        code_inj(Side::Right,r,s,t);
    } else {
        let u = choose|u:u32| u < terms.len() && terms[u as int] == c
            && keys.first == code(Side::Statement,u) && keys.second is None;
        code_inj(Side::Statement,u,s,t);
    }
}

pub(crate) open spec fn theorem_ids(rows: Seq<Entry>) -> Seq<nat> {
    rows.map_values(|x:Entry| x.theorem as nat)
}

pub(crate) proof fn candidate(rows: Seq<Entry>, terms: Seq<Tm>, ths: Seq<Thm>,
                            g: Goal, s: Side, t: u32)
    requires interpreted(rows, terms, ths), distinct(terms), t < terms.len(),
        model::key(g) == Some((s, terms[t as int], false))
    ensures {
        let found = super::matching(rows, code(s,t));
        model::candidate(ths, theorem_ids(rows), g) == if found.len() == 0 { None }
        else if model::agrees(g,ths[found.last() as int].c) { Some(found.last() as nat) }
        else { None }
    },
    decreases rows.len()
{
    let k = code(s,t);
    if rows.len() == 0 {
        reveal(Seq::filter);
        assert(theorem_ids(rows).len() == 0);
        assert(super::matching(rows,k).len() == 0);
    } else {
        let prior = rows.drop_last();
        let e = rows.last();
        assert(rows == prior.push(e));
        assert(e == rows[rows.len()-1]);
        assert(e.theorem < ths.len() && describes(e.keys,terms,ths[e.theorem as int].c));
        same_key(e.keys,terms,ths[e.theorem as int].c,s,t);
        assert(interpreted(prior,terms,ths)) by {
            assert forall|i:int| 0<=i<prior.len() implies {
                let row = #[trigger] prior[i];
                row.theorem < ths.len() && describes(row.keys,terms,ths[row.theorem as int].c)
            } by { assert(prior[i] == rows[i]); }
        }
        candidate(prior,terms,ths,g,s,t);
        assert(theorem_ids(rows).drop_last() =~= theorem_ids(prior));
        assert(theorem_ids(rows).last() == e.theorem as nat);
        prior.lemma_filter_push(e,|x:Entry| x.keys.contains(k));
        assert(super::matching(rows,k) =~= if e.keys.contains(k) {
            super::matching(prior,k).push(e.theorem)
        } else {
            super::matching(prior,k)
        });
    }
}

}
