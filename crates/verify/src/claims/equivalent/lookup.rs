use super::rows::*;
use crate::kernel::arena::*;
use vstd::prelude::*;
verus! {

// A name identifies a candidate row. Every candidate is compared in full.
fn by_name(rows: &Vec<Row>, names: usize) -> Vec<Option<usize>> {
    let mut hint = Vec::new();
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), hint.len() == 0 || hint.len() == names
        decreases rows.len() - i
    {
        if let Some(n) = rows[i].key() {
            if hint.is_empty() { hint.resize(names, None); }
            if (n as usize) < hint.len() { hint.set(n as usize, Some(i)); }
        }
        i += 1;
    }
    hint
}

fn contains(a: &Arena, rows: &Vec<Row>, hint: &Vec<Option<usize>>, x: &Row, slot: usize) -> (r: bool)
    requires a.wf(), valid(a, rows@), x.ok(a)
    ensures r == values(a, rows@).contains(x.value(a))
{
    if slot < rows.len() && same(a, x, &rows[slot]) {
        proof { assert(values(a, rows@)[slot as int] == x.value(a)); } return true;
    }
    if let Some(n) = x.key() {
        if (n as usize) < hint.len() {
            if let Some(j) = hint[n as usize] {
                if j < rows.len() && same(a, x, &rows[j]) {
                    proof { assert(values(a, rows@)[j as int] == x.value(a)); } return true;
                }
            }
        }
    }
    let mut i = 0;
    while i < rows.len()
        invariant a.wf(), valid(a, rows@), x.ok(a), i <= rows.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] values(a, rows@)[j] != x.value(a)
        decreases rows.len() - i
    {
        if same(a, x, &rows[i]) {
            proof { assert(values(a, rows@)[i as int] == x.value(a)); } return true;
        }
        i += 1;
    }
    false
}

fn included(a: &Arena, x: &Vec<Row>, y: &Vec<Row>) -> (r: bool)
    requires a.wf(), valid(a, x@), valid(a, y@)
    ensures r == values(a, x@).to_set().subset_of(values(a, y@).to_set())
{
    let hint = by_name(y, a.names.len());
    let mut i = 0;
    while i < x.len()
        invariant a.wf(), valid(a, x@), valid(a, y@), i <= x.len(),
            forall|j: int| 0 <= j < i ==> values(a, y@).contains(#[trigger] values(a, x@)[j])
        decreases x.len() - i
    {
        if !contains(a, y, &hint, &x[i], i) {
            proof {
                let v = x@[i as int].value(a);
                assert(values(a, x@)[i as int] == v);
                assert(values(a, x@).to_set().contains(v));
                assert(!values(a, y@).to_set().contains(v));
            }
            return false;
        }
        i += 1;
    }
    proof { assert forall|p: Observation| values(a, x@).to_set().contains(p) implies
            #[trigger] values(a, y@).to_set().contains(p) by {
        let i = choose|i: int| 0 <= i < values(a, x@).len() && values(a, x@)[i] == p;
        assert(values(a, y@).contains(values(a, x@)[i]));
    } }
    true
}

pub(super) fn ordered(a:&Arena,x:&Vec<Row>,y:&Vec<Row>)->(r:bool)
    requires a.wf(),valid(a,x@),valid(a,y@)
    ensures r==(values(a,x@)==values(a,y@))
{
    assert(values(a,x@).len()==x.len() && values(a,y@).len()==y.len());
    if x.len()!=y.len() {return false;}
    for i in 0..x.len()
        invariant a.wf(), valid(a,x@), valid(a,y@), x.len()==y.len(),
            forall|j:int| 0<=j<i ==> #[trigger] values(a,x@)[j]==values(a,y@)[j]
    {
        assert(values(a,x@)[i as int]==x@[i as int].value(a));
        assert(values(a,y@)[i as int]==y@[i as int].value(a));
        if !same(a,&x[i],&y[i]) {return false;}
    }
    assert(values(a,x@) =~= values(a,y@));
    true
}

pub(super) fn equal(a: &Arena, x: &Vec<Row>, y: &Vec<Row>) -> (r: bool)
    requires a.wf(), valid(a, x@), valid(a, y@)
    ensures r == (values(a, x@).to_set() == values(a, y@).to_set())
{
    let r = included(a, x, y) && included(a, y, x);
    proof { if r { assert(values(a, x@).to_set() =~= values(a, y@).to_set()); } }
    r
}
}
