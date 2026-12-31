//! Why a stale entry in the compact recall index is safe to consult.
use super::*;
use holtrace_spec::compact::goals::*;
use holtrace_spec::compact::machine::*;
use holtrace_spec::trace::syntax::*;

verus! {

type Rows = Seq<(u32,u32)>;

pub(crate) open spec fn latest(xs: Rows, matches: spec_fn(u32)->bool) -> Option<(u32,u32)>
    decreases xs.len()
{
    if xs.len() == 0 { None } else if matches(xs.last().1) { Some(xs.last()) }
    else { latest(xs.drop_last(),matches) }
}

/// A stale slot is allowed exactly when this key has no match in the window.
pub(crate) open spec fn indexed(xs: Rows, slot: u32, matches: spec_fn(u32)->bool) -> bool {
    match latest(xs,matches) { Some((s,_)) => slot==s, None=>true }
}

proof fn drop_oldest(xs: Rows, matches: spec_fn(u32)->bool)
    requires xs.len()>0
    ensures latest(xs.skip(1),matches) is Some ==> latest(xs.skip(1),matches)==latest(xs,matches)
    decreases xs.len()
{
    if xs.len()>1 {
        if !matches(xs.last().1) {
            assert(xs.skip(1).drop_last() =~= xs.drop_last().skip(1));
            drop_oldest(xs.drop_last(),matches);
        }
    }
}

/// Inserting a theorem updates every key that it matches. All other
/// keys can keep their slots, including the key of an evicted theorem.
pub(crate) proof fn update_index(xs: Rows, width: nat, inserted: (u32,u32),
    old_slot: u32, matches: spec_fn(u32)->bool)
    requires width>0, xs.len()<=width, indexed(xs,old_slot,matches)
    ensures ({
        let all = xs.push(inserted);
        let kept = if all.len()>width { all.skip(1) } else { all };
        indexed(kept,if matches(inserted.1){inserted.0}else{old_slot},matches)
    })
{
    let all = xs.push(inserted);
    assert(all.drop_last()==xs);
    if all.len()>width { drop_oldest(all,matches); }
}

proof fn latest_member(xs: Rows, matches: spec_fn(u32)->bool)
    ensures match latest(xs,matches) {
        Some(e)=>xs.contains(e) && matches(e.1),
        None=>forall|i:int| 0<=i<xs.len() ==> !matches(#[trigger] xs[i].1),
    }
    decreases xs.len()
{
    if xs.len()>0 {
        if !matches(xs.last().1) {
            latest_member(xs.drop_last(),matches);
            assert(xs==xs.drop_last().push(xs.last()));
        }
    }
}

/// Both directions of the relation between physical slots and the
/// chronological sequence. The sentinel is outside every valid window.
proof fn ring_slots(r: Recent)
    requires r.valid()
    ensures
        forall|i:int| 0<=i<r.rows().len() ==> r.lookup(#[trigger] r.rows()[i].0)==Some(r.rows()[i].1),
        forall|slot:u32| (#[trigger] r.lookup(slot)) is Some ==> r.rows().contains((slot,r.lookup(slot)->Some_0)),
        r.lookup(u32::MAX)==None
{
    let n = r.slots@.len() as int;
    let cut = r.next as int;
    assert forall|i:int| 0<=i<r.rows().len() implies r.lookup(#[trigger] r.rows()[i].0)==Some(r.rows()[i].1) by {
        let j = if i<n-cut { cut+i } else { i-(n-cut) };
        assert(r.rows()[i]==(j as u32,r.slots@[j]));
    }
    assert forall|slot:u32| (#[trigger] r.lookup(slot)) is Some implies r.rows().contains((slot,r.lookup(slot)->Some_0)) by {
        let h=r.lookup(slot)->Some_0;
        let i=slot as int;
        let j=if i>=cut { i-cut } else { n-cut+i };
        assert(r.rows()[j]==(slot,h));
    }
}

pub(crate) open spec fn has_key(ths:Seq<Thm>, g:Goal, h:nat)->bool {
    match key(g) {
        Some((s,t,form)) => h<ths.len() && matches_key(ths[h as int].c,s,t,form),
        None => false,
    }
}

proof fn abstract_candidate(xs:Rows,ths:Seq<Thm>,g:Goal,at:spec_fn(u32)->nat)
    ensures candidate(ths,xs.map_values(|e:(u32,u32)| at(e.1)),g)
        == match latest(xs,|i:u32| has_key(ths,g,at(i))) {
            Some((_,i)) if agrees(g,ths[at(i) as int].c) => Some(at(i)),
            _ => None,
        }
    decreases xs.len()
{
    if xs.len()>0 {
        assert(xs.map_values(|e:(u32,u32)| at(e.1)).drop_last()
            =~= xs.drop_last().map_values(|e:(u32,u32)| at(e.1)));
        abstract_candidate(xs.drop_last(),ths,g,at);
    }
}

proof fn agreement_implies_key(g:Goal, c:Tm)
    requires key(g) is Some, agrees(g,c)
    ensures ({let (s,t,form)=key(g)->Some_0; matches_key(c,s,t,form)})
{
    if g is Form {
        let t=g->Form_0;
        reveal_with_fuel(nameless,4);
        match c { Tm::Comb(f,_) => match *f {Tm::Comb(ff,_)=>{match *ff {_=>{}}},_=>{}}, _=>{} }
        match t { Tm::Comb(f,_) => match *f {Tm::Comb(ff,_)=>{match *ff {_=>{}}},_=>{}}, _=>{} }
    }
}

/// Under an arena interpretation, two index lookups followed by the
/// conclusion test give exactly the first key match in the formal window.
pub(crate) proof fn find_recent(r: Recent, index: Index, k:u32, ths:Seq<Thm>,g:Goal,at:spec_fn(u32)->nat)
    requires r.valid(), key(g) is Some,
        indexed(r.rows(),index.at(k),|i:u32| has_key(ths,g,at(i))),
        forall|i:int| 0<=i<r.rows().len() ==> at(#[trigger] r.rows()[i].1)<ths.len()
    ensures candidate(ths,r.entries().map_values(at),g)
        == match r.lookup(index.at(k)) {
            Some(i) if agrees(g,ths[at(i) as int].c) => Some(at(i)),
            _=>None,
        }
{
    let xs=r.rows();
    let fits=|i:u32| has_key(ths,g,at(i));
    assert(r.entries().map_values(at) =~= xs.map_values(|e:(u32,u32)| at(e.1)));
    abstract_candidate(xs,ths,g,at);
    ring_slots(r);
    latest_member(xs,fits);
    if let Some((slot,h)) = latest(xs,fits) {
        let j=choose|i:int| 0<=i<xs.len() && xs[i]==(slot,h);
        assert(r.lookup(xs[j].0)==Some(xs[j].1));
    } else if let Some(h) = r.lookup(index.at(k)) {
        let j=choose|i:int| 0<=i<xs.len() && xs[i]==(index.at(k),h);
        assert(!fits(xs[j].1));
        if agrees(g,ths[at(h) as int].c) { agreement_implies_key(g,ths[at(h) as int].c); }
    }
}

pub(crate) proof fn note_state(before: Recent, after: Recent, h:u32, s:State, at:spec_fn(u32)->nat)
    requires s.size==before.width(), s.recent==before.entries().map_values(at),
        after.entries()==({let xs=before.entries().push(h);if xs.len()>s.size{xs.skip(1)}else{xs}})
    ensures note(s,at(h)).recent==after.entries().map_values(at)
{
    assert(note(s,at(h)).recent =~= after.entries().map_values(at));
}

}
