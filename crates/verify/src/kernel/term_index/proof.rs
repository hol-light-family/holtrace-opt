use super::*;

verus! {

proof fn slots_cover(s: usize, p: int)
    requires s<8,0<=p<8,
    ensures exists|i:int| 0<=i<8 && #[trigger] slot(s,i)==p,
{
    let i=if p>=s {p-s} else {p+8-s};
    assert(0<=i<8 && slot(s,i)==p);
}

pub(super) proof fn stop(line:Line,ns:Seq<TmNode>,term:TmNode,h:u64,j:usize,all:bool)
    requires h==tm_hash(term),start(h)<8,j<=8,ns.len()<NONE,
        all ==> j==8,
        !all ==> j<8 && line@[slot(start(h),j as int)].0==NONE,
        forall|q:int| 0<=q<j ==> {
            let (id,k)=(#[trigger] line@[slot(start(h),q)]);
            id<ns.len() && id!=NONE && ns[id as int]!=term
        },
    ensures all ==> full(line),
        forall|id:u32| id<ns.len() && #[trigger] has_id(line,ns,id) ==> ns[id as int]!=term,
{
    reveal(has_id);
    if all {
        assert forall|p:int| 0<=p<8 implies (#[trigger] line@[p]).0!=NONE by {
            slots_cover(start(h),p);
            let q=choose|q:int| 0<=q<8 && #[trigger] slot(start(h),q)==p;
            assert(line@[slot(start(h),q)].0!=NONE);
        }
    }
    assert forall|id:u32| id<ns.len() && #[trigger] has_id(line,ns,id) implies ns[id as int]!=term by {
        if ns[id as int]==term {
            let q=choose|q:int| 0<=q<8 && (#[trigger] line@[slot(start(h),q)]).0==id
                && forall|k:int| 0<=k<q ==> (#[trigger] line@[slot(start(h),k)]).0!=NONE;
            if q<j {
                assert(line@[slot(start(h),q)].0!=NONE && ns[id as int]!=term);
            } else {
                assert(j<8 && !all);
                if q==j {
                    assert(line@[slot(start(h),j as int)].0==id);
                    assert(id==NONE);
                } else { assert(line@[slot(start(h),j as int)].0!=NONE); }
            }
        }
    }
}

pub(super) proof fn empty(ls:Seq<Line>,m:Map<u128,u32>,ns:Seq<TmNode>)
    requires ls.len()==0,m==Map::<u128,u32>::empty(),ns.len()==0,
    ensures local_valid(ls,ns),indexed(ls,m,ns),mapped(m,ns),
{ reveal(local_valid);reveal(indexed);reveal(mapped); }

pub(super) proof fn valid_line(ls:Seq<Line>,ns:Seq<TmNode>,i:int)
    requires local_valid(ls,ns),0<=i<ls.len(),
    ensures forall|j:int| 0<=j<8 && (#[trigger] ls[i]@[j]).0!=NONE ==> {
        let (id,k)=ls[i]@[j];
        id<ns.len() && k==prefix(tm_hash(ns[id as int]))
    },
{ reveal(local_valid); }

pub(super) proof fn covered_at(ls:Seq<Line>,m:Map<u128,u32>,ns:Seq<TmNode>,id:u32)
    requires indexed(ls,m,ns),id<ns.len(),
    ensures covered(ls,m,ns,id),
{ reveal(indexed); }

proof fn key_inj(n:TmNode,t:TmNode)
    requires key(n)==key(t),
    ensures n==t,
{
    let (tag,a,b)=match n {
        TmNode::Var(a,b)=>(0u32,a,b),TmNode::Const(a,b)=>(1u32,a,b),
        TmNode::Comb(a,b)=>(2u32,a,b),TmNode::Abs(a,b)=>(3u32,a,b),
    };
    let (tag2,a2,b2)=match t {
        TmNode::Var(a,b)=>(0u32,a,b),TmNode::Const(a,b)=>(1u32,a,b),
        TmNode::Comb(a,b)=>(2u32,a,b),TmNode::Abs(a,b)=>(3u32,a,b),
    };
    let x=key(n);
    let y=key(t);
    assert(tag==tag2 && a==a2 && b==b2) by (bit_vector)
        requires x==((tag as u128)<<64)|((a as u128)<<32)|b as u128,
            y==((tag2 as u128)<<64)|((a2 as u128)<<32)|b2 as u128,x==y;
    match n { _ => { match t { _ => {} } } }
}

pub(super) proof fn map_hit(m:Map<u128,u32>,ns:Seq<TmNode>,term:TmNode,id:u32)
    requires mapped(m,ns),m.contains_pair(key(term),id),
    ensures id<ns.len(),ns[id as int]==term,
{
    reveal(mapped);
    key_inj(ns[id as int],term);
}

pub(super) proof fn resized(ls:Seq<Line>,next:Seq<Line>,m:Map<u128,u32>,ns:Seq<TmNode>)
    requires ls.is_prefix_of(next), local_valid(ls,ns),indexed(ls,m,ns),
        forall|j:int| ls.len()<=j<next.len() ==> #[trigger] next[j]==EMPTY_LINE,
    ensures local_valid(next,ns),indexed(next,m,ns),
{
    reveal(local_valid); reveal(indexed);
    assert forall|i:int,j:int| 0<=i<next.len() && 0<=j<8 && (#[trigger] next[i]@[j]).0!=NONE implies {
        let (id,k)=next[i]@[j];
        id<ns.len() && k==prefix(tm_hash(ns[id as int])) && line_for(ns[id as int],tm_hash(ns[id as int]))==Some(i as usize)
    } by {
        if i<ls.len() { assert(next[i]==ls[i]); }
        else { assert(next[i]@[j]==EMPTY); }
    }
    assert forall|id:u32| id<ns.len() implies #[trigger] covered(next,m,ns,id) by {
        assert(covered(ls,m,ns,id));
    }
}

proof fn kept_slots(before:Line,after:Line,p:int,value:Slot)
    requires 0<=p<8,before@[p].0==NONE,value.0!=NONE,after@==before@.update(p,value),
    ensures forall|j:int| 0<=j<8 && (#[trigger] before@[j]).0!=NONE ==> after@[j]==before@[j],
        full(before) ==> full(after),
{
    assert forall|j:int| 0<=j<8 && (#[trigger] before@[j]).0!=NONE implies after@[j]==before@[j] by {
        assert(j!=p);
    }
}

proof fn keep_line(before:Line,after:Line,ns:Seq<TmNode>,t:TmNode,id:u32,p:int)
    requires id<ns.len()<NONE,0<=p<8,before@[p].0==NONE,
        after@ == before@.update(p,(ns.len() as u32,prefix(tm_hash(t)))),
        has_id(before,ns,id),
    ensures has_id(after,ns.push(t),id),
{
    reveal(has_id);
    let h=tm_hash(ns[id as int]);
    let s=start(h);
    assert(s<8) by (bit_vector) requires s==(h as usize)&7;
    let j=choose|j:int| 0<=j<8 && (#[trigger] before@[slot(s,j)]).0==id
        && forall|k:int| 0<=k<j ==> (#[trigger] before@[slot(s,k)]).0!=NONE;
    kept_slots(before,after,p,(ns.len() as u32,prefix(tm_hash(t))));
    assert(after@[slot(s,j)].0==id);
    assert forall|k:int| 0<=k<j implies (#[trigger] after@[slot(s,k)]).0!=NONE by {
        assert(before@[slot(s,k)].0!=NONE);
    }
    let next=ns.push(t);
    assert(next[id as int]==ns[id as int] && start(tm_hash(next[id as int]))==s);
    assert(has_id(after,next,id));
}

pub(super) proof fn installed(before:Seq<Line>,after:Seq<Line>,m:Map<u128,u32>,ns:Seq<TmNode>,
    t:TmNode,i:usize,p:usize,id:u32)
    requires local_valid(before,ns),indexed(before,m,ns),mapped(m,ns),
        id==ns.len(),id<NONE,0<=p<8,i<before.len(),line_for(t,tm_hash(t))==Some(i),
        before[i as int]@[p as int].0==NONE,after.len()==before.len(),
        forall|j:int| 0<=j<before.len() && j!=i ==> #[trigger] after[j]==before[j],
        after[i as int]@ == before[i as int]@.update(p as int,(id,prefix(tm_hash(t)))),
        exists|j:int| 0<=j<8 && slot(start(tm_hash(t)),j)==p &&
            forall|k:int| 0<=k<j ==> (#[trigger] before[i as int]@[slot(start(tm_hash(t)),k)]).0!=NONE,
    ensures local_valid(after,ns.push(t)),indexed(after,m,ns.push(t)),mapped(m,ns.push(t)),
{
    reveal(local_valid);reveal(indexed);reveal(mapped);
    let next=ns.push(t);
    assert forall|x:int,y:int| 0<=x<after.len() && 0<=y<8 && (#[trigger] after[x]@[y]).0!=NONE implies {
        let (k,ph)=after[x]@[y];
        k<next.len() && ph==prefix(tm_hash(next[k as int])) && line_for(next[k as int],tm_hash(next[k as int]))==Some(x as usize)
    } by {
        if x==i && y==p {
            assert((after[x]@[y]).0==id && next[id as int]==t);
        } else { assert(after[x]@[y]==before[x]@[y]); }
    }
    assert forall|k:u32| k<next.len() implies #[trigger] covered(after,m,next,k) by {
        if k<ns.len() {
            assert(covered(before,m,ns,k));
            match line_for(ns[k as int],tm_hash(ns[k as int])) {
                Some(line)=>{
                    if line==i {
                        if has_id(before[i as int],ns,k) {
                            keep_line(before[i as int],after[i as int],ns,t,k,p as int);
                        } else {
                            kept_slots(before[i as int],after[i as int],p as int,(id,prefix(tm_hash(t))));
                        }
                    }
                    else {
                        assert(after[line as int]==before[line as int]);
                        reveal(has_id);
                        assert(has_id(after[line as int],next,k)==has_id(before[line as int],ns,k));
                    }
                }
                None=>{},
            }
        } else {
            reveal(has_id);
            let s=start(tm_hash(t));
            let j=choose|j:int| 0<=j<8 && slot(s,j)==p &&
                forall|k:int| 0<=k<j ==> (#[trigger] before[i as int]@[slot(s,k)]).0!=NONE;
            assert(after[i as int]@[slot(s,j)].0==id);
            assert forall|k:int| 0<=k<j implies (#[trigger] after[i as int]@[slot(s,k)]).0!=NONE by {
                assert(before[i as int]@[slot(s,k)].0!=NONE);
            }
            assert(has_id(after[i as int],next,id));
        }
    }
}

pub(super) proof fn inserted(ls:Seq<Line>,m:Map<u128,u32>,next:Map<u128,u32>,ns:Seq<TmNode>,t:TmNode,id:u32)
    requires local_valid(ls,ns),indexed(ls,m,ns),mapped(m,ns),id==ns.len(),id<NONE,
        !ns.contains(t),next==m.insert(key(t),id),
        line_for(t,tm_hash(t)) matches Some(i) ==> i<ls.len() && full(ls[i as int]),
    ensures local_valid(ls,ns.push(t)),indexed(ls,next,ns.push(t)),mapped(next,ns.push(t)),
{
    reveal(local_valid);reveal(indexed);reveal(mapped);reveal(has_id);
    let more=ns.push(t);
    assert forall|k:u32| k<more.len() implies #[trigger] covered(ls,next,more,k) by {
        if k<ns.len() {
            assert(covered(ls,m,ns,k));
            let n=ns[k as int];
            if m.contains_pair(key(n),k) {
                assert(n!=t);
                if key(n)==key(t) { key_inj(n,t); }
                assert(next.contains_pair(key(n),k));
            }
            if let Some(i)=line_for(n,tm_hash(n)) {
                assert(has_id(ls[i as int],more,k)==has_id(ls[i as int],ns,k));
            }
        }
    }
}

}
