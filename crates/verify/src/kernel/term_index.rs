//! Intern applications and abstractions near the larger operand ID. A
//! line has eight slots. A separate map holds terms whose line is full
//! and terms without operands.
#![allow(unexpected_cfgs)]
use super::arena::{Arena, TmNode};
#[cfg(verus_keep_ghost)]
use super::arena::tm_hash;
use super::index::NONE;
use std::collections::HashMap;
use vstd::prelude::*;

mod proof;
#[cfg(verus_keep_ghost)]
use proof::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

type Slot = (u32,u32);
type Line = [Slot;8];
const EMPTY: Slot = (NONE, 0);
const EMPTY_LINE: Line = [EMPTY, EMPTY, EMPTY, EMPTY, EMPTY, EMPTY, EMPTY, EMPTY];

#[derive(Clone,Copy)]
enum Probe {
    Found(u32),
    Open(usize),
    Full,
}

pub struct TermIndex {
    local: Vec<Line>,
    overflow: HashMap<u128,u32>,
    used: u32,
    nodes: Ghost<Seq<TmNode>>,
}

spec fn line_for(n: TmNode, h: u64) -> Option<usize> {
    match n {
        TmNode::Comb(a,b) | TmNode::Abs(a,b) => {
            let larger = if a>b { a } else { b };
            Some(((larger as usize >> 2) + ((h as usize >> 3) & 7)) as usize)
        }
        _ => None,
    }
}

#[inline]
fn local_line(n: TmNode, h: u64) -> (out:Option<usize>)
    ensures out == line_for(n,h), out matches Some(i) ==> i < 0x4000_0007,
{
    match n {
        TmNode::Comb(a,b) | TmNode::Abs(a,b) => {
            let larger = if a>b { a } else { b };
            let near = larger as usize >> 2;
            let shift = (h as usize >> 3) & 7;
            proof {
                assert(near < 0x4000_0000) by (bit_vector) requires near == larger as usize >> 2;
                assert(shift < 8) by (bit_vector) requires shift == (h as usize >> 3) & 7;
            }
            Some(near+shift)
        }
        _ => None,
    }
}

spec fn prefix(h: u64) -> u32 { (h>>32) as u32 }
spec fn start(h: u64) -> usize { (h as usize) & 7 }
spec fn slot(s: usize, j: int) -> int { if s+j < 8 { s+j } else { s+j-8 } }

#[inline]
fn at(s:usize,j:usize) -> (r:usize)
    requires s<8,j<8,
    ensures r<8,r==slot(s,j as int),
{
    let k=s+j;
    let r=k&7;
    proof {
        if k<8 { assert(r==k) by (bit_vector) requires k<8,r==k&7; }
        else { assert(r==k-8) by (bit_vector) requires 8<=k<16,r==k&7; }
    }
    r
}

spec fn key(n: TmNode) -> u128 {
    let (tag,a,b) = match n {
        TmNode::Var(a,b) => (0u32,a,b),
        TmNode::Const(a,b) => (1u32,a,b),
        TmNode::Comb(a,b) => (2u32,a,b),
        TmNode::Abs(a,b) => (3u32,a,b),
    };
    ((tag as u128)<<64) | ((a as u128)<<32) | b as u128
}

#[inline]
fn map_key(n: TmNode) -> (out:u128)
    ensures out==key(n),
{
    let (tag,a,b) = match n {
        TmNode::Var(a,b) => (0u32,a,b),
        TmNode::Const(a,b) => (1u32,a,b),
        TmNode::Comb(a,b) => (2u32,a,b),
        TmNode::Abs(a,b) => (3u32,a,b),
    };
    ((tag as u128)<<64) | ((a as u128)<<32) | b as u128
}

#[verifier::opaque]
spec fn has_id(line: Line, ns: Seq<TmNode>, id: u32) -> bool {
    exists|j:int| 0<=j<8 && (#[trigger] line@[slot(start(tm_hash(ns[id as int])),j)]).0==id
        && forall|k:int| 0<=k<j ==> (#[trigger] line@[slot(start(tm_hash(ns[id as int])),k)]).0!=NONE
}

spec fn full(line: Line) -> bool {
    forall|k:int| 0<=k<8 ==> (#[trigger] line@[k]).0 != NONE
}

#[verifier::opaque]
spec fn local_valid(ls: Seq<Line>, ns: Seq<TmNode>) -> bool {
    forall|i:int,j:int| 0<=i<ls.len() && 0<=j<8 && (#[trigger] ls[i]@[j]).0!=NONE ==> {
        let (id,k)=ls[i]@[j];
        id<ns.len() && k==prefix(tm_hash(ns[id as int])) && line_for(ns[id as int],tm_hash(ns[id as int]))==Some(i as usize)
    }
}

spec fn covered(ls: Seq<Line>, m: Map<u128,u32>, ns: Seq<TmNode>, id: u32) -> bool {
    let n=ns[id as int];
    let h=tm_hash(n);
    match line_for(n,h) {
        Some(i) => i<ls.len() && (has_id(ls[i as int],ns,id) ||
            full(ls[i as int]) && m.contains_pair(key(n),id)),
        None => m.contains_pair(key(n),id),
    }
}

#[verifier::opaque]
spec fn indexed(ls: Seq<Line>, m: Map<u128,u32>, ns: Seq<TmNode>) -> bool {
    forall|id:u32| id<ns.len() ==> #[trigger] covered(ls,m,ns,id)
}

#[verifier::opaque]
spec fn mapped(m:Map<u128,u32>,ns:Seq<TmNode>) -> bool {
    forall|k:u128| #[trigger] m.contains_key(k) ==> m[k]<ns.len() && key(ns[m[k] as int])==k
}

#[inline]
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn probe(line:&Line,h:u64,nodes:&Vec<TmNode>,term:TmNode) -> (out:Probe)
    requires h==tm_hash(term),nodes.len()<NONE,
        forall|j:int| 0<=j<8 && (#[trigger] line@[j]).0!=NONE ==> {
            let (id,k)=line@[j];
            id<nodes.len() && k==prefix(tm_hash(nodes@[id as int]))
        },
    ensures match out {
        Probe::Found(id) => id<nodes.len() && nodes@[id as int]==term,
        Probe::Open(p) => p<8 && line@[p as int].0==NONE &&
            (exists|j:int| 0<=j<8 && slot(start(h),j)==p &&
                forall|k:int| 0<=k<j ==> (#[trigger] line@[slot(start(h),k)]).0!=NONE) &&
            forall|id:u32| id<nodes.len() && #[trigger] has_id(*line,nodes@,id) ==> nodes@[id as int]!=term,
        Probe::Full => full(*line) &&
            forall|id:u32| id<nodes.len() && #[trigger] has_id(*line,nodes@,id) ==> nodes@[id as int]!=term,
    }
{
    let s=(h as usize)&7;
    let k=(h>>32) as u32;
    proof { assert(s<8) by (bit_vector) requires s==(h as usize)&7; }
    let mut j=0usize;
    while j<8
        invariant s==start(h),s<8,k==prefix(h),j<=8,h==tm_hash(term),
            forall|p:int| 0<=p<8 && (#[trigger] line@[p]).0!=NONE ==> {
                let (id,k)=line@[p];
                id<nodes.len() && k==prefix(tm_hash(nodes@[id as int]))
            },
            forall|q:int| 0<=q<j ==> {
                let (id,k)=(#[trigger] line@[slot(s,q)]);
                id<nodes.len() && id!=NONE && nodes@[id as int]!=term
            },
        decreases 8-j
    {
        let p=at(s,j);
        let (id,ph)=line[p];
        assert(p==slot(s,j as int));
        if id==NONE {
            proof { stop(*line,nodes@,term,h,j,false); }
            return Probe::Open(p);
        }
        if ph==k {
            if Arena::eq_tm(nodes[id as usize],term) { return Probe::Found(id); }
        } else { assert(nodes@[id as int]!=term); }
        assert(line@[slot(s,j as int)].0==id && id!=NONE && nodes@[id as int]!=term);
        j+=1;
    }
    proof { stop(*line,nodes@,term,h,j,true); }
    Probe::Full
}

impl TermIndex {
    pub closed spec fn terms(&self)->Seq<TmNode> { self.nodes@ }
    pub closed spec fn wf(&self)->bool {
        &&& self.used==self.nodes@.len() && self.used<NONE
        &&& self.local.len()<=0x8000_0010usize
        &&& vstd::std_specs::hash::hash_map_wf(&self.overflow)
        &&& local_valid(self.local@,self.nodes@)
        &&& indexed(self.local@,self.overflow@,self.nodes@)
        &&& mapped(self.overflow@,self.nodes@)
    }

    pub(super) fn new()->(r:Self)
        ensures r.wf(),r.terms()==Seq::<TmNode>::empty(),
    {
        let r=Self { local:Vec::new(),overflow:HashMap::new(),used:0,nodes:Ghost(Seq::empty()) };
        proof { empty(r.local@,r.overflow@,r.nodes@); }
        r
    }

    #[inline]
    pub(super) fn find(&self,h:u64,nodes:&Vec<TmNode>,term:TmNode)->(r:Option<u32>)
        requires self.wf(),nodes@==self.terms(),h==tm_hash(term),
        ensures match r {
            Some(id)=>id<nodes.len() && nodes@[id as int]==term,
            None=>!nodes@.contains(term),
        },
    {
        let mut line_full=false;
        let line=local_line(term,h);
        if let Some(i)=line {
            if i<self.local.len() {
                proof { valid_line(self.local@,nodes@,i as int); }
                match probe(&self.local[i],h,nodes,term) {
                    Probe::Found(id)=>return Some(id),
                    Probe::Open(_)=>{},
                    Probe::Full=>line_full=true,
                }
            }
        }
        let r=if line.is_none() || line_full { self.overflow.get(&map_key(term)).copied() } else { None };
        proof {
            if let Some(id)=r {
                map_hit(self.overflow@,nodes@,term,id);
            } else if nodes@.contains(term) {
                let i=choose|i:int| 0<=i<nodes.len() && nodes@[i]==term;
                assert(i<NONE);
                covered_at(self.local@,self.overflow@,nodes@,i as u32);
                assert(false);
            }
        }
        r
    }

    fn grow(&mut self,i:usize)
        requires old(self).wf(),old(self).local.len()<=i<0x4000_0007,
        ensures final(self).wf(),final(self).terms()==old(self).terms(),
            final(self).used==old(self).used,final(self).overflow==old(self).overflow,
            old(self).local@.is_prefix_of(final(self).local@),
            i<final(self).local.len(),
    {
        let len=self.local.len();
        let twice=len*2;
        let cap=if twice>i { twice } else { i+1 };
        while self.local.len()<cap
            invariant len<=self.local.len()<=cap,
                old(self).local@.is_prefix_of(self.local@),
                forall|j:int| len<=j<self.local.len() ==> #[trigger] self.local@[j]==EMPTY_LINE,
            decreases cap-self.local.len(),
        {
            self.local.push(EMPTY_LINE);
        }
        proof {
            assert(old(self).local@.is_prefix_of(self.local@));
            resized(old(self).local@,self.local@,self.overflow@,self.nodes@);
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn push(&mut self,h:u64,nodes:&Vec<TmNode>,term:TmNode)
        requires old(self).wf(),nodes@==old(self).terms(),h==tm_hash(term),
            !nodes@.contains(term),nodes.len()+1<NONE,
        ensures final(self).wf(),final(self).terms()==old(self).terms().push(term),
    {
        let id=self.used;
        let ghost ns=nodes@.push(term);
        if let Some(i)=local_line(term,h) {
            if i>=self.local.len() { self.grow(i); }
            proof { valid_line(self.local@,nodes@,i as int); }
            match probe(&self.local[i],h,nodes,term) {
                Probe::Found(_)=>unreachable!(),
                Probe::Open(p)=>{
                    let ghost before=self.local@;
                    self.local[i][p]=(id,(h>>32) as u32);
                    proof { installed(before,self.local@,self.overflow@,nodes@,term,i,p,id); }
                    self.nodes=Ghost(ns);
                    self.used+=1;
                    return;
                }
                Probe::Full=>{},
            }
        }
        let ghost before=self.overflow@;
        self.overflow.insert(map_key(term),id);
        proof { inserted(self.local@,before,self.overflow@,nodes@,term,id); }
        self.nodes=Ghost(ns);
        self.used+=1;
    }
}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_line_uses_overflow() {
        let mut index = TermIndex::new();
        let mut nodes = Vec::new();
        let mut terms_on_line = 0;
        let mut fallback = 0;
        let same_line = 25;
        // Fill one line with distinct nodes and force later inserts into the map.
        for a in 0..1024 {
            let term = TmNode::Comb(a, 100);
            let hash = Arena::hash_tm(&term);
            if local_line(term, hash) != Some(same_line) {
                continue;
            }
            let id = nodes.len() as u32;
            assert!(index.find(hash, &nodes, term).is_none());
            index.push(hash, &nodes, term);
            nodes.push(term);
            terms_on_line += 1;
            if index.overflow.get(&map_key(term)) == Some(&id) {
                fallback += 1;
            }
        }
        assert!(terms_on_line > 8);
        assert_eq!(fallback, terms_on_line - 8);
        for (id, node) in nodes.iter().enumerate() {
            assert_eq!(index.find(Arena::hash_tm(node), &nodes, *node), Some(id as u32));
        }
    }
}
