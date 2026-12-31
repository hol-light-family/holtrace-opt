//! A depth-first search assigns each macro its finishing order. An edge
//! to an active body exhibits a cycle; a finished body already has a rank.
use super::input::*;
use holtrace_spec::compact::cursor;
use vstd::prelude::*;

verus! {

pub struct Macros { pub rows:Vec<Vec<WireSymbol>>, pub certified:bool }

impl Macros {
    pub open spec fn valid(&self)->bool { self.certified ==> cursor::acyclic(bodies(&self.rows)) }

    pub fn new()->(r:Self) ensures r.valid(), r.rows@==seq![] {
        Macros { rows: Vec::new(), certified:false }
    }
    pub fn define(&mut self,body:Vec<WireSymbol>)
        ensures final(self).valid(), final(self).rows@==old(self).rows@.push(body)
    {
        self.rows.push(body);
        self.certified=false;
    }

    pub fn check(&mut self)->(ok:bool)
        requires old(self).valid()
        ensures final(self).valid(), final(self).rows==old(self).rows,
            ok == cursor::acyclic(bodies(&final(self).rows))
    {
        if self.certified {return true;}
        let len=self.rows.len();
        let mut ranks:Vec<usize>=vec![0;len];
        let mut active:Vec<bool>=vec![false;len];
        let mut order=0usize;
        let ghost ms=bodies(&self.rows);
        let ghost witness=if cursor::acyclic(ms) {
            choose|w:Seq<nat>|w.len()==ms.len() && forall|a:nat,b:nat| #[trigger] cursor::calls(ms,a,b) ==> w[a as int]>w[b as int]
        }else{seq![]};
        proof {zeroes(ranks@); no_active(active@);}
        let mut body=0usize;
        while body<len
            invariant !self.certified,self.rows==old(self).rows, len==self.rows.len(),
                body<=len, ranks.len()==len, active.len()==len,ms==bodies(&self.rows),progresses(ms,ranks@,order),
                forall|j:int|0<=j<body ==> #[trigger] ranks@[j]>0,
                forall|j:int|0<=j<len ==> !#[trigger] active@[j],empty_count(active@,false)==len,
                cursor::acyclic(ms) ==> witness.len()==ms.len()
                    && forall|a:nat,b:nat| #[trigger] cursor::calls(ms,a,b) ==> witness[a as int]>witness[b as int]
            decreases len-body
        {
            let ghost before=ranks@;
            if !rank(&self.rows,body,&mut ranks,&mut active,&mut order,len,Ghost(witness)) {return false;}
            assert forall|j:int|0<=j<body+1 implies #[trigger] ranks@[j]>0 by{if j<body{assert(before[j]>0);}}
            body+=1;
        }
        proof{ranked(ms,ranks@,order);}
        self.certified=true;
        true
    }
}

spec fn empty_count<A>(xs:Seq<A>,value:A)->nat
    decreases xs.len()
{ if xs.len()==0 {0} else {empty_count(xs.drop_last(),value)+if xs.last()==value {1nat}else{0nat}} }

proof fn count_values<A>(xs:Seq<A>,value:A)
    ensures empty_count(xs,value)<=xs.len(),
        xs.contains(value) ==> empty_count(xs,value)>0,
        empty_count(xs,value)==0 ==> !xs.contains(value)
    decreases xs.len()
{
    if xs.len()>0{
        count_values(xs.drop_last(),value);
        if xs.contains(value){
            let i=choose|i:int|0<=i<xs.len() && xs[i]==value;
            if i<xs.len()-1{assert(xs.drop_last()[i]==value);}
        }
    }
}

proof fn count_set<A>(xs:Seq<A>,i:int,v:A,key:A)
    requires 0<=i<xs.len()
    ensures empty_count(xs.update(i,v),key)+(if xs[i]==key{1nat}else{0nat})
        ==empty_count(xs,key)+(if v==key{1nat}else{0nat})
    decreases xs.len()
{
    let b=xs.update(i,v);
    if i<xs.len()-1 {
        assert(b.drop_last() =~= xs.drop_last().update(i,v));
        count_set(xs.drop_last(),i,v,key);
    }else {assert(b.drop_last() =~= xs.drop_last());}
}

spec fn progresses(ms:cursor::Macros,r:Seq<usize>,order:usize)->bool {
    &&& r.len()==ms.len() && empty_count(r,0)+order==r.len()
    &&& forall|i:int|0<=i<r.len() ==> #[trigger] r[i]<=order
    &&& forall|i:nat,j:nat| #[trigger] cursor::calls(ms,i,j) && r[i as int]>0 ==> 0<r[j as int]<r[i as int]
}

proof fn zeroes(r:Seq<usize>)
    requires forall|j:int|0<=j<r.len() ==> #[trigger] r[j]==0
    ensures empty_count(r,0)==r.len()
    decreases r.len()
{ if r.len()>0{zeroes(r.drop_last());} }

proof fn no_active(a:Seq<bool>)
    requires forall|j:int|0<=j<a.len() ==> !#[trigger] a[j]
    ensures empty_count(a,false)==a.len()
    decreases a.len()
{if a.len()>0{no_active(a.drop_last());}}

proof fn ranked(ms:cursor::Macros,r:Seq<usize>,order:usize)
    requires progresses(ms,r,order),forall|i:int|0<=i<r.len() ==> #[trigger] r[i]>0
    ensures cursor::acyclic(ms)
{
    let rank=r.map_values(|n:usize| n as nat);
    assert forall|a:nat,b:nat| #[trigger] cursor::calls(ms,a,b) implies rank[a as int]>rank[b as int] by {}
    assert(exists|r:Seq<nat>| r.len()==ms.len() && forall|a:nat,b:nat| #[trigger] cursor::calls(ms,a,b) ==> r[a as int]>r[b as int]) by {
        assert(rank.len()==ms.len() && forall|a:nat,b:nat| #[trigger] cursor::calls(ms,a,b) ==> rank[a as int]>rank[b as int]);
    }
}

#[verifier::spinoff_prover]
fn rank(ms:&Vec<Vec<WireSymbol>>,body:usize,ranks:&mut Vec<usize>,active:&mut Vec<bool>,order:&mut usize,depth:usize,Ghost(witness):Ghost<Seq<nat>>)->(ok:bool)
    requires body<ms.len(),old(ranks).len()==ms.len(),old(active).len()==ms.len(),
        progresses(bodies(ms),old(ranks)@,*old(order)),
        depth==empty_count(old(active)@,false),
        cursor::acyclic(bodies(ms)) ==> witness.len()==ms.len() && (forall|a:nat,b:nat| #[trigger] cursor::calls(bodies(ms),a,b) ==> witness[a as int]>witness[b as int])
            && (forall|i:int|0<=i<ms.len() && #[trigger] old(active)@[i] ==> witness[body as int]<witness[i])
    ensures final(ranks).len()==ms.len(),final(active).len()==ms.len(),!ok ==> !cursor::acyclic(bodies(ms)),
        ok ==> final(active)@==old(active)@ && progresses(bodies(ms),final(ranks)@,*final(order)) && final(ranks)@[body as int]>0
            && forall|i:int|0<=i<ms.len() && #[trigger] old(ranks)@[i]>0 ==> final(ranks)@[i]==old(ranks)@[i]
    decreases depth
{
    if ranks[body]!=0 {return true;}
    if active[body] || depth==0 {
        proof {count_values(active@,false);if !active@[body as int]{assert(active@.contains(false));}}
        return false;
    }
    proof{count_set(active@,body as int,true,false);}
    active[body]=true;
    let ghost act=active@;
    let mut j=0usize;
    while j<ms[body].len()
        invariant body<ms.len(),j<=ms@[body as int].len(),depth>0,active@==act,act==old(active)@.update(body as int,true),empty_count(act,false)==depth-1,
            progresses(bodies(ms),ranks@,*order),ranks.len()==ms.len(),active.len()==ms.len(),
            forall|i:int| 0<=i<ms.len() && #[trigger] old(ranks)@[i]>0 ==> ranks@[i]==old(ranks)@[i],
            forall|i:int| 0<=i<j && (#[trigger] ms@[body as int]@[i]).op as u8==b'!' && ms@[body as int]@[i].number<ms.len() ==> ranks@[ms@[body as int]@[i].number as int]>0,
            cursor::acyclic(bodies(ms)) ==> witness.len()==ms.len() && (forall|a:nat,b:nat| #[trigger] cursor::calls(bodies(ms),a,b) ==> witness[a as int]>witness[b as int])
                && (forall|i:int|0<=i<ms.len() && #[trigger] old(active)@[i] ==> witness[body as int]<witness[i])
        decreases ms@[body as int].len()-j
    {
        let s=ms[body][j];
        let b=s.number as usize;
        if s.op.letter()==b'!' && b<ms.len() {
            proof {
                assert(bodies(ms)[body as int][j as int]==s.view());
                assert(cursor::calls(bodies(ms),body as nat,b as nat));
            }
            if !rank(ms,b,ranks,active,order,depth-1,Ghost(witness)){return false;}
        }
        j+=1;
    }
    if ranks[body]==0{
        proof{assert(ranks@.contains(0));count_values(ranks@,0);}
        if *order==usize::MAX{return false;}
        let ghost before=ranks@;
        proof{count_set(before,body as int,(*order+1) as usize,0);}
        *order+=1;
        ranks[body]=*order;
        assert forall|i:nat,z:nat| #[trigger] cursor::calls(bodies(ms),i,z) && ranks@[i as int]>0 implies 0<ranks@[z as int]<ranks@[i as int] by {
            if i==body {
                let ix=choose|ix:int|0<=ix<bodies(ms)[i as int].len() && #[trigger] bodies(ms)[i as int][ix]==holtrace_spec::compact::wire::Symbol{op:b'!',number:z};
                assert(ms@[body as int]@[ix].op as u8==b'!' && ms@[body as int]@[ix].number==z);
                assert(before[z as int]>0);
            }
        }
    }
    active[body]=false;
    assert(active@ =~= old(active)@);
    true
}

}
