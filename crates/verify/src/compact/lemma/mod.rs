//! Theorem-as-rule matching in the ordinary kernel's named term arena.
use crate::kernel::arena::*;
use holtrace_spec::compact::lemma::net;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

pub(crate) mod path;
mod trie_proof;
mod trie;
mod trie_cursor;
pub(crate) mod registry;
pub(crate) mod capture;
pub(crate) mod plan;
pub(crate) mod apply;
use crate::proof::lemma_typing as typing;
mod discharge;
mod arguments;
mod read;
pub(crate) mod run;

verus! {

pub(crate) open spec fn terms(a:&Arena, xs:Seq<u32>) -> Seq<Tm> {
    xs.map_values(|i:u32| a.mv@[i as int])
}

pub(crate) open spec fn valid_ids(a:&Arena, xs:Seq<u32>) -> bool {
    forall|i:int| 0 <= i < xs.len() ==> #[trigger] xs[i] < a.mv@.len()
}

pub(crate) struct Values { pub(crate) pairs: Vec<(u32,u32)> }

impl Values {
    pub(crate) fn new() -> (r:Values)
        ensures r.pairs@==seq![], forall|a:&Arena| #[trigger] r.valid(a) && r.view(a)==Map::<Tm,Tm>::empty()
    { Values { pairs:vec![] } }

    pub(crate) open spec fn valid(&self,a:&Arena) -> bool {
        forall|i:int| 0<=i<self.pairs.len() ==> {
            let p=#[trigger] self.pairs@[i];
            p.0<a.mv@.len() && p.1<a.mv@.len()
        }
    }

    pub(crate) open spec fn view(&self,a:&Arena) -> Map<Tm,Tm> { bindings(a.mv@,self.pairs@) }

    pub(crate) proof fn extend(&self,a:&Arena,b:&Arena)
        requires self.valid(a),b.ext(a)
        ensures self.valid(b),self.view(a)==self.view(b)
    {
        bindings_extend(a.mv@,b.mv@,self.pairs@);
    }

    pub(crate) fn get(&self,a:&Arena,v:u32) -> (r:Option<u32>)
        requires a.wf(),self.valid(a),v<a.mv@.len()
        ensures match r {
            Some(x) => x<a.mv@.len() && self.view(a).contains_key(a.mv@[v as int])
                && self.view(a)[a.mv@[v as int]] == a.mv@[x as int],
            None => !self.view(a).contains_key(a.mv@[v as int]),
        }
    {
        let mut i=self.pairs.len();
        assert(self.pairs@.take(i as int) =~= self.pairs@);
        while i>0
            invariant a.wf(), v<a.mv@.len(), i<=self.pairs.len(), self.valid(a),
                bindings(a.mv@,self.pairs@.take(i as int)).dom().contains(a.mv@[v as int])
                    == self.view(a).dom().contains(a.mv@[v as int]),
                bindings(a.mv@,self.pairs@.take(i as int)).contains_key(a.mv@[v as int]) ==>
                    bindings(a.mv@,self.pairs@.take(i as int))[a.mv@[v as int]] == self.view(a)[a.mv@[v as int]],
            decreases i
        {
            let (key,value)=self.pairs[i-1];
            proof {
                assert(self.pairs@.take(i as int).drop_last() =~= self.pairs@.take(i-1));
                assert(self.pairs@.take(i as int).last() == (key,value));
                a.inj(key as int,v as int);
            }
            if key==v{return Some(value);}
            i-=1;
        }
        None
    }

    pub(crate) fn insert(&mut self,a:&Arena,v:u32,x:u32)
        requires old(self).valid(a),v<a.mv@.len(),x<a.mv@.len()
        ensures final(self).valid(a), final(self).view(a)==old(self).view(a).insert(a.mv@[v as int],a.mv@[x as int])
    {
        self.pairs.push((v,x));
        assert(self.pairs@.drop_last() =~= old(self).pairs@);
    }
}

pub(crate) open spec fn bindings(mv:Seq<Tm>,xs:Seq<(u32,u32)>) -> Map<Tm,Tm>
    decreases xs.len()
{
    if xs.len()==0 {Map::empty()} else {
        let (v,x)=xs.last();
        bindings(mv,xs.drop_last()).insert(mv[v as int],mv[x as int])
    }
}

proof fn bindings_extend(old:Seq<Tm>,new:Seq<Tm>,xs:Seq<(u32,u32)>)
    requires old.is_prefix_of(new),
        forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).0<old.len() && xs[i].1<old.len()
    ensures bindings(old,xs)==bindings(new,xs)
    decreases xs.len()
{
    if xs.len()>0 {
        assert forall|i:int| 0<=i<xs.drop_last().len() implies
            (#[trigger] xs.drop_last()[i]).0<old.len() && xs.drop_last()[i].1<old.len() by {assert(xs[i]==xs.drop_last()[i]);}
        bindings_extend(old,new,xs.drop_last());
        assert(xs.last()==xs[xs.len()-1]);
    }
}

pub(crate) fn contains(a:&Arena,xs:&Vec<u32>,v:u32) -> (r:bool)
    requires a.wf(),valid_ids(a,xs@),v<a.mv@.len()
    ensures r==terms(a,xs@).contains(a.mv@[v as int])
{
    let mut i=0;
    while i<xs.len()
        invariant a.wf(), v<a.mv@.len(), i<=xs.len(),valid_ids(a,xs@),
            forall|j:int| 0<=j<i ==> (#[trigger] terms(a,xs@)[j]) != a.mv@[v as int],
        decreases xs.len()-i
    {
        proof {a.inj(xs@[i as int] as int,v as int);}
        if xs[i]==v { assert(terms(a,xs@)[i as int]==a.mv@[v as int]); return true;}
        i+=1;
    }
    false
}

/// Compare all pattern nodes, including repeated variables and binder names.
pub(crate) fn fits(a:&Arena,p:u32,t:u32,bound:&mut Vec<u32>,vs:&mut Values) -> (ok:bool)
    requires a.wf(),p<a.mv@.len(),t<a.mv@.len(),valid_ids(a,old(bound)@),old(vs).valid(a)
    ensures final(bound)@==old(bound)@,final(vs).valid(a),
        net::fits(a.mv@[p as int],a.mv@[t as int],terms(a,old(bound)@).to_set(),old(vs).view(a)) ==
            if ok {Some(final(vs).view(a))} else {None}
    decreases p
{
    proof {terms(a,bound@).to_set_ensures();}
    match (a.node(p),a.node(t)) {
        (TmNode::Var(_,y),_) if !contains(a,bound,p) => {
            let z=a.ty_of(t);
            proof { a.inj_ty(y as int,z as int); }
            if y!=z {return false;}
            if let Some(x)=vs.get(a,p) {
                proof {a.inj(x as int,t as int);}
                if x!=t {return false;}
            }
            vs.insert(a,p,t);
            true
        }
        (TmNode::Comb(f,x),TmNode::Comb(g,y)) => fits(a,f,g,bound,vs) && fits(a,x,y,bound,vs),
        (TmNode::Abs(v,b),TmNode::Abs(w,c)) => {
            proof {a.inj(v as int,w as int);}
            if v!=w {
                proof {a.inj(p as int,t as int);}
                return false;
            }
            bound.push(v);
            proof { pushed(a,old(bound)@,v); }
            let ok=fits(a,b,c,bound,vs);
            bound.pop();
            proof {assert(bound@ =~= old(bound)@);}
            ok
        }
        _ => {proof {a.inj(p as int,t as int);} p==t}
    }
}

pub(crate) proof fn pushed(a:&Arena,xs:Seq<u32>,v:u32)
    ensures terms(a,xs.push(v)) == terms(a,xs).push(a.mv@[v as int]),
        terms(a,xs.push(v)).to_set() == terms(a,xs).to_set().insert(a.mv@[v as int])
{
    assert(terms(a,xs.push(v)) =~= terms(a,xs).push(a.mv@[v as int]));
    Seq::lemma_push_to_set_commute(terms(a,xs),a.mv@[v as int]);
}

}

#[cfg(test)]
mod tests;
