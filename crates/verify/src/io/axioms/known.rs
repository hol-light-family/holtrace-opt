//! Compare per-axiom sets in the arena shared by the input and output files.
use super::walk::*;
use crate::kernel::{arena::*,replay::*};
use holtrace_spec::trace::{axioms::*,state::St,syntax::Tm};
use std::collections::HashSet;
use vstd::prelude::*;

verus! {

struct Ground { root:u32, conclusions:HashSet<u32>, ids:Vec<u32> }

impl Ground {
    spec fn valid(&self,a:&Arena)->bool {
        &&& self.root<a.mv@.len() && self.conclusions@==self.ids@.to_set()
        &&& vstd::std_specs::hash::hash_set_wf(&self.conclusions)
        &&& forall|n:u32| #[trigger] self.conclusions@.contains(n) ==> n<a.mv@.len()
    }

    spec fn represents(&self,a:&Arena,s:St,t:Tm)->bool {
        &&& self.valid(a)
        &&& a.mv@[self.root as int]==t
        &&& forall|c:Tm| #[trigger] uses_definition(s,t,c) == (exists|n:u32| #[trigger] self.conclusions@.contains(n) && a.mv@[n as int]==c)
    }

    proof fn extend(&self,a:&Arena,b:&Arena,s:St,t:Tm)
        requires a.ext(b),self.represents(b,s,t)
        ensures self.represents(a,s,t)
    {
        assert forall|c:Tm| #[trigger] uses_definition(s,t,c) == (exists|n:u32| #[trigger] self.conclusions@.contains(n) && a.mv@[n as int]==c) by {
            if uses_definition(s,t,c) {
                let n=choose|n:u32| #[trigger] self.conclusions@.contains(n) && b.mv@[n as int]==c;
                assert(a.mv@[n as int]==b.mv@[n as int]);
            } else if exists|n:u32| #[trigger] self.conclusions@.contains(n) && a.mv@[n as int]==c {
                let n=choose|n:u32| #[trigger] self.conclusions@.contains(n) && a.mv@[n as int]==c;
                assert(a.mv@[n as int]==b.mv@[n as int]);
            }
        }
    }

    fn read(a:&Arena,tab:&Tab,ax:u32)->(r:Self)
        requires a.wf(),tab.tables(a),ax<a.mv@.len()
        ensures r.root==ax,r.represents(a,tab.st@,a.mv@[ax as int])
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms;
        let ids=ground(a,tab,ax);
        let mut seen=HashSet::<u32>::new();
        let mut i=0usize;
        while i<ids.len()
            invariant i<=ids.len(),vstd::std_specs::hash::hash_set_wf(&seen),seen@==ids@.take(i as int).to_set()
            decreases ids.len()-i
        {
            seen.insert(ids[i]);
            assert(ids@.take(i+1) =~= ids@.take(i as int).push(ids@[i as int]));
            assert(ids@.take(i+1).to_set() =~= ids@.take(i as int).to_set().insert(ids@[i as int])) by {
                assert forall|n:u32| ids@.take(i+1).contains(n)==(ids@.take(i as int).contains(n)||ids@[i as int]==n) by {
                    super::graph::member_push(ids@.take(i as int),ids@[i as int],n);
                }
            }
            i+=1;
        }
        assert(ids@.take(i as int) =~= ids@);
        assert forall|c:Tm| #[trigger] uses_definition(tab.st@,a.mv@[ax as int],c) == (exists|n:u32| #[trigger] seen@.contains(n) && a.mv@[n as int]==c) by {
            let ts=terms(a,ids@);
            if ts.contains(c) {
                let j=choose|j:int|0<=j<ids.len() && #[trigger] ts[j]==c;
                assert(seen@.contains(ids@[j]));
            } else if exists|n:u32| #[trigger] seen@.contains(n) && a.mv@[n as int]==c {
                let n=choose|n:u32| #[trigger] seen@.contains(n) && a.mv@[n as int]==c;
                let j=choose|j:int|0<=j<ids.len() && #[trigger] ids@[j]==n;
                assert(ts[j]==c);
            }
        }
        assert forall|n:u32| #[trigger] seen@.contains(n) implies n<a.mv@.len() by {
            let j=choose|j:int|0<=j<ids.len() && #[trigger] ids@[j]==n;
            assert(ids@[j]<a.mv@.len());
        }
        Ground{root:ax,conclusions:seen,ids}
    }

    fn included(&self,other:&Self)->(r:bool)
        requires self.conclusions@==self.ids@.to_set(), vstd::std_specs::hash::hash_set_wf(&other.conclusions)
        ensures r==self.conclusions@.subset_of(other.conclusions@)
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms;
        broadcast use vstd::std_specs::borrow::group_borrow_axioms;
        let mut i=0usize;
        while i<self.ids.len()
            invariant i<=self.ids.len(),self.conclusions@==self.ids@.to_set(),vstd::std_specs::hash::hash_set_wf(&other.conclusions),
                forall|j:int| 0<=j<i ==> other.conclusions@.contains(#[trigger] self.ids@[j])
            decreases self.ids.len()-i
        {if !other.conclusions.contains(&self.ids[i]) {return false;}i+=1;}
        assert forall|n:u32| #[trigger] self.conclusions@.contains(n) implies other.conclusions@.contains(n) by {
            let j=choose|j:int|0<=j<self.ids.len() && #[trigger] self.ids@[j]==n;assert(other.conclusions@.contains(self.ids@[j]));
        }
        true
    }
    fn equal(&self,other:&Self)->(r:bool)
        requires self.conclusions@==self.ids@.to_set(),other.conclusions@==other.ids@.to_set(),
            vstd::std_specs::hash::hash_set_wf(&self.conclusions),vstd::std_specs::hash::hash_set_wf(&other.conclusions)
        ensures r == (self.root==other.root && self.conclusions@==other.conclusions@)
    {
        let yes=self.root==other.root && self.included(other) && other.included(self);
        if yes {assert(self.conclusions@ =~= other.conclusions@);}
        yes
    }

    proof fn equal_in(&self,other:&Self,a:&Arena,s:St,old:St,t:Tm,u:Tm)
        requires a.wf(),self.represents(a,s,t),other.represents(a,old,u)
        ensures (self.root==other.root && self.conclusions@==other.conclusions@) == (t==u && same_ground(s,old,t))
    {
        a.inj(self.root as int,other.root as int);
        if t==u && same_ground(s,old,t) {
            assert(self.conclusions@ =~= other.conclusions@) by {
                assert forall|n:u32| self.conclusions@.contains(n) == #[trigger] other.conclusions@.contains(n) by {
                    if self.conclusions@.contains(n) {
                        assert(uses_definition(s,t,a.mv@[n as int]));assert(uses_definition(old,u,a.mv@[n as int]));
                        let k=choose|k:u32| #[trigger] other.conclusions@.contains(k) && a.mv@[k as int]==a.mv@[n as int];
                        a.inj(k as int,n as int);
                    } else if other.conclusions@.contains(n){
                        assert(uses_definition(old,u,a.mv@[n as int]));assert(uses_definition(s,t,a.mv@[n as int]));
                        let k=choose|k:u32| #[trigger] self.conclusions@.contains(k) && a.mv@[k as int]==a.mv@[n as int];
                        a.inj(k as int,n as int);
                    }
                }
            }
        }
    }
}

struct Input { rows:Vec<Ground>, state:Ghost<St> }
impl Input {
    spec fn valid(&self,a:&Arena)->bool {
        self.rows.len()==self.state@.axioms.len() && forall|i:int|0<=i<self.rows.len() ==> (#[trigger] self.rows@[i]).represents(a,self.state@,self.state@.axioms[i])
    }

    fn read(a:&Arena,tab:&Tab)->(r:Self)
        requires a.wf(),tab.tables(a)
        ensures r.valid(a),r.state@==tab.st@
    {
        let mut rows=Vec::new();
        let mut i=0usize;
        while i<tab.ax.len()
            invariant i<=tab.ax.len(),rows.len()==i,a.wf(),tab.tables(a),
                forall|h:int|0<=h<i ==> (#[trigger] rows@[h]).represents(a,tab.st@,tab.st@.axioms[h])
            decreases tab.ax.len()-i
        {let g=Ground::read(a,tab,tab.ax[i]);rows.push(g);i+=1;}
        Input{rows,state:Ghost(tab.st@)}
    }

    proof fn extend(&self,a:&Arena,b:&Arena)
        requires self.valid(b),a.ext(b)
        ensures self.valid(a)
    {
        assert forall|i:int|0<=i<self.rows.len() implies (#[trigger] self.rows@[i]).represents(a,self.state@,self.state@.axioms[i]) by {
            self.rows@[i].extend(a,b,self.state@,self.state@.axioms[i]);
        }
    }

    fn has(&self,a:&Arena,s:Ghost<St>,t:Ghost<Tm>,q:&Ground)->(yes:bool)
        requires a.wf(),self.valid(a),q.represents(a,s@,t@)
        ensures yes == (self.state@.axioms.contains(t@) && same_ground(s@,self.state@,t@))
    {
        let mut i=0usize;
        while i<self.rows.len()
            invariant i<=self.rows.len(),self.valid(a),a.wf(),q.represents(a,s@,t@),
                forall|k:int|0<=k<i ==> (#[trigger] self.state@.axioms[k])!=t@ || !same_ground(s@,self.state@,t@)
            decreases self.rows.len()-i
        {
            let other=&self.rows[i];
            proof{q.equal_in(other,a,s@,self.state@,t@,self.state@.axioms[i as int]);}
            if q.equal(other) {assert(self.state@.axioms[i as int]==t@);return true;}
            i+=1;
        }
        false
    }
}

pub(super) struct Known { inputs:Vec<Input> }
impl Known {
    pub(super) closed spec fn states(&self)->Seq<St> {self.inputs@.map_values(|x:Input|x.state@)}
    pub(super) closed spec fn valid(&self,a:&Arena)->bool {
        forall|i:int| 0<=i<self.inputs.len() ==> (#[trigger] self.inputs@[i]).valid(a)
    }

    pub(super) fn new()->(r:Self)
        ensures r.states().len()==0, forall|a:&Arena| #[trigger] r.valid(a)
    {Known{inputs:Vec::new()}}

    pub(super) proof fn extend(&self,a:&Arena,b:&Arena)
        requires self.valid(b),a.ext(b)
        ensures self.valid(a)
    {
        assert forall|i:int| 0<=i<self.inputs.len() implies (#[trigger] self.inputs@[i]).valid(a) by {self.inputs@[i].extend(a,b);}
    }

    pub(super) fn add(&mut self,a:&Arena,tab:&Tab)
        requires old(self).valid(a),a.wf(),tab.tables(a)
        ensures final(self).states()==old(self).states().push(tab.st@),final(self).valid(a)
    {
        let item=Input::read(a,tab);
        self.inputs.push(item);
        assert(self.states() =~= old(self).states().push(tab.st@));
    }

    fn contains(&self,a:&Arena,s:Ghost<St>,t:Ghost<Tm>,q:&Ground)->(yes:bool)
        requires a.wf(),self.valid(a),q.represents(a,s@,t@)
        ensures yes == supplied_axiom(self.states(),s@,t@)
    {
        let mut j=0usize;
        while j<self.inputs.len()
            invariant j<=self.inputs.len(),self.valid(a),a.wf(),q.represents(a,s@,t@),
                forall|i:int|0<=i<j ==> !(#[trigger] self.states()[i]).axioms.contains(t@) || !same_ground(s@,self.states()[i],t@)
            decreases self.inputs.len()-j
        {
            assert(self.inputs@[j as int].state@==self.states()[j as int]);
            if self.inputs[j].has(a,s,t,q) {return true;}
            j+=1;
        }
        false
    }

    pub(super) fn missing(&self,a:&Arena,tab:&Tab)->(result:Option<u32>)
        requires a.wf(),tab.tables(a),self.valid(a)
        ensures result is None <==> supplied(self.states(),tab.st@),
            result matches Some(id) ==> id<a.mv@.len() && tab.st@.axioms.contains(a.mv@[id as int])
    {
        let mut i=0usize;
        while i<tab.ax.len()
            invariant i<=tab.ax.len(),self.valid(a),a.wf(),tab.tables(a),
                forall|k:int|0<=k<i ==> supplied_axiom(self.states(),tab.st@,#[trigger] tab.st@.axioms[k])
            decreases tab.ax.len()-i
        {
            let id=tab.ax[i]; let q=Ground::read(a,tab,id);
            assert(a.mv@[id as int]==tab.st@.axioms[i as int]);
            if !self.contains(a,Ghost(tab.st@),Ghost(tab.st@.axioms[i as int]),&q) {return Some(id);}
            i+=1;
        }
        None
    }
}
}
