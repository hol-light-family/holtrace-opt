use super::{generic,Show};
use crate::kernel::{arena::*,replay::*};
use holtrace_spec::{presentation,trace::{state::*,syntax::*}};
use std::collections::{HashMap,HashSet};
use vstd::prelude::*;


verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms,vstd::std_specs::borrow::group_borrow_axioms};

impl<'a> Show<'a> {
    pub(super) open spec fn knows(&self,s:St)->bool {
        &&& self.a.wf() && vstd::std_specs::hash::hash_set_inv(&self.types) && vstd::std_specs::hash::hash_map_inv(&self.generic)
        &&& forall|n:u32| n<self.a.nv@.len() ==> (#[trigger] self.types@.contains(n))==s.tycons.dom().contains(self.a.nv@[n as int])
        &&& forall|n:u32| n<self.a.nv@.len() ==> (#[trigger] self.generic@.contains_key(n))==s.consts.dom().contains(self.a.nv@[n as int])
        &&& forall|n:u32| #[trigger] self.generic@.contains_key(n) ==> n<self.a.nv@.len() && self.generic@[n]<self.a.tv@.len() &&
            self.a.tv@[self.generic@[n] as int]==s.consts[self.a.nv@[n as int]]
    }
    pub(super) fn signature(a:&'a Arena,t:&Tab)->(r:Self)
        requires a.wf(),t.tables(a)
        ensures r.a==a,r.state@==t.st@,r.knows(t.st@)
    {
        let mut types=HashSet::new();
        for i in 0..t.tycons.len()
            invariant vstd::std_specs::hash::hash_set_inv(&types),t.tables(a),
                forall|n:u32| #[trigger] types@.contains(n) <==> exists|j:int|0<=j<i && (#[trigger] t.tycons@[j]).0==n
        {types.insert(t.tycons[i].0);}
        assert forall|n:u32| n<a.nv@.len() implies (#[trigger] types@.contains(n))==t.st@.tycons.dom().contains(a.nv@[n as int]) by {
            if t.st@.tycons.dom().contains(a.nv@[n as int]) {
                let j=choose|j:int|0<=j<t.tycons.len() && a.nv@[(#[trigger] t.tycons@[j]).0 as int]==a.nv@[n as int];
                a.inj_name(n as int,t.tycons@[j].0 as int);
            } else if types@.contains(n) {
                let j=choose|j:int|0<=j<t.tycons.len() && (#[trigger] t.tycons@[j]).0==n;
                assert(t.st@.tycons.dom().contains(a.nv@[t.tycons@[j].0 as int]));
            }
        }
        let mut generic=HashMap::new();
        for i in 0..t.consts.len()
            invariant vstd::std_specs::hash::hash_map_inv(&generic),t.tables(a),
                forall|n:u32| #[trigger] generic@.contains_key(n) <==> exists|j:int|0<=j<i && (#[trigger] t.consts@[j]).0==n,
                forall|n:u32| #[trigger] generic@.contains_key(n) ==> n<a.nv@.len() && generic@[n]<a.tv@.len() &&
                    a.tv@[generic@[n] as int]==t.st@.consts[a.nv@[n as int]]
        {
            let (n,y)=t.consts[i];
            assert(n<a.nv@.len()&&y<a.tv@.len());
            generic.insert(n,y);
        }
        assert forall|n:u32| n<a.nv@.len() implies (#[trigger] generic@.contains_key(n))==t.st@.consts.dom().contains(a.nv@[n as int]) by {
            if t.st@.consts.dom().contains(a.nv@[n as int]) {
                let j=choose|j:int|0<=j<t.consts.len() && a.nv@[(#[trigger] t.consts@[j]).0 as int]==a.nv@[n as int];
                a.inj_name(n as int,t.consts@[j].0 as int);
            } else if generic@.contains_key(n) {
                let j=choose|j:int|0<=j<t.consts.len() && (#[trigger] t.consts@[j]).0==n;
                assert(t.st@.consts.dom().contains(a.nv@[t.consts@[j].0 as int]));
            }
        }
        Show {a,types,generic,state:Ghost(t.st@)}
    }
    pub(super) fn is_fixed(&self,n:u32,args:u64)->(r:bool)
        requires self.knows(self.state@),n<self.a.nv@.len()
        ensures r==(self.state@.consts.dom().contains(self.a.nv@[n as int]) &&
            presentation::exposed(self.state@.consts[self.a.nv@[n as int]],args as nat))
    {
        match self.generic.get(&n) {Some(y)=>generic::fixed(self.a,*y,args),None=>false}
    }
    pub(super) fn is_type_name(&self,n:u32)->(r:bool)
        requires self.knows(self.state@),n<self.a.nv@.len()
        ensures r==self.state@.tycons.dom().contains(self.a.nv@[n as int])
    {self.types.contains(&n)}
}
}
