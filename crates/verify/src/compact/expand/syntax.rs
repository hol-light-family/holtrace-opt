use super::write::*;
use crate::kernel::arena::*;
use crate::kernel::replay::*;
use crate::kernel::subst::clone_bytes;
use holtrace_spec::hol::*;
use holtrace_spec::v1::spelling::*;
use holtrace_spec::trace::{self,completeness::*,refine::*,hol_facts::*,state::*,syntax::*,substitutions::*};
use vstd::prelude::*;
verus! {

pub(super) open spec fn cache<A>(rows:Seq<Option<u32>>, src:Seq<A>, dst:Seq<A>)->bool {
    rows.len()==src.len() && forall|i:int| 0<=i<rows.len() ==> ((#[trigger] rows[i]) matches Some(k) ==> k<dst.len() && dst[k as int]==src[i])
}
pub(super) proof fn cache_grows<A>(rows:Seq<Option<u32>>,src:Seq<A>,a:Seq<A>,b:Seq<A>)
    requires cache(rows,src,a),a.is_prefix_of(b)
    ensures cache(rows,src,b)
{
    assert forall|i:int| 0<=i<rows.len() && (#[trigger] rows[i]) is Some
        implies rows[i]->Some_0<b.len() && b[rows[i]->Some_0 as int]==src[i] by {
        let k=rows[i]->Some_0; assert(k<a.len());
    }
}

pub(super) struct Syntax { pub file:File, pub tys:Vec<Option<u32>>, pub tms:Vec<Option<u32>> }
impl Syntax {
    pub(super) open spec fn wf(&self,a:&Arena)->bool {
        self.file.wf() && cache(self.tys@,a.tv@,self.file.state().tys) &&
            cache(self.tms@,a.mv@,self.file.state().tms)
    }
    pub(super) fn new(a:&Arena,claimed:bool)->(r:Self)
        requires a.wf()
        ensures r.wf(a),r.file.state()==init(),r.file.claimed==claimed,r.file.ready
    {
        proof {reveal(Arena::wf_tms);reveal(Arena::wf_tys);}
        let mut tys=Vec::new();tys.resize(a.tys.len(),None);
        let mut tms=Vec::new();tms.resize(a.tms.len(),None);
        Syntax {file:File::new(claimed),tys,tms}
    }

    pub(super) fn ty(&mut self,a:&Arena,k:u32,Ghost(T):Ghost<Theory>)->(r:Result<u32,Error>)
        requires old(self).wf(a),a.wf(),k<a.tv@.len(),signature(old(self).file.state(),T),is_type(T,a.tv@[k as int])
        ensures r matches Err(e) ==> e.genuine() && (e is Name ==> !spell_type(a.tv@[k as int])),
            r matches Ok(id) ==> final(self).wf(a) && id<final(self).file.state().tys.len() &&
            final(self).file.state().tys[id as int]==a.tv@[k as int] &&
            syntax_only(old(self).file.state(),final(self).file.state()) &&
            final(self).file.ready==old(self).file.ready && final(self).file.claimed==old(self).file.claimed
        decreases k
    {
        if let Some(i)=self.tys[k as usize] {return Ok(i);}
        proof {reveal(Arena::wf_tys);reveal(Arena::wf_names);
            assert(ty_ok(a.nv@,a.tv@,a.tys@[k as int],k as int));}
        let ghost s=old(self).file.state();
        let line=match &a.tys[k as usize] {
            TyNode::Var(n)=>LineX::TyVar(clone_bytes(&a.names[*n as usize])),
            TyNode::App(n,xs)=>{
                let mut rows=Vec::new();
                while rows.len()<xs.len()
                    invariant self.wf(a),a.wf(),k<a.tv@.len(),signature(s,T),syntax_only(s,self.file.state()),
                        self.file.claimed==old(self).file.claimed,self.file.ready==old(self).file.ready,
                        s==old(self).file.state(),rows.len()<=xs.len(),a.tys@[k as int]==TyNode::App(*n,*xs),
                        a.tv@[k as int]==ty_val(a.nv@,a.tv@,a.tys@[k as int]),is_type(T,a.tv@[k as int]),
                        forall|j:int| 0<=j<xs.len() ==> (#[trigger] xs@[j])<k,
                        forall|j:int| 0<=j<rows.len() ==> (#[trigger] rows@[j])<self.file.state().tys.len()
                            && self.file.state().tys[rows@[j] as int]==a.tv@[xs@[j] as int]
                    decreases xs.len()-rows.len()
                {
                    let i=rows.len(); let child=xs[i];
                    proof {assert(a.tv@[k as int]->App_1[i as int] == a.tv@[child as int]);}
                    let ghost prev=self.file.state();
                    let id=self.ty(a,child,Ghost(T))?;rows.push(id);
                    proof {syntax_trans(s,prev,self.file.state());}
                }
                proof {
                    assert(nats(rows@).map_values(|x:nat|self.file.state().tys[x as int]) =~=
                        a.tv@[k as int]->App_1) by {
                        assert forall|j:int| 0<=j<rows.len() implies self.file.state().tys[(#[trigger] nats(rows@)[j]) as int] == a.tv@[k as int]->App_1[j] by {
                            assert(rows@[j]<self.file.state().tys.len());
                        }
                    }
                }
                LineX::TyApp(clone_bytes(&a.names[*n as usize]),rows)
            },
        };
        let ghost prev=self.file.state();
        let idx=self.file.types;
        if idx > u32::MAX as usize {return Err(Error::Capacity{rows:Rows::Types,count:idx});}
        assert(trace::step(prev,line.v()) == Some(add_ty(prev,a.tv@[k as int])));
        self.file.push(line)?;
        proof {cache_grows(self.tys@,a.tv@,prev.tys,self.file.state().tys);}
        self.tys.set(k as usize,Some(idx as u32));
        proof {syntax_trans(s,prev,self.file.state());}
        Ok(idx as u32)
    }

    #[verifier::rlimit(22)]
    pub(super) fn term(&mut self,a:&Arena,k:u32,Ghost(T):Ghost<Theory>)->(r:Result<u32,Error>)
        requires old(self).wf(a),a.wf(),sane(T),k<a.mv@.len(),signature(old(self).file.state(),T),fine(T,a.mv@[k as int])
        ensures r matches Err(e) ==> e.genuine() && (e is Name ==> !spell_named(a.mv@[k as int])),
            r matches Ok(id) ==> final(self).wf(a) && id<final(self).file.state().tms.len() &&
            final(self).file.state().tms[id as int]==a.mv@[k as int] &&
            syntax_only(old(self).file.state(),final(self).file.state()) &&
            final(self).file.ready==old(self).file.ready && final(self).file.claimed==old(self).file.claimed
        decreases k
    {
        if let Some(i)=self.tms[k as usize] {return Ok(i);}
        let ghost source=a.mv@[k as int];
        let ghost s=self.file.state();
        let y=a.ty_of(k);
        proof {type_same(T,source);typing_ok(T,seq![],nameless(source));if spell_named(source) {type_spelling(source);} }
        let ty=self.ty(a,y,Ghost(T))?;
        let ghost typed=self.file.state();
        let line=match a.node(k) {
            TmNode::Var(n,_)=>{proof {reveal(Arena::wf_names);}
                LineX::Var(clone_bytes(&a.names[n as usize]),ty)},
            TmNode::Const(n,_)=>{proof {
                reveal(Arena::wf_names);finite_instance(T.consts[source->Const_0],type_of(source));}
                LineX::Const(clone_bytes(&a.names[n as usize]),ty)},
            TmNode::Comb(f,x)=>{
                proof {type_same(T,a.mv@[f as int]);type_same(T,a.mv@[x as int]);}
                let l=self.term(a,f,Ghost(T))?;
                let ghost left=self.file.state();
                let r=self.term(a,x,Ghost(T))?;
                proof {syntax_trans(typed,left,self.file.state());}
                LineX::Comb(ty,l,r)
            },
            TmNode::Abs(v,b)=>{
                proof {abs_fine(T,source->Abs_0,source->Abs_1,*source->Abs_2);}
                let x=self.term(a,v,Ghost(T))?;
                let ghost var=self.file.state();
                let r=self.term(a,b,Ghost(T))?;
                proof {syntax_trans(typed,var,self.file.state());}
                LineX::Abs(ty,x,r)
            },
        };
        let idx=self.file.terms;
        if idx > u32::MAX as usize {return Err(Error::Capacity{rows:Rows::Terms,count:idx});}
        let ghost prev=self.file.state();
        assert(trace::step(prev,line.v()) == Some(add_tm(prev,source)));
        self.file.push(line)?;
        proof {cache_grows(self.tms@,a.mv@,prev.tms,self.file.state().tms);}
        self.tms.set(k as usize,Some(idx as u32));
        proof {syntax_trans(s,typed,prev);syntax_trans(s,prev,self.file.state());}
        Ok(idx as u32)
    }
}
}
