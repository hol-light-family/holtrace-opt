use super::{Event,Journal,relocate};
use super::syntax::*;
use super::write::*;
use crate::kernel::arena::*;
use crate::kernel::replay::*;
use crate::kernel::rules::*;
use holtrace_spec::{v1,conversion::file::*};
use holtrace_spec::v1::spelling::*;
use holtrace_spec::trace::derivations::*;
use holtrace_spec::trace::{self,refine::*,hol_facts::*,completeness::*,sound::*,state::*,syntax::*};
use holtrace_spec::conversion::relocate::*;
use vstd::prelude::*;
verus! {

struct Output { syntax:Syntax, types:Vec<u32>, terms:Vec<u32> }
impl Output {
    spec fn indices(&self)->Indices {Indices{tys:nats(self.types@),tms:nats(self.terms@)}}
    spec fn represents(&self,a:&Arena,s:St)->bool {
        self.syntax.wf(a) && represents(s,self.syntax.file.state(),self.indices())
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(28)]
    fn step(&mut self,a:&Arena,e:&Event,Ghost(s):Ghost<St>,Ghost(t):Ghost<St>,Ghost(ds):Ghost<Seq<Decl>>)
        ->(r:Result<(),Error>)
        requires a.wf(),old(self).represents(a,s),old(self).syntax.file.ready,good(s,ds),e.valid(a,s,t,ds)
        ensures r matches Err(err) ==> err.genuine() && (err is Name ==> !expansion_names(t,false)),
            r is Ok ==> final(self).represents(a,t) && final(self).syntax.file.claimed==old(self).syntax.file.claimed
            && final(self).syntax.file.ready == (!final(self).syntax.file.claimed || t.ths.len()==s.ths.len())
    {
        hide(trace::step); hide(trace::inference_result);
        let ghost prev=self.syntax.file.state();
        let ghost m=self.indices();
        let ghost T=theory_of(ds);
        proof {legal_sane(ds);}
        match e {
            Event::Type(y) => {
                assert(expansion_names(t,false) ==> spell_type(a.tv@[*y as int])) by {assert(t.tys[s.tys.len() as int]==a.tv@[*y as int]);}
                let i=self.syntax.ty(a,*y,Ghost(T))?;
                self.types.push(i);
                proof {
                    let q=self.syntax.file.state();
                    indexes_grow(m.tys,s.tys,prev.tys,q.tys); indexes_grow(m.tms,s.tms,prev.tms,q.tms);
                    assert(self.indices().tys =~= m.tys.push(i as nat));
                    assert(indexes(self.indices().tys,t.tys,q.tys)) by {
                        assert forall|j:int| 0<=j<self.types.len() implies (#[trigger] self.indices().tys[j])<q.tys.len() &&
                            q.tys[self.indices().tys[j] as int]==t.tys[j] by { if j<s.tys.len() {assert(m.tys[j]<q.tys.len());} }
                    }
                }
            },
            Event::Term(x) => {
                assert(expansion_names(t,false) ==> spell_named(a.mv@[*x as int])) by {assert(t.tms[s.tms.len() as int]==a.mv@[*x as int]);}
                let i=self.syntax.term(a,*x,Ghost(T))?;
                self.terms.push(i);
                proof {
                    let q=self.syntax.file.state();
                    indexes_grow(m.tys,s.tys,prev.tys,q.tys); indexes_grow(m.tms,s.tms,prev.tms,q.tms);
                    assert(self.indices().tms =~= m.tms.push(i as nat));
                    assert(indexes(self.indices().tms,t.tms,q.tms)) by {
                        assert forall|j:int| 0<=j<self.terms.len() implies (#[trigger] self.indices().tms[j])<q.tms.len() &&
                            q.tms[self.indices().tms[j] as int]==t.tms[j] by { if j<s.tms.len() {assert(m.tms[j]<q.tms.len());} }
                    }
                }
            },
            Event::Instruction(original)=>{
                let l=relocate::line(original,&self.types,&self.terms,Ghost(s));
                proof {adjust(s,prev,m,original.v());}
                let y=self.syntax.file.types; let x=self.syntax.file.terms;
                if let Err(err)=self.syntax.file.push(l) {
                    proof {assert(v1::write::writable(l.v())) by {match original {_=>{}}} err.writable_field(l.v());}
                    return Err(err);
                }
                match original {
                    LineX::TyVar(..)|LineX::TyApp(..)=>{
                        if y>u32::MAX as usize{return Err(Error::Capacity{rows:Rows::Types,count:y});}
                        self.types.push(y as u32);assert(self.indices().tys =~= m.tys.push(y as nat));
                    },
                    LineX::Var(..)|LineX::Const(..)|LineX::Comb(..)|LineX::Abs(..)=>{
                        if x>u32::MAX as usize{return Err(Error::Capacity{rows:Rows::Terms,count:x});}
                        self.terms.push(x as u32);assert(self.indices().tms =~= m.tms.push(x as nat));
                    },
                    _=>{},
                }
                proof {
                    assert(self.indices()==relocated_indices(m,prev,original.v()));
                    assert(prev.tys.is_prefix_of(self.syntax.file.state().tys) && prev.tms.is_prefix_of(self.syntax.file.state().tms))
                        by {reveal(trace::step); match original { _=>{} }}
                    cache_grows(self.syntax.tys@,a.tv@,prev.tys,self.syntax.file.state().tys);
                    cache_grows(self.syntax.tms@,a.mv@,prev.tms,self.syntax.file.state().tms);
                }
            },
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(20)]
    fn claim(&mut self,a:&Arena,h:&XThm,Ghost(s):Ghost<St>,Ghost(ds):Ghost<Seq<Decl>>)->(r:Result<(),Error>)
        requires a.wf(),old(self).represents(a,s),!old(self).syntax.file.ready,
            good(s,ds),s.ths.len()>0,h.ok(a),h.v(a)==s.ths.last()
        ensures r matches Err(err) ==> err.genuine() && (err is Name ==> !theorem_spells(h.v(a))),
            r is Ok ==> final(self).represents(a,s) && final(self).syntax.file.ready && final(self).syntax.file.claimed
    {
        let ghost T=theory_of(ds);
        proof {legal_sane(ds);} let ghost th=s.ths.last(); let ghost start=self.syntax.file.state();
        proof {assert(proved(T,s.ths[s.ths.len()-1]));legal_sane(ds);provable_is_typed(T,hyps(th),nameless(th.c));}
        let mut ids=Vec::new();
        let mut j=0;
        while j<h.hyps.len()
            invariant j<=h.hyps.len(),ids.len()==j,
                theorem_spells(h.v(a)) ==> terms_spell(th.hyps) && spell_named(th.c), self.syntax.wf(a),a.wf(),h.ok(a),th==h.v(a),
                !self.syntax.file.ready,self.syntax.file.claimed,good(s,ds),T==theory_of(ds),sane(T),
                signature(start,T),syntax_only(start,self.syntax.file.state()),
                start==old(self).syntax.file.state(), self.indices()==old(self).indices(),
                forall|p:Term| #[trigger] hyps(th).contains(p) ==> has_type(T,p,bool_ty()),
                forall|i:int| 0<=i<j ==> (#[trigger] ids@[i])<self.syntax.file.state().tms.len() &&
                    self.syntax.file.state().tms[ids@[i] as int]==th.hyps[i]
            decreases h.hyps.len()-j
        {
            let t=h.hyps[j]; let ghost prev=self.syntax.file.state();
            proof {assert(t<a.mv@.len());assert(th.hyps[j as int]==a.mv@[t as int]);
                hs_in(th.hyps,nameless(a.mv@[t as int]));assert(hyps(th).contains(nameless(a.mv@[t as int])));}
            assert(theorem_spells(h.v(a)) ==> spell_named(a.mv@[t as int]));
            ids.push(self.syntax.term(a,t,Ghost(T))?);
            proof {syntax_trans(start,prev,self.syntax.file.state());} j+=1;
        }
        let ghost prev=self.syntax.file.state();
        let id=self.syntax.term(a,h.c,Ghost(T))?;
        let ghost hs=ids@;
        ids.push(id);
        let ghost q=self.syntax.file.state();
        proof {
            syntax_trans(start,prev,q);
            assert(nats(ids@).drop_last().map_values(|k:nat|q.tms[k as int]) =~= th.hyps) by {
                assert forall|i:int| 0<=i<th.hyps.len() implies
                    nats(ids@).drop_last().map_values(|k:nat|q.tms[k as int])[i]==#[trigger] th.hyps[i]
                    by {assert(hs[i]<prev.tms.len());}
            }
            assert forall|i:int| 0<=i<ids.len() implies #[trigger] nats(ids@)[i]<q.tms.len()
                by {if i<hs.len(){assert(hs[i]<prev.tms.len());}}
            assert(trace::step(q,trace::Line::Claim(nats(ids@)))==Some(q));
        }
        let l=LineX::Claim(ids);
        if let Err(err)=self.syntax.file.push(l) {
            proof {err.writable_field(l.v());}
            return Err(err);
        }
        proof {indexes_grow(self.indices().tys,s.tys,start.tys,q.tys);indexes_grow(self.indices().tms,s.tms,start.tms,q.tms);}
        Ok(())
    }
}

pub(crate) fn ordinary(j:&Journal,a:&Arena,tab:&Tab,claimed:bool)->(r:Result<Vec<u8>,Error>)
    requires a.wf(),tab.tables(a),j.ok(a,tab.st@,tab.decls@)
    ensures r matches Err(e) ==> e.genuine() && (e is Name ==> !expansion_names(tab.st@,claimed)),
        r matches Ok(b) ==> expansion(b@,claimed,tab.st@)
{
    let mut o=Output{syntax:Syntax::new(a,claimed),types:Vec::new(),terms:Vec::new()};
    let mut i=0;
    while i<j.events.len()
        invariant i<=j.events.len(),j.ok(a,tab.st@,tab.decls@),a.wf(),tab.tables(a),
            o.represents(a,j.states@[i as int]),o.syntax.file.ready,o.syntax.file.claimed==claimed
        decreases j.events.len()-i
    {
        let ghost (s,t,ds,es)=(j.states@[i as int],j.states@[i as int+1],j.theories@[i as int],j.theories@[i as int+1]);
        proof {
            if expansion_names(tab.st@,claimed) {
                assert forall|i:int|0<=i<t.tys.len() implies spell_type(#[trigger] t.tys[i]) by {assert(t.tys[i]==tab.st@.tys[i]);}
                assert forall|i:int|0<=i<t.tms.len() implies spell_named(#[trigger] t.tms[i]) by {assert(t.tms[i]==tab.st@.tms[i]);}
                assert(expansion_names(t,false));
            }
        }
        o.step(a,&j.events[i],Ghost(s),Ghost(t),Ghost(ds))?;
        if !o.syntax.file.ready {
            proof {assert(t.ths.is_prefix_of(tab.st@.ths));}
            // Each unfinished claim is for the most recently emitted theorem.
            let th_row=o.syntax.file.theorems - 1;
            let h=&tab.ths[th_row];
            proof {assert(h.v(a)==tab.st@.ths[th_row as int]);}
            assert(expansion_names(tab.st@,claimed) ==> theorem_spells(h.v(a)));
            o.claim(a,h,Ghost(t),Ghost(es))?;
        }
        i+=1;
    }
    let f=o.syntax.file;
    proof {assert(j.states@[i as int]==tab.st@);assert(v1::validate(f.records@)==Some(f.state())); assert(expansion(f.bytes@,claimed,tab.st@));}
    Ok(f.bytes)
}
}
