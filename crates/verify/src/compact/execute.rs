//! Run decoded compact commands and extract the named statements from the kernel.
use super::decode::Command;
use super::goals::*;
use super::input::*;
use super::kernel::*;
use super::lemma::apply::Mp;
use super::line::*;
use super::plain;
use super::expression::*;
use super::terms::*;
use crate::proof::compact_typing::*;
use crate::claims::tables::*;
use crate::claims::validate::*;
use crate::proof::compact_file::*;
use crate::io::print::Valid;
use crate::proof::link::*;
use holtrace_spec::compact::{cursor, eval, file, goals::Goal, machine, terms, wire};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{claims::*,refine::*,state::*,syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) struct Checker {
    pub(super) k: Kernel,
    pub(super) p: Proofs,
}

proof fn term_record_typed(theory: Theory, s: machine::State, xs: wire::Symbols,
    digits: bool, t: machine::State, run: eval::Run, f: nat)
    requires sound(s,theory),
        file::line(s,if digits {wire::Command::Digits(xs)} else {wire::Command::Term(xs)},run,f)==Some(t)
    ensures sound(t,theory)
{
    let start = machine::State {input:cursor::start(xs), ..s};
    term_fine(theory,start,f);
    if let Some((child,a))=terms::term(start,f) {
        if digits {
            term_fine(theory,child,f);
            if let Some((child,b))=terms::term(child,f) {
                term_fine(theory,child,f);
            }
        } else {
            assert forall|i:int| 0<=i<child.terms.len()+1 implies fine(theory,#[trigger] child.terms.push(a)[i]) by {
                if i<child.terms.len() {assert(fine(theory,child.terms[i]));}
            }
        }
    }
}

impl Checker {
    pub(crate) closed spec fn recording(&self)->bool { self.k.recording() }
    pub(crate) closed spec fn state(&self)->machine::State { self.k.state() }
    pub(crate) closed spec fn wf(&self)->bool { plain::ready(&self.k,&self.p) }

    pub(crate) closed spec fn limited(&self) -> bool { self.k.limited() }
    pub(crate) closed spec fn engine_wf(&self) -> bool { self.k.e.wf() }

    pub(crate) fn capacity(&self)->(r:Option<crate::Capacity>)
        requires self.engine_wf()
        ensures r is Some <==> self.limited(), r matches Some(c) ==> c.reached()
    { self.k.capacity() }

    pub(crate) fn start(size:u32)->(r:Option<Self>)
        ensures r matches Some(k) && !k.recording() && k.wf() && k.state()==machine::initial(size as nat)
    {
        Self::make(size,false)
    }

    pub(crate) fn start_expanding(size:u32)->(r:Option<Self>)
        ensures r matches Some(k) && k.recording() && k.wf() && k.state()==machine::initial(size as nat)
    { Self::make(size,true) }

    fn make(size:u32,record:bool)->(r:Option<Self>)
        ensures r matches Some(k) && k.recording() == record && k.wf() && k.state()==machine::initial(size as nat)
    {
        let mut k=Kernel::new(size)?;
        if record { k.journal=Some(super::expand::Journal::new()); }
        let p=Proofs::new();
        proof {
            assert(values(&k.e.ar,p.tables.terms@) =~= seq![]);
            assert(values(&k.e.ar,p.tables.scope@) =~= seq![]);
            assert(bodies(&p.macros.rows) =~= seq![]);
        }
        Some(Checker{k,p})
    }

    #[verifier::spinoff_prover]
    fn term_record(&mut self, xs:&[Symbol], digits:bool)->(r:(bool,Ghost<nat>))
        requires old(self).wf()
        ensures final(self).recording() == old(self).recording(),
            final(self).engine_wf(),
            !r.0 && !final(self).limited() ==> refused(old(self).state(), if digits {
                wire::Command::Digits(symbols(xs@))
            } else { wire::Command::Term(symbols(xs@)) },r.1@),
            r.0 ==> final(self).wf() && step_from(old(self).state(), if digits {
            wire::Command::Digits(symbols(xs@))
        } else { wire::Command::Term(symbols(xs@)) },final(self).state(),r.1@)
    {
        let ghost before=self.state();
        let ghost c=if digits {wire::Command::Digits(symbols(xs@))} else {wire::Command::Term(symbols(xs@))};
        let (ok,Ghost(w),Ghost(input))=if digits {
            digits_line(&mut self.k.e.ar,&mut self.p.tables,&mut self.p.macros,xs,Ghost(before))
        } else {
            let (out,w,input)=term_line(&mut self.k.e.ar,&mut self.p.tables,&mut self.p.macros,xs,Ghost(before));
            (out.is_some(),w,input)
        };
        if !ok {
            assert forall|f:nat| !self.limited() && w<=f implies #[trigger] step_at(before,c,f) is None by {
                assert(file::line(before,c,runner(f),f) is None);
            }
            return (false,Ghost(w));
        }
        proof {
            self.k.tables_ext(&old(self).k.e.ar);
            self.p.rules.extend(&old(self).k.e.ar,&self.k.e.ar);
            let t=machine::State{input,..model(before,&self.k.e.ar,&self.p.tables,&self.p.macros)};
            self.k.model=Ghost(t);
            assert forall|f:nat| w<=f implies #[trigger] step_at(before,c,f)==Some(t) by {
                let run=runner(f);
                assert(file::line(before,c,run,f) is Some);
            }
            assert(file::line(before,c,runner(w),w)==Some(t));
            term_record_typed(theory_of(self.k.tab.decls@),before,symbols(xs@),digits,t,runner(w),w);
        }
        (true,Ghost(w))
    }

    #[verifier::spinoff_prover]
    pub(crate) fn step(&mut self,command:Command<'_>,xs:&[Symbol])->(r:Result<(),&'static str>)
        requires old(self).wf(), crate::proof::spelling::compact_fields(command.value(symbols(xs@)))
        ensures final(self).recording() == old(self).recording(),
            final(self).engine_wf(),
            r is Err && !final(self).limited() ==> exists|w:nat|
                #[trigger] refused(old(self).state(),command.value(symbols(xs@)),w),
            r is Ok ==> final(self).wf() && exists|w:nat|
            #[trigger] step_from(old(self).state(),command.value(symbols(xs@)),final(self).state(),w),
            command is Mp ==> forall|f:nat|
                (#[trigger] step_at(old(self).state(),command.value(symbols(xs@)),f) is Some) == (r is Ok)
    {
        let ghost before=self.state();
        let ghost c=command.value(symbols(xs@));
        let ghost mut w=0nat;
        match command {
            Command::Plain(p)=>{
                if let Err(e)=plain::command(&mut self.k,&mut self.p,p) {
                    proof {
                        if !self.limited() {
                            assert forall|f:nat| #[trigger] step_at(before,c,f) is None by {
                                assert(file::line(before,c,runner(f),f) is None);
                            }
                            assert(refused(before,c,0));
                        }
                    }
                    return Err(e);
                }
            }
            Command::Proof=>{
                let (result,Ghost(need))=proof_line(&mut self.k,&mut self.p,xs);
                if result.is_none() {
                    proof {
                        if !self.limited() {
                            assert forall|f:nat| need<=f implies #[trigger] step_at(before,c,f) is None by {
                                assert(proof_command(before,symbols(xs@),family(),find_rule(),f) is None);
                            }
                            assert(refused(before,c,need));
                        }
                    }
                    return Err("invalid compact proof expression");
                }
                proof {
                    w=need;
                    assert forall|f:nat| need<=f implies #[trigger] step_at(before,c,f)==Some(self.state()) by {
                        assert(proof_command(before,symbols(xs@),family(),find_rule(),f)==Some(self.state()));
                    }
                }
            }
            Command::Term | Command::Digits=>{
                let (ok,Ghost(need))=self.term_record(xs,matches!(command,Command::Digits));
                if !ok {return Err("invalid compact term expression");}
                proof {w=need;}
            }
            Command::Macro(body)=>{
                self.p.macros.define(body);
                proof {
                    self.k.model=Ghost(machine::State{macros:bodies(&self.p.macros.rows),..before});
                    assert(bodies(&self.p.macros.rows) =~= before.macros.push(symbols(body@)));
                }
            }
            Command::Mp(i)=>{
                proof { reveal(Kernel::histories); }
                if self.p.mp.is_some() {assert(refused(before,c,0)); return Err("modus ponens already declared");}
                let h=match self.k.numbered.get(i as usize){Some(h)=>h,None=>{assert(refused(before,c,0));return Err("unknown modus ponens theorem");}};
                let m=match Mp::declare(&self.k,h){Some(m)=>m,None=>{assert(refused(before,c,0));return Err("invalid modus ponens theorem");}};
                self.p.mp=Some(m);
                proof {self.k.model=Ghost(machine::State{mp:Some(m.value(&self.k.e.ar)),..before});}
            }
        }
        assert(step_from(before,c,self.state(),w));
        Ok(())
    }

    pub(crate) fn finish(self,names:&[Vec<u8>])->(r:Result<Valid,NameError>)
        requires self.wf()
        ensures r matches Ok(v) ==> {
            &&& same_declarations(machine::kernel(self.state()),v.state())
            &&& v.claims()==st_claims(machine::kernel(self.state()))
            &&& justifies(v.declarations(),v.claims())
            &&& forall|i:int| 0<=i<names.len() ==> has_name(machine::kernel(self.state()),#[trigger] bytes(names@)[i])
        },
        r matches Err(NameError::Missing(i)) ==> i<names.len() &&
            !has_name(machine::kernel(self.state()),bytes(names@)[i as int]),
        !(r matches Err(NameError::Empty))
    {
        let mut i=0;
        while i<names.len()
            invariant self.wf(), i<=names.len(),
                forall|j:int| 0<=j<i ==> has_name(self.k.tab.st@,#[trigger] bytes(names@)[j])
            decreases names.len()-i
        {
            if !named(&self.k.tab,&self.k.e,&names[i]) {return Err(NameError::Missing(i));}
            i+=1;
        }
        proof {
            claims_are(&self.k.tab,&self.k.e.ar);
            tables_correct(&self.k.tab,&self.k.e.ar);
            let s=machine::kernel(self.state());
            let t=self.k.tab.st@;
            assert(st_claims(s).axioms =~= st_claims(t).axioms);
            assert(st_claims(s).definitions =~= st_claims(t).definitions);
            assert(st_claims(s).theorems =~= st_claims(t).theorems);
        }
        Ok(Valid::from_tables(self.k.e,self.k.tab))
    }
}


impl Checker {
    pub(crate) fn ordinary(self,claimed:bool)->(r:Result<Vec<u8>,super::expand::WriteError>)
        requires self.wf(),self.recording()
        ensures r matches Err(e) ==> e.genuine() && (e is Name ==> !holtrace_spec::conversion::file::expansion_names(machine::kernel(self.state()),claimed)),
            r matches Ok(b) ==> holtrace_spec::conversion::file::expansion(b@,claimed,holtrace_spec::compact::machine::kernel(self.state()))
    {
        let k=self.k;
        let j=k.journal.as_ref().unwrap();
        proof {
            use holtrace_spec::conversion::file::expansion_names;
            let s=machine::kernel(k.state());let t=k.tab.st@;
            if expansion_names(s,claimed) {
                assert forall|i:int|0<=i<t.tys.len() implies holtrace_spec::v1::spelling::spell_type(#[trigger] t.tys[i]) by {
                    assert(s.tys.contains(t.tys[i]));
                    let j=choose|j:int|0<=j<s.tys.len() && s.tys[j]==t.tys[i];
                }
                assert forall|i:int|0<=i<t.tms.len() implies holtrace_spec::v1::spelling::spell_named(#[trigger] t.tms[i]) by {
                    assert(s.tms.contains(t.tms[i]));
                    let j=choose|j:int|0<=j<s.tms.len() && s.tms[j]==t.tms[i];
                }
                assert(expansion_names(t,claimed));
            }
        }
        let b=super::expand::ordinary(j,&k.e.ar,&k.tab,claimed)?;
        proof {
            let s=k.tab.st@;
            let rs=choose|rs:Seq<Seq<u8>>| rs.len()>0 && rs[0]==holtrace_spec::v1::header_bytes(claimed)
                && rs.flatten()==b@ && (#[trigger] holtrace_spec::v1::validate(rs) matches Some(u) && u==(St{tys:u.tys,tms:u.tms,..s}));
            assert(holtrace_spec::conversion::file::expansion(b@,claimed,holtrace_spec::compact::machine::kernel(self.state())));
        }
        Ok(b)
    }
}
}
