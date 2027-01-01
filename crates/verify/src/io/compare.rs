//! Compare ordinary files from their original bytes and selected theorem names.
use super::axioms::{expose,replay,AxiomReadError};
use super::validate::{self,RecordSource};
use crate::claims::*;
use crate::kernel::{arena::*,index::{Index,NONE},replay::Tab,rules::Eng};
use crate::spec::*;
use holtrace_spec::trace::{self,axioms::*,comparison::*,state::St,syntax::{Name,Thm}};
use std::io::BufRead;
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub enum CompareError {
    Input(AxiomReadError), Output(AxiomReadError),
    MissingInput(Vec<u8>), MissingOutput(Vec<u8>), ExtraOutput(Vec<u8>),
    Empty, Different, DefinitionRows(usize),
}

proof fn other_pair(input:Seq<u8>,output:Seq<u8>,s:St,t:St,asked:Seq<Seq<u8>>,alpha:bool)
    requires ordinary(input,s),ordinary(output,t),!accepts_with(s,t,asked,alpha)
    ensures !compares_with(input,output,asked,alpha)
{
    if compares_with(input,output,asked,alpha) {
        let (a,b)=if alpha {
            choose|a:St,b:St| #[trigger] ordinary(input,a) && #[trigger] ordinary(output,b) && #[trigger] accepts_with(a,b,asked,true)
        } else {
            let (a,b)=choose|a:St,b:St|
                #[trigger] ordinary(input,a) && #[trigger] ordinary(output,b) && #[trigger] accepts(a,b,asked);
            assert(accepts_with(a,b,asked,false));
            (a,b)
        };
        assert(accepts_with(a,b,asked,alpha));
        holtrace_spec::v1::soundness::replay_unique(input,s,a);
        holtrace_spec::v1::soundness::replay_unique(output,t,b);
    }
}

fn names(tab:&Tab,a:&Arena)->(out:Vec<Vec<u8>>)
    requires a.wf(),tab.tables(a)
    ensures bytes(out@)==names_for(tab.st@,seq![])
{
    proof {reveal(Arena::wf_names);}
    let mut out=Vec::new();let mut i=0;
    while i<tab.names.len()
        invariant i<=tab.names.len(),out.len()==i,tab.tables(a),a.wf_names(),
            forall|j:int|0<=j<i ==> (#[trigger] out@[j])@==tab.st@.names[j].0
        decreases tab.names.len()-i
    {
        let (n,_)=tab.names[i];
        proof {
            reveal(Arena::wf_names);
            assert(tab.names@[i as int].0==n);
            assert(tab.st@.names[i as int].0==a.nv@[n as int]);
            assert(a.names@[n as int]@==a.nv@[n as int]);
        }
        out.push(vstd::slice::slice_to_vec(a.names[n as usize].as_slice()));
        i+=1;
    }
    assert(bytes(out@) =~= names_for(tab.st@,seq![]));
    out
}

proof fn unavailable(s:St,t:St,ns:Seq<Seq<u8>>,n:Seq<u8>,alpha:bool)
    requires ns.contains(n), (!names_for(s,seq![]).contains(n) || !names_for(t,seq![]).contains(n))
    ensures !agrees_with(s,t,ns,alpha)
{
    let i=choose|i:int|0<=i<ns.len() && #[trigger] ns[i]==n;
    assert forall|a:Seq<(Name,Thm)>,b:Seq<(Name,Thm)>|
        !(#[trigger] trace::select(s,ns,a) && #[trigger] trace::select(t,ns,b)) by {
        if trace::select(s,ns,a) && trace::select(t,ns,b) {
            let (one,seq)=if !names_for(s,seq![]).contains(n){(s,a)}else{(t,b)};
            let j=choose|j:int|0<=j<one.names.len() && #[trigger] one.names[j]==seq[i];
            assert(names_for(one,seq![])[j]==n);
        }
    }
}

fn missing(asked:&[Vec<u8>],present:&[Vec<u8>]) -> (r:Option<Vec<u8>>)
    ensures match r {
        None => bytes(asked@).to_set().subset_of(bytes(present@).to_set()),
        Some(n) => first_missing(bytes(asked@),bytes(present@),n@),
    }
{
    if asked.is_empty() {return None;}
    let mut index=Index::new();
    if present.len()<NONE as usize {
        let mut i=0;
        while i<present.len()
            invariant i<=present.len(), present.len()<NONE, index.wf(),index.hashes().len()==i,
                forall|j:int| 0<=j<i ==> #[trigger] index.hashes()[j]==name_hash(bytes(present@)[j])
            decreases present.len()-i
        {
            index.push(Arena::hash_name(&present[i]));
            i+=1;
        }
    }
    let mut i=0;
    while i<asked.len()
        invariant i<=asked.len(), index.wf(),index.hashes().len()<=present.len(),
            present.len()<NONE ==> index.hashes().len()==present.len(),
            forall|j:int| 0<=j<index.hashes().len() ==> #[trigger] index.hashes()[j]==name_hash(bytes(present@)[j]),
            forall|j:int| 0<=j<i ==> bytes(present@).contains(#[trigger] bytes(asked@)[j])
        decreases asked.len()-i
    {
        let mut found=false;
        if present.len()<NONE as usize {
            let mut slot=index.first(Arena::hash_name(&asked[i]));
            while slot!=NONE && !found
                invariant i<asked.len(),index.wf(),index.hashes().len()==present.len(),
                    slot==NONE || slot<present.len(),
                    forall|j:int| 0<=j<present.len() && bytes(present@)[j]==bytes(asked@)[i as int] && !found ==> #[trigger] index.cand(slot,j),
                    found ==> bytes(present@).contains(bytes(asked@)[i as int])
                decreases if slot==NONE {0int} else {slot+1}
            {
                if crate::kernel::arena::eq_bytes(&asked[i],&present[slot as usize]) {
                    assert(bytes(asked@)[i as int]==bytes(present@)[slot as int]);
                    found=true;
                }
                slot=index.next(slot);
            }
            proof {
                if !found && bytes(present@).contains(bytes(asked@)[i as int]) {
                    let j=choose|j:int| 0<=j<present.len() && #[trigger] bytes(present@)[j]==bytes(asked@)[i as int];
                    index.no_cand(j);
                }
            }
        }else{
            let mut j=0;
            while j<present.len() && !found
                invariant j<=present.len(),i<asked.len(),
                    forall|h:int| 0<=h<j && !found ==> #[trigger] bytes(present@)[h]!=bytes(asked@)[i as int],
                    found ==> bytes(present@).contains(bytes(asked@)[i as int])
                decreases present.len()-j
            {
                if crate::kernel::arena::eq_bytes(&asked[i],&present[j]) {
                    assert(bytes(asked@)[i as int]==bytes(present@)[j as int]);found=true;
                }
                j+=1;
            }
        }
        if !found {
            assert(!bytes(present@).contains(bytes(asked@)[i as int]));
            return Some(vstd::slice::slice_to_vec(asked[i].as_slice()));
        }
        i+=1;
    }
    proof { bytes(asked@).to_set_ensures(); bytes(present@).to_set_ensures(); }
    None
}

pub(crate) fn compare_sources<A:RecordSource,B:RecordSource>(input:A,output:B,requested:&[Vec<u8>],alpha:bool)
    ->(r:Result<(),CompareError>)
    ensures ordinary_comparison_with(input.unread(),output.unread(),bytes(requested@),r,A::fallible(),B::fallible(),alpha)
{
    let mut e=match Eng::new(){Some(e)=>e,None=>{assert(false);return Err(CompareError::Input(AxiomReadError::Memory));}};
    let new=match replay::read(&mut e,output) {
        Ok(t)=>t,Err(err)=>return Err(CompareError::Output(expose(err))),
    };
    let ghost ar=e.ar;
    let old=match replay::read(&mut e,input) {
        Ok(t)=>t,Err(err)=>return Err(CompareError::Input(expose(err))),
    };
    proof {new.tables_ext(&e.ar,&ar);}
    let (old_names,new_names)=(names(&old,&e.ar),names(&new,&e.ar));
    let ghost s=old.st@;let ghost t=new.st@;let ghost asked=bytes(requested@);
    assert(compared_states(input.unread(),output.unread(),s,t));
    if let Some(n)=missing(requested,&old_names){
        proof {unavailable(s,t,asked,n@,alpha);other_pair(input.unread(),output.unread(),s,t,asked,alpha);}
        return Err(CompareError::MissingInput(n));
    }
    let selected=if requested.is_empty() {
        if let Some(n)=missing(&old_names,&new_names){
            proof {unavailable(s,t,bytes(old_names@),n@,alpha);other_pair(input.unread(),output.unread(),s,t,asked,alpha);}
            return Err(CompareError::MissingOutput(n));
        }
        if let Some(n)=missing(&new_names,&old_names){
            proof {assert(bytes(new_names@).to_set().contains(n@));assert(!bytes(old_names@).to_set().contains(n@));other_pair(input.unread(),output.unread(),s,t,asked,alpha);}
            return Err(CompareError::ExtraOutput(n));
        }
        assert(bytes(old_names@).to_set() =~= bytes(new_names@).to_set());
        old_names.as_slice()
    } else {
        if let Some(n)=missing(requested,&new_names){
            proof {unavailable(s,t,asked,n@,alpha);other_pair(input.unread(),output.unread(),s,t,asked,alpha);}
            return Err(CompareError::MissingOutput(n));
        }
        requested
    };
    assert(bytes(selected@) =~= names_for(s,asked));
    if selected.is_empty(){
        proof {
            assert(asked.len()==0);
            let a=names_for(s,asked);let b=names_for(t,asked);
            if b.len()>0 {
                assert(b.contains(b[0]));
                assert(b.to_set().contains(b[0]));
                assert(a.to_set().contains(b[0]));
                assert(a.contains(b[0]));
            }
            other_pair(input.unread(),output.unread(),s,t,asked,alpha);
        }
        return Err(CompareError::Empty);
    }
    if !new.within_theory(&old,&mut e,selected,alpha) {
        if old.defs.len()>0xffff_fff0{return Err(CompareError::DefinitionRows(old.defs.len()));}
        if old.tydefs.len()>0xffff_fff0{return Err(CompareError::DefinitionRows(old.tydefs.len()));}
        if new.defs.len()>0xffff_fff0{return Err(CompareError::DefinitionRows(new.defs.len()));}
        if new.tydefs.len()>0xffff_fff0{return Err(CompareError::DefinitionRows(new.tydefs.len()));}
        proof {other_pair(input.unread(),output.unread(),s,t,asked,alpha);}
        return Err(CompareError::Different);
    }
    assert(accepts_with(s,t,asked,alpha));assert(compares_with(input.unread(),output.unread(),asked,alpha));
    Ok(())
}

/// Whether the output proves the selected statements from the permitted input
/// axioms and definitions. An empty request selects all names in both files.
pub fn compare_bytes(input:&[u8],output:&[u8],names:&[Vec<u8>])->(r:Result<(),CompareError>)
    ensures ordinary_comparison(input@,output@,bytes(names@),r,false,false),
        r is Ok ==> compared_bytes(input@,output@,bytes(names@))
{
    let r=compare_sources(validate::slice(input),validate::slice(output),names,false);
    proof {if r is Ok {comparison_supports(input@,output@,bytes(names@));}}
    r
}


/// Why the historical buffered API classifies a failure as a changed output.
pub open spec fn changed(err:CompareError)->bool {
    match err {
        CompareError::Output(AxiomReadError::Refused(_) | AxiomReadError::Limit(..)) | CompareError::Different |
        CompareError::MissingOutput(_) | CompareError::ExtraOutput(_) | CompareError::DefinitionRows(_)=>true,
        _=>false,
    }
}

#[verifier::external_body]
fn diagnostic_text(err:&CompareError)->String {
    let missing=|file:&str,n:&[u8]| format!("the {file} has no theorem named {}",String::from_utf8_lossy(n));
    let read=|file:&str,e:&AxiomReadError|match e {
        AxiomReadError::Memory=>"no memory".into(),
        AxiomReadError::Io(msg)=>format!("{file}: {msg}"),
        AxiomReadError::Header=>format!("{file}: not a HOLTrace 1 file"),
        AxiomReadError::TooManyLines=>format!("{file}: too many lines"),
        AxiomReadError::Syntax(n,msg)|AxiomReadError::SyntaxLimit(n,msg,_)=>format!("{file}: line {n}: {msg}"),
        AxiomReadError::Limit(n,_)|AxiomReadError::Refused(n)=>format!("{file}: line {n} is refused"),
    };
    match err {
        CompareError::Input(e)=>read("input",e),CompareError::Output(e)=>read("output",e),
        CompareError::MissingInput(n)=>missing("input",n),CompareError::MissingOutput(n)=>missing("output",n),
        CompareError::ExtraOutput(n)=>missing("input",n),
        CompareError::Empty=>"no theorem has a name: there is nothing to compare".into(),
        CompareError::Different|CompareError::DefinitionRows(_)=>"the output says something else, or uses more axioms".into(),
    }
}

fn diagnostic(err:CompareError)->(r:crate::Refusal)
    ensures (r is Differs)==changed(err)
{
    let text=diagnostic_text(&err);
    match err {
        CompareError::Output(AxiomReadError::Refused(_) | AxiomReadError::Limit(..)) |
        CompareError::Different | CompareError::MissingOutput(_) | CompareError::ExtraOutput(_) |
        CompareError::DefinitionRows(_)=>crate::Refusal::Differs(text),
        _=>crate::Refusal::Unclear(text),
    }
}

fn compare_reader_with<A:BufRead,B:BufRead>(input:A,output:B,names:&[String],alpha:bool)->(r:Result<(),CompareError>)
    requires validate::finite_reader(&input),validate::finite_reader(&output)
    ensures ordinary_comparison_with(validate::reader_bytes(&input),validate::reader_bytes(&output),name_bytes(names@),r,true,true,alpha)
{
    let mut old=input;let mut new=output;
    let a=validate::buffered(&mut old);let b=validate::buffered(&mut new);
    let ns=super::dispatch::requested(names);
    compare_sources(a,b,&ns,alpha)
}

/// Compare two finite buffered ordinary files, returning the precise reason
/// for failure. A read error leaves the file's remaining contents unknown.
pub fn compare_reader<A:BufRead,B:BufRead>(input:A,output:B,names:&[String])->(r:Result<(),CompareError>)
    requires validate::finite_reader(&input),validate::finite_reader(&output)
    ensures ordinary_comparison(validate::reader_bytes(&input),validate::reader_bytes(&output),name_bytes(names@),r,true,true)
{
    compare_reader_with(input,output,names,false)
}

fn compare_with<A:BufRead,B:BufRead>(input:A,output:B,names:&[String],alpha:bool)->(r:Result<(),crate::Refusal>)
    requires validate::finite_reader(&input),validate::finite_reader(&output)
    ensures buffered_comparison_with(validate::reader_bytes(&input),validate::reader_bytes(&output),name_bytes(names@),r,alpha)
{
    match compare_reader_with(input,output,names,alpha) {
        Ok(())=>Ok(()),
        Err(e)=>{
            let ghost cause=e;
            let refusal=diagnostic(e);
            assert(ordinary_comparison_with(validate::reader_bytes(&input),validate::reader_bytes(&output),name_bytes(names@),Err(cause),true,true,alpha));
            Err(refusal)
        }
    }
}

/// Compare ordinary files using their requested theorem names. Both readers
/// supply fixed finite files, including while the other reader advances.
pub fn compare<A:BufRead,B:BufRead>(input:A,output:B,names:&[String])->(r:Result<(),crate::Refusal>)
    requires validate::finite_reader(&input),validate::finite_reader(&output)
    ensures buffered_comparison(validate::reader_bytes(&input),validate::reader_bytes(&output),name_bytes(names@),r)
{
    compare_with(input,output,names,false)
}

/// Compare the selected sequents up to renaming of bound variables.
/// Replay, axiom and definition checks use the ordinary comparison rules.
pub fn compare_alpha<A:BufRead,B:BufRead>(input:A,output:B,names:&[String])->(r:Result<(),crate::Refusal>)
    requires validate::finite_reader(&input),validate::finite_reader(&output)
    ensures buffered_comparison_with(validate::reader_bytes(&input),validate::reader_bytes(&output),name_bytes(names@),r,true)
{
    compare_with(input,output,names,true)
}

#[derive(Debug)]
pub enum CompareBothError { Forward(CompareError), Reverse(CompareError) }

/// Compare both directions of the ordinary-file relation. A failure records
/// the first direction that could not establish agreement.
pub fn compare_both_bytes(input:&[u8],output:&[u8],names:&[Vec<u8>])->(r:Result<(),CompareBothError>)
    ensures both_comparisons(input@,output@,bytes(names@),r),
        r is Ok ==> compared_bytes(input@,output@,bytes(names@)) && compared_bytes(output@,input@,bytes(names@))
{
    if let Err(e)=compare_bytes(input,output,names) {return Err(CompareBothError::Forward(e));}
    match compare_bytes(output,input,names) {Ok(())=>Ok(()),Err(e)=>Err(CompareBothError::Reverse(e))}
}

}
