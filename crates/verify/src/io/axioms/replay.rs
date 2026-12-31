//! Ordinary-file replay in a shared arena, including unnamed files.
use crate::io::{canonical::refusal,decode::*,validate::*};
use crate::kernel::{arena::*,replay::*,rules::*};
use holtrace_spec::{trace::{self,axioms::*,state::*},v1};
use vstd::prelude::*;

verus! {

pub(crate) enum Error {
    Input(String), Header, Syntax(usize,&'static str), Refused(usize), SyntaxLimit(usize,&'static str,crate::Capacity), Limit(usize,crate::Capacity), TooManyLines, Memory,
}

impl Error {
    pub(crate) open spec fn capacity(&self)->Option<crate::Capacity> {
        match self {Self::Limit(_,c)|Self::SyntaxLimit(_,_,c)=>Some(*c),_=>None}
    }
    pub(crate) open spec fn inconclusive(&self)->bool {matches!(self, Self::Input(_) | Self::SyntaxLimit(..) | Self::Limit(..) | Self::TooManyLines | Self::Memory)}
}

proof fn refused_prefix(data:Seq<u8>,p:Seq<Seq<u8>>,line:Seq<u8>,rest:Seq<u8>)
    requires data==p.flatten()+line+rest, p.len()==0 || v1::decode(p) is Some,
        line.len()>0,v1::lf_record(line) || (rest.len()==0 && line.last()!=10), v1::validate(p.push(line)) is None
    ensures forall|s:St| !#[trigger] ordinary(data,s)
{
    assert forall|s:St| !#[trigger] ordinary(data,s) by {
        if ordinary(data,s) {
            let rs=choose|rs:Seq<Seq<u8>>| #[trigger] v1::validate(rs)==Some(s) && rs.flatten()==data;
            refusal::record_prefix(p,line,rest,rs);
        }
    }
}

pub(crate) fn read<R:RecordSource>(e:&mut Eng,source:R)->(r:Result<Tab,Error>)
    requires old(e).wf()
    ensures final(e).wf(),final(e).ar.ext(&old(e).ar),
        r matches Ok(t) ==> t.tables(&final(e).ar) && t.sound() && ordinary(source.unread(),t.st@),
        r matches Err(err) ==> err.inconclusive() || forall|s:St| !#[trigger] ordinary(source.unread(),s),
        r matches Err(Error::Input(_)) ==> R::fallible(),
        r matches Err(err) ==> !(err is Memory) && (err.capacity() matches Some(c) ==> c.reached()),
        r matches Err(Error::Limit(_,c)) ==> c.reached(),
        r matches Err(Error::SyntaxLimit(_,_,c)) ==> c.reached(),
        r matches Err(Error::TooManyLines) ==> source.unread().len()>usize::MAX
{
    let ghost data=source.unread();
    let mut src=source;
    let mut record=Vec::new();
    match src.read(&mut record) {
        Err(e)=>return Err(Error::Input(e)),
        Ok(false)=>{
            assert forall|s:St| !#[trigger] ordinary(data,s) by {
                if ordinary(data,s) {
                    let full=choose|rs:Seq<Seq<u8>>| #[trigger] v1::validate(rs)==Some(s) && rs.flatten()==data;
                    refusal::nonempty(full);
                }
            }
            return Err(Error::Header);
        },
        Ok(true)=>{},
    }
    let mut d=match read_header(&record) {
        Some(d)=>d,None=>{
            proof {refused_prefix(data,seq![],record@,src.unread());}
            return Err(Error::Header);
        }
    };
    let mut tab=match Tab::new(e){Some(t)=>t,None=>{let c=e.capacity();assert(c is Some);return Err(Error::Limit(1,c.unwrap()));}};
    let mut row=1usize;
    let ghost mut records=seq![record@];
    proof {records.lemma_flatten_singleton();}
    loop
        invariant e.wf(),e.ar.ext(&old(e).ar),tab.tables(&e.ar),tab.sound(),data==source.unread(),
            row==records.len(),row<=records.flatten().len(),row>0,records.flatten()+src.unread()==data,
            v1::decode(records) matches Some((state,t)) && state==d.view() && trace::replay(t)==Some(tab.st@)
        decreases src.unread().len()
    {
        match src.read(&mut record) {
            Ok(false)=>{
                assert(data =~= records.flatten());assert(v1::validate(records)==Some(tab.st@));assert(ordinary(data,tab.st@));
                return Ok(tab);
            },
            Err(err)=>return Err(Error::Input(err)),
            Ok(true)=>{},
        }
        if row==usize::MAX {return Err(Error::TooManyLines);}
        row+=1;
        let ghost prior=records;
        let ghost next=records.push(record@);
        proof {assert(next.drop_last() =~= records);records.lemma_flatten_push(record@);assert(next.flatten()+src.unread() =~= data);}
        let ghost d0=d.view();
        match d.read(&record) {
            Err(msg)=>{
                if let Some(c)=d.capacity(){return Err(Error::SyntaxLimit(row,msg,c));}
                proof {refused_prefix(data,records,record@,src.unread());}
                return Err(Error::Syntax(row,msg));
            },
            Ok(None)=>{},
            Ok(Some(l))=>{
                let ghost before=e.ar;
                let ghost t=v1::decode(prior)->Some_0.1;
                proof {assert(t.push(l.v()).drop_last() =~= t);}
                let ok=tab.step(e,&l);
                proof {e.ar.ext_trans(&before,&old(e).ar);}
                if !ok {
                    if let Some(c)=e.capacity(){return Err(Error::Limit(row,c));}
                    proof {refused_prefix(data,records,record@,src.unread());}
                    return Err(Error::Refused(row));
                }
            },
        }
        proof {records=next;}
    }
}
}
