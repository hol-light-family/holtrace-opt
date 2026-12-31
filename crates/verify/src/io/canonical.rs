//! Convert an ordinary proof to the fully explicit compact file.
pub(crate) mod refusal;
mod spelling;
mod write;
use super::{decode::*,validate::*};
use crate::spec::conversion::*;
use crate::claims::validate::{Single,ReadError};
use crate::kernel::{arena::*,replay::*};
use holtrace_spec::{compact::{self as model,explicit,wire,file,machine},conversion,trace,trace::{state::St,claims::*},v1};
use holtrace_spec::conversion::lossless::*;
use std::collections::HashSet;
use vstd::prelude::*;
use vstd::string::*;

verus! {

#[derive(Debug)]
pub enum CanonicalError {
    Header,
    Record(usize,ReadError),
    FieldTooLarge(usize),
}

fn repeated(ps:&Vec<(u32,u32)>,tab:&Tab,a:&Arena)->(out:bool)
    requires a.wf(),tab.tables(a)
    ensures (forall|i:int|0<=i<ps.len() ==> (#[trigger] ps@[i]).0<tab.tms.len())
        ==> out==!nat2(ps@).map_values(|p:(nat,nat)| tab.st@.tms[p.0 as int]).no_duplicates()
{
    broadcast use vstd::std_specs::hash::group_hash_axioms;
    let ghost keys = nat2(ps@).map_values(|p:(nat,nat)| tab.st@.tms[p.0 as int]);
    let ghost ids = ps@.map_values(|p:(u32,u32)| tab.tms@[p.0 as int]);
    let mut seen = HashSet::<u32>::new();
    let mut i = 0usize;
    while i < ps.len()
        invariant
            i <= ps.len(), a.wf(), tab.tables(a), vstd::std_specs::hash::hash_set_wf(&seen),
            ids == ps@.map_values(|p:(u32,u32)| tab.tms@[p.0 as int]),
            keys == nat2(ps@).map_values(|p:(nat,nat)| tab.st@.tms[p.0 as int]),
            forall|k:u32| seen@.contains(k) <==> exists|j:int| 0<=j<i && #[trigger] ids[j]==k,
            forall|j:int| 0<=j<i ==> (#[trigger] ids[j]) < a.mv@.len() && keys[j]==a.mv@[ids[j] as int],
            forall|j:int,z:int| 0<=z<j<i ==> #[trigger] keys[j] != #[trigger] keys[z],
        decreases ps.len()-i
    {
        let row = ps[i].0 as usize;
        if row >= tab.tms.len() { return false; }
        let id = tab.tms[row];
        let ghost prior = seen@;
        assert(ids[i as int] == id && keys[i as int] == a.mv@[id as int]);
        if !seen.insert(id) {
            proof {
                let j = choose|j:int| 0<=j<i && #[trigger] ids[j]==id;
                assert(keys[j]==keys[i as int] && !keys.no_duplicates());
            }
            return true;
        }
        assert forall|k:u32| seen@.contains(k) <==> exists|j:int| 0<=j<=i && #[trigger] ids[j]==k by {
            if k==id {assert(ids[i as int]==k);}
        }
        assert forall|j:int| 0<=j<i implies #[trigger] keys[j]!=keys[i as int] by {
            assert(prior.contains(ids[j]));
            a.inj(id as int,ids[j] as int);
        }
        i+=1;
    }
    false
}

fn header()->(out:Vec<u8>)
    ensures out@==model::file_bytes(seq![])
{
    let mut out=vstd::slice::slice_to_vec(wire::HEADER.as_bytes());
    out.push(b'0');out.push(b'\n');
    proof {
        let f=explicit::file(seq![]);
        assert(f.commands.map_values(|c:wire::Command|model::write::body(c).push(10u8)) =~= seq![]);
        assert(holtrace_spec::spelling::base32(0)==seq![b'0']);
        assert(model::write::lines(f)==seq![out@]) by {
            assert(out@ =~= (wire::HEADER.spec_bytes()+seq![b'0']).push(10u8));
        }
        seq![out@].lemma_flatten_singleton();
    }
    out
}

proof fn appended(rs:Seq<model::Record>,r:model::Record,s:St)
    requires model::replay(rs)==Some(s)
    ensures model::file_bytes(rs.push(r))==model::file_bytes(rs)+model::write::body(explicit::command_in(s,r)).push(10u8),
        model::writable_file(rs) && model::write::writable(explicit::command_in(s,r)) ==> model::writable_file(rs.push(r))
{
    let c=explicit::command_in(s,r);
    assert(rs.push(r).drop_last() =~= rs);
    let cmds=explicit::file(rs).commands;
    let body=|q:wire::Command|model::write::body(q).push(10u8);
    assert(cmds.push(c).map_values(body) =~= cmds.map_values(body).push(body(c)));
    assert(model::write::lines(explicit::file(rs.push(r))) =~= model::write::lines(explicit::file(rs)).push(body(c)));
    model::write::lines(explicit::file(rs)).lemma_flatten_push(body(c));
    assert forall|i:int| 0<=i<cmds.len()+1 && model::writable_file(rs) && model::write::writable(c) implies
        model::write::writable(#[trigger] cmds.push(c)[i]) by {if i<cmds.len(){assert(cmds.push(c)[i]==cmds[i]);}}
}

spec fn prefix(d:v1::State,t:trace::Trace,out:Seq<u8>,records:Seq<Seq<u8>>)->bool {
    &&& records.len()>0 && v1::decode(records)==Some((d,t)) && v1::validate(records) is Some
    &&& model::replay(model::encode(t))==v1::validate(records)
    &&& out==model::file_bytes(model::encode(t)) && model::writable_file(model::encode(t))
}

fn ordered(l:&LineX,s:&Single,row:usize)->(r:Result<bool,CanonicalError>)
    ensures r is Err ==> (r matches Err(CanonicalError::FieldTooLarge(i)) && i==row && wide_field(l.v())),
        r matches Ok(b) ==> write::bounded(*l) &&
        (trace::step(trace::replay(s.trace())->Some_0,l.v()) is Some ==>
            (model::explicit(l.v()) matches Some(q) ==> b==explicit::ordered(trace::replay(s.trace())->Some_0,q)))
{
    match l {
        LineX::Inst(_,ps)=>{
            if ps.len()>u32::MAX as usize{return Err(CanonicalError::FieldTooLarge(row));}
            let (tab,a)=s.tables();
            let answer=repeated(ps,tab,a);
            proof {
                let st=tab.st@;
                if trace::step(st,l.v()) is Some {
                    let r=choose|r:trace::syntax::Thm| #[trigger] trace::inference_result(st,l.v(),r);
                    assert(trace::inference_result(st,l.v(),r));
                    assert forall|i:int| 0<=i<ps.len() implies (#[trigger] ps@[i]).0<tab.tms.len() by {
                        assert(nat2(ps@)[i].0<st.tms.len());
                    }
                }
            }
            Ok(answer)
        },
        LineX::InstType(_,ps)=>{if ps.len()>u32::MAX as usize {Err(CanonicalError::FieldTooLarge(row))} else {Ok(false)}},
        LineX::TyApp(_,ys)=>{if ys.len()>u32::MAX as usize {Err(CanonicalError::FieldTooLarge(row))} else {Ok(false)}},
        _=>Ok(false),
    }
}

fn read_record(d:&mut Decoder,s:Single,bytes:&[u8],out:&mut Vec<u8>,row:usize,Ghost(records):Ghost<Seq<Seq<u8>>>)
    -> (res:Result<Single,CanonicalError>)
    requires prefix(old(d).view(),s.trace(),old(out)@,records)
    ensures res matches Ok(next) ==> prefix(final(d).view(),next.trace(),final(out)@,records.push(bytes@)),
        res matches Err(e) ==> match e {
            CanonicalError::Record(_,ReadError::Limit(c))=>c.reached(),
            CanonicalError::FieldTooLarge(i)=>i==row && (v1::decode_line(old(d).view(),bytes@) matches Some(Some(l)) && wide_field(l)),
            _=>v1::validate(records.push(bytes@)) is None,
        }
{
    hide(trace::step);hide(model::file_bytes);hide(model::writable_file);hide(explicit::ordered);
    let ghost t=s.trace();
    let ghost st=v1::validate(records)->Some_0;
    let ghost rs=model::encode(t);
    let ghost next=records.push(bytes@);
    assert(next.drop_last() =~= records);
    match d.read(bytes) {
        Err(e)=>{
            let reason=if let Some(c)=d.capacity(){ReadError::Limit(c)}else{ReadError::Syntax(e)};
            Err(CanonicalError::Record(row,reason))
        },
        Ok(None)=>Ok(s),
        Ok(Some(l))=>{
            let order=ordered(&l,&s,row)?;
            let ghost ext=t.push(l.v());
            assert(ext.drop_last() =~= t);
            let saved=match s.read_ref(&l){Ok(q)=>q,Err(e)=>return Err(CanonicalError::Record(row,e))};
            assert(v1::decode(next)==Some((d.view(),ext)));
            assert(v1::validate(next) is Some);
            proof {
                conversion::v1_has_compact_proof(next);
                if let Some(q) = model::explicit(l.v()) {
                    spelling::writable(old(d).view(), bytes@, l, st, q);
                    appended(rs, q, st);
                }
            }
            write::record(&l, order, out, Ghost(st));
            Ok(saved)
        }
    }
}

proof fn start_prefix(h:Seq<u8>,d:v1::State)
    requires v1::header(h) matches Some(m) && d==v1::initial(m)
    ensures prefix(d,seq![],model::file_bytes(seq![]),seq![h])
{
    assert(explicit::file(seq![]).commands.len()==0);
}

proof fn finish(records:Seq<Seq<u8>>,d:v1::State,t:trace::Trace,b:Seq<u8>)
    requires prefix(d,t,b,records)
    ensures canonical_conversion(records.flatten(),b)
{
    conversion::encode::v1_has_full_compact_proof(records);
    let f=explicit::file(model::encode(t));
    let end=machine::kernel(file::evaluate(f,2)->Some_0);
    assert(file::validates(b,end));
    assert(canonical_conversion(records.flatten(),b));
}

/// Read either ordinary header and replay every source record, including claims.
/// The returned bytes use absolute references and number each proved theorem.
pub fn canonical_compact_bytes(src:&[u8])->(r:Result<Vec<u8>,CanonicalError>)
    ensures canonical_result(src@, r)
{
    hide(prefix);hide(canonical_conversion);hide(v1::decode_line);
    let _length=src.len();
    let mut source=slice(src);
    let mut bytes=Vec::new();
    match source.read(&mut bytes){
        Ok(true) => {},
        _ => {
            proof {assert forall|rs:Seq<Seq<u8>>| #[trigger] v1::validate(rs) is Some implies rs.flatten()!=src@ by {refusal::nonempty(rs);}}
            return Err(CanonicalError::Header);
        }
    }
    let mut decoder = match read_header(&bytes) {
        Some(d) => d,
        None => {
        proof {
            assert forall|rs:Seq<Seq<u8>>| #[trigger] v1::validate(rs) is Some && rs.flatten()==src@ implies false by {
                refusal::record_prefix(seq![],bytes@,source.unread(),rs);
            }
        }
        return Err(CanonicalError::Header);
    }};
    let mut single = match Single::start() {
        Some(single) => single,
        None => unreachable!(),
    };
    let mut out=header();
    let ghost mut records=seq![bytes@];
    proof {records.lemma_flatten_singleton();start_prefix(bytes@,decoder.view());assert(model::encode(single.trace())==seq![]);}
    let mut row=1usize;
    loop
        invariant records.len()>0,records.len()==row, row<=records.flatten().len(),src@.len()<=usize::MAX,
            src@==records.flatten()+source.unread(),prefix(decoder.view(),single.trace(),out@,records)
        decreases source.unread().len()
    {
        match source.read(&mut bytes) {
            Ok(true) => {},
            Ok(false) => {
                proof {
                    assert(src@ =~= records.flatten());
                    finish(records, decoder.view(), single.trace(), out@);
                }
                return Ok(out);
            },
            Err(_) => { assert(false); return Err(CanonicalError::Header); },
        }
        assert(src@.len()==records.flatten().len()+bytes@.len()+source.unread().len());
        assert(bytes@.len()>0 && row+1<=src@.len()<=usize::MAX);
        row+=1;
        let ghost next=records.push(bytes@);
        proof {records.lemma_flatten_push(bytes@);assert(next.flatten()+source.unread() =~= src@);}
        let ghost d=decoder.view();
        single=match read_record(&mut decoder,single,&bytes,&mut out,row,Ghost(records)){
            Ok(s)=>s,
            Err(e)=>{
                proof {
                    reveal(prefix);
                    assert forall|rs:Seq<Seq<u8>>| #[trigger] v1::validate(rs) is Some && rs.flatten()==src@ implies conversion_limit(e,rs) by {
                        refusal::record_prefix(records,bytes@,source.unread(),rs);
                        assert(rs.take(row-1) =~= records);
                        assert(rs[row-1]==bytes@);
                    }
                }
                return Err(e);
            },
        };
        proof {records=next;}
    }
}
}

impl std::fmt::Display for CanonicalError {
    fn fmt(&self, f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        match self {
            Self::Header => write!(f,"unrecognized HOLTrace 1 header"),
            Self::Record(n,ReadError::Syntax(e)) => write!(f,"line {n}: {e}"),
            Self::Record(n,ReadError::Inference) => write!(f,"line {n}: invalid inference or declaration"),
            Self::Record(n,ReadError::Limit(c)) => write!(f,"line {n}: checker capacity reached ({c})"),
            Self::FieldTooLarge(n) => write!(f,"line {n}: operand count exceeds the compact 32-bit limit"),
        }
    }
}
