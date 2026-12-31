//! Buffered I/O and streaming decoding of ordinary trace instructions.
use super::decode::{read_header, Decoder};
use super::validate::RecordSource;
use crate::claims::*;
use crate::kernel::replay::LineX;
use holtrace_spec::{trace::{Line, Trace, syntax::Name}, v1};
use std::io::BufRead;
use vstd::string::*;
use vstd::prelude::*;

pub(crate) fn read_record(input: &mut dyn BufRead, buffer: &mut Vec<u8>) -> Result<bool,String> {
    buffer.clear();
    input.read_until(b'\n', buffer).map(|n| n != 0).map_err(|e| e.to_string())
}

verus! {

#[derive(Debug)]
pub(crate) enum DecodeError {
    Input(String),
    Header,
    Line(usize,&'static str),
    TooMany,
}

pub(crate) open spec fn decode_error(data:Seq<u8>,e:DecodeError)->bool {
    match e {
        DecodeError::Input(_) => true,
        DecodeError::TooMany => data.len()>usize::MAX,
        DecodeError::Header => forall|t:Trace| !#[trigger] v1::decodes_bytes(data,t),
        DecodeError::Line(n,_) => forall|rs:Seq<Seq<u8>>| #[trigger] v1::decode(rs) is Some && rs.flatten()==data
            ==> 1<n<=rs.len() && !super::decode::indexable(v1::decode(rs.take(n-1))->Some_0.0),
    }
}

pub(crate) struct Lines<R:RecordSource> {
    source:R,
    buffer:Vec<u8>,
    decoder:Decoder,
    pub(crate) names:Vec<Vec<u8>>,
    pub(crate) number:usize,
    data:Ghost<Seq<u8>>,
    records:Ghost<Seq<Seq<u8>>>,
    trace:Ghost<Trace>,
}

impl<R:RecordSource> Lines<R> {
    pub(crate) fn line_number(&self)->usize {self.number}
    pub(crate) closed spec fn original(&self)->Seq<u8> {self.data@}
    pub(crate) closed spec fn instructions(&self)->Trace {self.trace@}
    pub(crate) closed spec fn remaining(&self)->nat {self.source.unread().len()}
    pub(crate) fn into_names(self)->(out:Vec<Vec<u8>>)
        ensures bytes(out@)==self.recorded_names()
    {self.names}
    pub(crate) closed spec fn recorded_names(&self)->Seq<Name> {bytes(self.names@)}
    pub(crate) closed spec fn wf(&self)->bool {
        &&& self.records@.len()>0 && self.number==self.records@.len() && self.number<=self.records@.flatten().len()
        &&& v1::decode(self.records@)==Some((self.decoder.view(),self.trace@))
        &&& self.records@.flatten()+self.source.unread()==self.data@
        &&& bytes(self.names@)==v1::names_in(self.trace@)
    }

    pub(crate) fn new(mut source:R)->(r:Result<Self,DecodeError>)
        ensures r matches Ok(v) ==> v.wf() && v.original()==source.unread() && v.instructions()==seq![],
            r matches Err(e) ==> decode_error(source.unread(),e),
            r matches Err(DecodeError::Input(_)) ==> R::fallible()
    {
        let ghost original=source.unread();
        let mut b=Vec::new();
        match source.read(&mut b) {
            Ok(true)=>{}, Err(e)=>return Err(DecodeError::Input(e)),
            Ok(false)=>{
                proof {crate::proof::validation::empty_decoding(original);}
                return Err(DecodeError::Header);
            },
        }
        assert(original==b@+source.unread());
        let d=match read_header(&b) {
            Some(d)=>d, None=>{
                proof {crate::proof::validation::bad_header(b@,source.unread());}
                return Err(DecodeError::Header);
            },
        };
        proof { seq![b@].lemma_flatten_singleton(); assert(v1::decode(seq![b@])==Some((d.view(),seq![]))); }
        let ghost rs=seq![b@];
        let ghost t=Seq::<Line>::empty();
        let v=Lines {data:Ghost(original),records:Ghost(rs),trace:Ghost(t),
            buffer:b,source,decoder:d,names:Vec::new(),number:1};
        assert(bytes(v.names@) =~= seq![]);
        assert(v.wf());
        Ok(v)
    }

    pub(crate) fn next(&mut self)->(r:Result<Option<LineX>,DecodeError>)
        requires old(self).wf()
        ensures r is Ok ==> final(self).wf() && final(self).original()==old(self).original(),
            r matches Err(e) ==> decode_error(old(self).original(),e),
            r matches Err(DecodeError::Input(_)) ==> R::fallible(),
            r matches Ok(Some(l)) ==> final(self).instructions()==old(self).instructions().push(l.v())
                && final(self).remaining()<old(self).remaining(),
            r matches Ok(None) ==> final(self).instructions()==old(self).instructions() &&
                v1::decodes_bytes(old(self).original(),final(self).instructions()) && final(self).recorded_names()==v1::names_in(final(self).instructions())
    {
        loop
            invariant self.wf(),self.original()==old(self).original(),self.instructions()==old(self).instructions(),
                self.remaining()<=old(self).remaining()
            decreases self.source.unread().len()
        {
            let advanced=match self.source.read(&mut self.buffer) {Ok(ok)=>ok,Err(e)=>return Err(DecodeError::Input(e))};
            if !advanced {
                assert(self.records@.flatten() =~= self.original());
                assert(v1::decodes_bytes(self.original(),self.instructions()));
                return Ok(None);
            }
            if self.number==usize::MAX {return Err(DecodeError::TooMany);}
            self.number+=1;
            let ghost rs=self.records@;
            let ghost b=self.buffer@;
            let ghost t=self.trace@;
            let ghost prior=self.decoder.view();
            let l=match self.decoder.read(&self.buffer) {
                Ok(l)=>l, Err(e)=>{
                    assert forall|full:Seq<Seq<u8>>| #[trigger] v1::decode(full) is Some && full.flatten()==self.original()
                        implies 1<self.number<=full.len() && !super::decode::indexable(v1::decode(full.take(self.number-1))->Some_0.0) by {
                        assert(full.flatten() =~= rs.flatten()+b+self.source.unread());
                        v1::soundness::decoded_record(rs,b,self.source.unread(),full);
                        assert(full.take(self.number-1) =~= rs);
                        assert(rs.push(b).drop_last()==rs);
                        assert(v1::decode_line(prior,b) is Some);
                    }
                    return Err(DecodeError::Line(self.number,e));
                },
            };
            proof {
                rs.lemma_flatten_push(b);
                self.records=Ghost(rs.push(b));
                assert(self.records@.drop_last()==rs);
                assert(self.records@.flatten()+self.source.unread() =~= self.original());
            }
            if let Some(line)=l {
                if let LineX::Name(n,_)=&line {
                    let ghost before=bytes(self.names@);
                    self.names.push(vstd::slice::slice_to_vec(n.as_slice()));
                    assert(bytes(self.names@) =~= before.push(n@));
                }
                proof {
                    self.trace=Ghost(t.push(line.v()));
                    assert(self.trace@.drop_last()==t);
                    assert(v1::decode(self.records@)==Some((self.decoder.view(),self.trace@)));
                }
                return Ok(Some(line));
            }
        }
    }
}

fn ascii_name(name:&[u8])->(out:String)
    requires holtrace_spec::spelling::printable_name(name@)
    ensures vstd::utf8::encode_utf8(out@)==name@
{
    let mut text=String::new();
    let mut i=0;
    while i<name.len()
        invariant i<=name.len(),text@==name@.take(i as int).map_values(|b:u8| b as char)
        decreases name.len()-i
    {
        text.push(name[i] as char);
        i+=1;
        assert(text@ =~= name@.take(i as int).map_values(|b:u8| b as char));
    }
    let as_str=text.as_str();
    proof {
        assert(is_ascii(as_str)) by {
            assert forall|j:int|0<=j<text@.len() implies #[trigger] text@[j] < 128u8 as char by {
                assert(text@[j]==name@[j] as char);
            }
        }
        is_ascii_spec_bytes(as_str);
        assert(as_str.spec_bytes() =~= name@);
    }
    text
}

#[derive(Debug)]
pub(crate) enum ListError { Decode(DecodeError), Empty }

fn name_strings(names:&[Vec<u8>])->(out:Vec<String>)
    requires forall|j:int|0<=j<names.len() ==> holtrace_spec::spelling::printable_name((#[trigger] names@[j])@)
    ensures out@.map_values(|n:String|vstd::utf8::encode_utf8(n@))==bytes(names@)
{
    let mut out=Vec::<String>::new();
    let mut i=0;
    while i<names.len()
        invariant i<=names.len(),out.len()==i,
            forall|j:int|0<=j<names.len() ==> holtrace_spec::spelling::printable_name((#[trigger] names@[j])@),
            forall|j:int| 0<=j<i ==> vstd::utf8::encode_utf8((#[trigger] out@[j])@)==names@[j]@
        decreases names.len()-i
    {
        assert(holtrace_spec::spelling::printable_name(names@[i as int]@));
        out.push(ascii_name(&names[i]));
        i+=1;
    }
    assert(out@.map_values(|n:String|vstd::utf8::encode_utf8(n@)) =~= bytes(names@));
    out
}

pub(crate) fn names<R:RecordSource>(source:R)->(r:Result<Vec<String>,ListError>)
    ensures r matches Ok(ns) ==> ns.len()>0 &&
        v1::lists_names(source.unread(),ns@.map_values(|n:String|vstd::utf8::encode_utf8(n@))),
        r matches Err(ListError::Empty) ==> v1::lists_names(source.unread(),seq![]),
        r matches Err(ListError::Decode(e)) ==> decode_error(source.unread(),e),
        r matches Err(ListError::Decode(DecodeError::Input(_))) ==> R::fallible()
{
    let mut d=match Lines::new(source) {Ok(d)=>d, Err(e)=>return Err(ListError::Decode(e))};
    loop
        invariant d.wf(),d.original()==source.unread()
        decreases d.remaining()
    {
        match d.next() {
            Ok(Some(_)) => {},
            Err(e) => return Err(ListError::Decode(e)),
            Ok(None) => {
                let ghost t=d.instructions();
                assert(v1::decodes_bytes(source.unread(),t));
                assert(d.recorded_names()==v1::names_in(t));
                let ns=d.into_names();
                if ns.is_empty() {
                    assert(bytes(ns@) =~= seq![]);
                    assert(v1::lists_names(source.unread(),seq![]));
                    return Err(ListError::Empty);
                }
                proof {
                    let rs=choose|rs:Seq<Seq<u8>>| rs.flatten()==source.unread() &&
                        (#[trigger] v1::decode(rs) matches Some((_,tr)) && tr==t);
                    v1::soundness::printable_names(rs);
                    assert forall|j:int|0<=j<ns.len() implies holtrace_spec::spelling::printable_name((#[trigger] ns@[j])@)
                        by {assert(ns@[j]@==v1::names_in(t)[j]);}
                }
                let strings=name_strings(&ns);
                assert(v1::lists_names(source.unread(),strings@.map_values(|n:String|vstd::utf8::encode_utf8(n@))));
                return Ok(strings);
            },
        }
    }
}

/// List the names in ordinary records in file order, including repeats.
/// Decoding names does not require the recorded proof to succeed.
pub fn list_names<R:BufRead>(mut trace:R)->(r:Result<Vec<String>,crate::Refusal>)
    requires crate::io::validate::finite_reader(&trace)
    ensures r matches Ok(ns) ==> ns.len()>0 &&
        v1::lists_names(super::validate::reader_bytes(&trace),crate::spec::name_bytes(ns@)),
        r is Err ==> r->Err_0 is Unclear
{
    match names(super::validate::buffered(&mut trace)) {
        Ok(ns)=>Ok(ns),
        Err(e)=>Err(crate::Refusal::Unclear(list_diagnostic(e))),
    }
}

#[verifier::external_body]
fn list_diagnostic(e:ListError)->String {
    match e {ListError::Decode(e)=>e.to_string(),ListError::Empty=>"no theorem has a name".into()}
}

}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        match self {
            Self::Header=>write!(f,"not a HOLTrace 1 file"),
            Self::TooMany=>write!(f,"too many lines"),
            Self::Input(e)=>f.write_str(e),
            Self::Line(n,e)=>write!(f,"line {n}: {e}"),
        }
    }
}
