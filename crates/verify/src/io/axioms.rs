//! Compare each output axiom and the definition conclusions it uses with
//! one of the ordinary input traces.
pub(crate) mod graph;
mod known;
pub(crate) mod replay;
pub(crate) mod walk;

use self::known::Known;
use super::{print::Show,validate::*};
use crate::kernel::{replay::Tab,rules::Eng};
use crate::Refusal::{self,Differs,Unclear};
use holtrace_spec::trace::{axioms::*,state::St};
use std::io::BufRead;
use vstd::prelude::*;

verus! {

struct Check { engine:Eng, known:Known, inputs:Ghost<Seq<Seq<u8>>> }

impl Check {
    spec fn ready(&self)->bool {
        &&& self.engine.wf() && self.known.valid(&self.engine.ar)
        &&& self.inputs@.len()==self.known.states().len()
        &&& forall|i:int| 0<=i<self.inputs@.len() ==> ordinary(#[trigger] self.inputs@[i],self.known.states()[i])
    }

    fn new()->(r:Option<Self>)
        ensures r matches Some(c) && c.ready() && c.inputs@.len()==0
    {
        let engine=Eng::new()?;
        Some(Check{engine,known:Known::new(),inputs:Ghost(Seq::empty())})
    }

    fn input<R:RecordSource>(&mut self,src:R)->(r:Result<(),replay::Error>)
        requires old(self).ready()
        ensures r is Ok ==> final(self).ready() && final(self).inputs@==old(self).inputs@.push(src.unread()),
            r matches Err(e) ==> e.inconclusive() || forall|s:St| !#[trigger] ordinary(src.unread(),s),
            r matches Err(e) ==> !(e is Memory) && (e.capacity() matches Some(c) ==> c.reached()),
            r matches Err(replay::Error::Input(_)) ==> R::fallible(),
            r matches Err(replay::Error::TooManyLines) ==> src.unread().len()>usize::MAX
    {
        let tab=replay::read(&mut self.engine,src)?;
        proof {self.known.extend(&self.engine.ar,&old(self).engine.ar);}
        self.known.add(&self.engine.ar,&tab);
        proof {
            self.inputs=Ghost(old(self).inputs@.push(src.unread()));
            assert forall|i:int| 0<=i<self.inputs@.len() implies ordinary(#[trigger] self.inputs@[i],self.known.states()[i]) by {
                if i<old(self).inputs@.len() {assert(self.known.states()[i]==old(self).known.states()[i]);}
            }
        }
        Ok(())
    }

    fn output<R:RecordSource>(&mut self,src:R)->(r:Result<Option<(u32,Tab)>,replay::Error>)
        requires old(self).ready()
        ensures r matches Ok(None) ==> files(old(self).inputs@,src.unread()),
            r matches Ok(Some((id,tab))) ==> tab.tables(&final(self).engine.ar) && id<final(self).engine.ar.mv@.len() &&
                ordinary(src.unread(),tab.st@) && !supplied(old(self).known.states(),tab.st@),
            r matches Err(e) ==> e.inconclusive() || forall|s:St| !#[trigger] ordinary(src.unread(),s),
            r matches Err(e) ==> !(e is Memory) && (e.capacity() matches Some(c) ==> c.reached()),
            r matches Err(replay::Error::Input(_)) ==> R::fallible(),
            r matches Err(replay::Error::TooManyLines) ==> src.unread().len()>usize::MAX
    {
        let tab=replay::read(&mut self.engine,src)?;
        proof {self.known.extend(&self.engine.ar,&old(self).engine.ar);}
        let missing=self.known.missing(&self.engine.ar,&tab);
        match missing {
            Some(id)=>Ok(Some((id,tab))),
            None=>{assert(files(old(self).inputs@,src.unread()));Ok(None)}
        }
    }
}

#[derive(Debug)]
pub enum AxiomCheckError {
    Input(usize, AxiomReadError), Output(AxiomReadError), Missing,
}
#[derive(Debug)]
pub enum AxiomReadError { Io(String), Header, Syntax(usize,&'static str), Refused(usize), SyntaxLimit(usize,&'static str,crate::Capacity), Limit(usize,crate::Capacity), TooManyLines, Memory }

pub(crate) fn expose(e:replay::Error)->(r:AxiomReadError)
    ensures r.inconclusive()==e.inconclusive(), (r is Io) == (e is Input), (r is TooManyLines)==(e is TooManyLines),
        (r is Memory)==(e is Memory), r.capacity()==e.capacity()
{
    match e {
        replay::Error::Input(s)=>AxiomReadError::Io(s),
        replay::Error::Header=>AxiomReadError::Header,
        replay::Error::Syntax(n,s)=>AxiomReadError::Syntax(n,s),
        replay::Error::Refused(n)=>AxiomReadError::Refused(n),
        replay::Error::Limit(n,c)=>AxiomReadError::Limit(n,c),
        replay::Error::SyntaxLimit(n,msg,c)=>AxiomReadError::SyntaxLimit(n,msg,c),
        replay::Error::TooManyLines=>AxiomReadError::TooManyLines,
        replay::Error::Memory=>AxiomReadError::Memory,
    }
}

impl AxiomReadError {
    pub open spec fn capacity(&self)->Option<crate::Capacity> {
        match self {Self::Limit(_,c)|Self::SyntaxLimit(_,_,c)=>Some(*c),_=>None}
    }
    pub open spec fn inconclusive(&self)->bool {matches!(self, Self::Io(_) | Self::SyntaxLimit(..) | Self::Limit(..) | Self::TooManyLines | Self::Memory)}
}

pub open spec fn input_bytes(inputs:Seq<Vec<u8>>)->Seq<Seq<u8>> {inputs.map_values(|v:Vec<u8>|v@)}

/// Original ordinary input and output bytes; theorem names are optional.
pub fn axioms_of_bytes(inputs:&[Vec<u8>],output:&[u8])->(r:Result<(),AxiomCheckError>)
    ensures r is Ok ==> files(input_bytes(inputs@),output@),
        r matches Err(AxiomCheckError::Input(i,e)) ==> i<inputs.len() && !(e is Io || e is TooManyLines || e is Memory)
            && (e.capacity() matches Some(c) ==> c.reached()) && (e.inconclusive() || forall|s:St|!#[trigger] ordinary(inputs@[i as int]@,s)),
        r matches Err(AxiomCheckError::Output(e)) ==> !(e is Io || e is TooManyLines || e is Memory)
            && (e.capacity() matches Some(c) ==> c.reached()) && (e.inconclusive() || forall|s:St|!#[trigger] ordinary(output@,s)),
        r matches Err(AxiomCheckError::Missing) ==> !files(input_bytes(inputs@),output@)
{
    let mut cmp=match Check::new(){Some(c)=>c,None=>return Err(AxiomCheckError::Output(AxiomReadError::Memory))};
    assert(cmp.inputs@ =~= input_bytes(inputs@).take(0));
    let mut i=0usize;
    while i<inputs.len()
        invariant i<=inputs.len(),cmp.ready(),cmp.inputs@==input_bytes(inputs@).take(i as int)
        decreases inputs.len()-i
    {
        let data=&inputs[i];
        let _size=data.len();
        match cmp.input(slice(data)) {
            Ok(())=>{},Err(e)=>return Err(AxiomCheckError::Input(i,expose(e))),
        }
        assert(cmp.inputs@ =~= input_bytes(inputs@).take(i+1));
        i+=1;
    }
    assert(cmp.inputs@ =~= input_bytes(inputs@));
    let ghost states=cmp.known.states();
    let ghost prev=cmp.inputs@;
    let _size=output.len();
    match cmp.output(slice(output)) {
        Err(e)=>Err(AxiomCheckError::Output(expose(e))),
        Ok(None)=>Ok(()),
        Ok(Some((_,t)))=>{
            proof {different(prev,states,output@,t.st@);}
            Err(AxiomCheckError::Missing)
        },
    }
}

proof fn different(inputs:Seq<Seq<u8>>,ss:Seq<St>,data:Seq<u8>,t:St)
    requires ordinary(data,t),inputs.len()==ss.len(),forall|i:int|0<=i<inputs.len() ==> ordinary(#[trigger] inputs[i],ss[i]),
        !supplied(ss,t)
    ensures !files(inputs,data)
{
    if files(inputs,data) {
        let (sts,s)=choose|sts:Seq<St>,s:St| sts.len()==inputs.len() && #[trigger] ordinary(data,s) &&
            (forall|i:int|0<=i<inputs.len() ==> ordinary(#[trigger] inputs[i],sts[i])) && #[trigger] supplied(sts,s);
        holtrace_spec::v1::soundness::replay_unique(data,t,s);
        assert(ss =~= sts) by {
            assert forall|i:int|0<=i<inputs.len() implies #[trigger] ss[i]==sts[i] by {holtrace_spec::v1::soundness::replay_unique(inputs[i],ss[i],sts[i]);}
        }
    }
}
}

verus! {

/// The iterator supplies independent finite readers according to its
/// model. Iteration itself may continue indefinitely.
pub uninterp spec fn modeled_inputs<I>(inputs:&I)->bool;
uninterp spec fn modeled_iterator<I>(inputs:&I)->bool;

/// Remaining files up to the first end of iteration. An iterator that
/// continues indefinitely has no finite sequence of remaining files.
pub uninterp spec fn input_streams<I>(inputs:&I)->Option<Seq<Seq<u8>>>;
uninterp spec fn iterator_streams<I>(inputs:&I)->Option<Seq<Seq<u8>>>;

#[verifier::external_body]
fn begin<I,R>(inputs:I)->(it:I::IntoIter)
    where I:IntoIterator<Item=R>
    requires modeled_inputs(&inputs)
    ensures modeled_iterator(&it), iterator_streams(&it)==input_streams(&inputs)
{inputs.into_iter()}

#[verifier::external_body]
fn next_stream<I:Iterator>(it:&mut I)->(r:Option<I::Item>)
    requires modeled_iterator(old(it))
    ensures modeled_iterator(final(it)), r matches Some(item) ==> finite_reader(&item),
        match r {
        None=>iterator_streams(old(it))==Some(seq![]),
        Some(item)=>iterator_streams(old(it))==match iterator_streams(final(it)) {
            Some(rest)=>Some(seq![reader_bytes(&item)]+rest),
            None=>None,
        },
    }
{it.next()}

#[verifier::external_body]
fn diagnostic(e:replay::Error, input:bool)->(r:Refusal)
    ensures input || e is Memory ==> r is Unclear, !input && !(e is Memory) ==> r is Differs
{
    let prefix=if input {"input"} else {"output"};
    let text=match e {
        replay::Error::Input(s)=>s,
        replay::Error::Header=>"not a HOLTrace 1 file".into(),
        replay::Error::Syntax(n,s)=>format!("line {n}: {s}"),
        replay::Error::Refused(n)|replay::Error::Limit(n,_)|replay::Error::SyntaxLimit(n,_,_)=>format!("line {n} is refused"),
        replay::Error::TooManyLines=>"too many lines".into(),
        replay::Error::Memory=>return Unclear("no memory".into()),
    };
    if input {Unclear(format!("{prefix}: {text}"))} else {Differs(format!("{prefix}: {text}"))}
}

#[verifier::external_body]
fn missing(cmp:&Check,id:u32,tab:&Tab)->(r:Refusal)
    ensures r is Differs
{Differs(format!("no input has the axiom |- {}",Show::new(&cmp.engine.ar,tab).statement(id)))}

/// Fails unless each axiom of `output` is one of an input, where it has the
/// same meaning. The definition closure retains exact named terms.
#[verifier::exec_allows_no_decreases_clause]
pub fn axioms_of<I,R,O>(inputs:I,output:O)->(r:Result<(),Refusal>)
    where I:IntoIterator<Item=R>, R:BufRead, O:BufRead
    requires modeled_inputs(&inputs),finite_reader(&output)
    ensures r is Ok ==> (input_streams(&inputs) matches Some(all) && files(all,reader_bytes(&output)))
{
    let mut it=begin(inputs);
    let ghost all=input_streams(&inputs);
    let mut cmp=match Check::new(){Some(c)=>c,None=>{assert(false);return Err(diagnostic(replay::Error::Memory,true));}};

    loop
        invariant cmp.ready(), modeled_iterator(&it), finite_reader(&output), all==input_streams(&inputs),
            match iterator_streams(&it) { Some(rest)=>all==Some(cmp.inputs@+rest), None=>all is None }
    {
        let mut item=match next_stream(&mut it) {
            None=>{
                assert(all==Some(cmp.inputs@));
                let mut reader=output;
                let stream=buffered(&mut reader);
                assert(stream.unread()==reader_bytes(&output));
                return match cmp.output(stream) {
                    Ok(None)=>{assert(files(all->Some_0,reader_bytes(&output)));Ok(())},
                    Ok(Some((n,t)))=>Err(missing(&cmp,n,&t)),
                    Err(e)=>Err(diagnostic(e,false)),
                };
            },
            Some(reader)=>reader,
        };
        let ghost prior=cmp.inputs@;
        let ghost data=reader_bytes(&item);
        match cmp.input(buffered(&mut item)) {
            Ok(())=>{proof { if let Some(rest)=iterator_streams(&it) {
                assert(prior+(seq![data]+rest) =~= cmp.inputs@+rest);
            }}},
            Err(e)=>return Err(diagnostic(e,true)),
        }
    }
}
}
