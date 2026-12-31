//! Direct validation of compact bytes with the verified kernel.
use crate::claims::tables::*;
use crate::claims::validate::NameError;
use crate::compact::{decode,input};
use crate::compact::execute::Checker;
pub use crate::compact::expand::{Rows as OrdinaryRows,WriteError as OrdinaryWriteError};
use crate::io::print::Valid;
use crate::spec::*;
use crate::proof::compact_file::*;
use crate::io::validate::RecordSource;
use holtrace_spec::compact::{eval,file,goals::Goal,lemma,machine,wire};
use holtrace_spec::trace::{claims::*,state::*,syntax::Name};
use holtrace_spec::spelling::read::*;
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub enum CompactValidationError {
    Header(&'static str),
    Input(String),
    Syntax(usize,usize,&'static str),
    Capacity(usize,crate::Capacity),
    Checker(usize,&'static str),
    Names(NameError),
    TooManyLines,
}

impl CompactValidationError {
    pub open spec fn inconclusive(&self) -> bool {
        self is Input || self is TooManyLines || self is Capacity
    }
}

/// Every command reads its own LF-terminated record. `header` was read by
/// the format dispatcher, so the source starts at the first command.
pub(crate) fn check_after_header<R:RecordSource>(source:R,header:Vec<u8>,names:&[Vec<u8>])
    -> (out:Result<Valid,CompactValidationError>)
    requires header.len()>0, lf_record(header@) || (source.unread().len()==0 && header@.last()!=10)
    ensures out matches Ok(v) ==> compact_result(header@+source.unread(),bytes(names@),v),
        out matches Err(e) ==> compact_error(header@+source.unread(),bytes(names@),e),
        out matches Err(CompactValidationError::Input(_)) ==> R::fallible()
{
    let ghost data=header@+source.unread();
    let checker=replay_after_header(source,header,Ghost(bytes(names@)),false)?;
    let ghost output=machine::kernel(checker.state());
    match checker.finish(names) {
        Ok(v)=>{
            assert(exists|s:St| #[trigger] file::accepts_bytes(data,bytes(names@),s) && st_claims(s)==v.claims()
                && s==(St{ tys:s.tys,tms:s.tms,..v.state() })) by {
                assert(file::accepts_bytes(data,bytes(names@),output));
            }
            assert(compact_result(data,bytes(names@),v));
            Ok(v)
        },
        Err(e)=>{
            proof {
                assert forall|s:St| !#[trigger] file::accepts_bytes(data,bytes(names@),s) by {
                    if file::accepts_bytes(data,bytes(names@),s) {
                        holtrace_spec::compact::fuel::unique(data,s,output);
                    }
                }
            }
            Err(CompactValidationError::Names(e))
        },
    }
}

/// Evaluate the bytes once. Expansion records the kernel steps needed
/// to write an ordinary trace, while plain validation only keeps the tables.
fn replay_after_header<R:RecordSource>(source:R,header:Vec<u8>,Ghost(names):Ghost<Seq<Name>>,record_steps:bool)
    ->(out:Result<Checker,CompactValidationError>)
    requires header.len()>0, lf_record(header@) || (source.unread().len()==0 && header@.last()!=10)
    ensures out matches Ok(k) ==> k.wf() && k.recording()==record_steps && file::validates(header@+source.unread(),machine::kernel(k.state())),
        out matches Err(e) ==> compact_error(header@+source.unread(),names,e) && !(e is Names),
        out matches Err(CompactValidationError::Input(_)) ==> R::fallible()
{
    hide(file::line); hide(file::commands); hide(machine::kernel); hide(machine::records);
    hide(eval::expression); hide(lemma::family); hide(lemma::find);
    hide(holtrace_spec::trace::claims::justifies); hide(holtrace_spec::trace::claims::st_claims);
    let ghost data=header@+source.unread();
    let size=match decode::header(&header) {Ok(n)=>n,Err(e)=>{
        proof {
            assert(seq![header@].drop_last() =~= Seq::<Seq<u8>>::empty());
            rejected_record(seq![],header@,source.unread(),data);
        }
        return Err(CompactValidationError::Header(e));
    }};
    let initialized=if record_steps {Checker::start_expanding(size)} else {Checker::start(size)};
    let mut checker=match initialized {Some(c)=>c,None=>return Err(CompactValidationError::Checker(1,"the kernel could not initialize"))};
    let ghost mut records=seq![header@];
    let ghost mut parsed=wire::File{recent:size as nat,commands:seq![]};
    let ghost mut fuel=0nat;
    proof {
        seq![header@].lemma_flatten_singleton();
        assert(evaluates(parsed,checker.state(),0)) by {reveal(file::commands);}
    }
    let mut stream=source;
    let mut record=header;
    let mut tokens=Vec::new();
    let mut line=Vec::new();
    let mut number=1usize;
    loop
        invariant checker.recording()==record_steps, checker.wf(), evaluates(parsed,checker.state(),fuel),
            wire::decode(records)==Some(parsed), records.len()>0, number==records.len(),
            records.flatten()+stream.unread()==data, data==header@+source.unread(),
            number<=records.flatten().len(),
            forall|i:int| 0<=i<records.len() ==> lf_record(#[trigger] records[i]),
        decreases stream.unread().len()
    {
        match stream.read(&mut record) {
            Ok(false)=>{
                proof {
                    assert(records.flatten() =~= data);
                    assert(wire::parses(data,parsed));
                    assert(file::evaluate(parsed,fuel)==Some(checker.state()));
                    assert(file::validates(data,machine::kernel(checker.state())));
                }
                return Ok(checker);
            },
            Err(e)=>return Err(CompactValidationError::Input(e)),
            Ok(true)=>{},
        }
        if number==usize::MAX {return Err(CompactValidationError::TooManyLines);}
        number+=1;
        let mut pos=0;
        let cmd=match decode::command(&record,&mut tokens,&mut line,&mut pos) {
            Ok(c)=>c,Err(e)=>{
                proof {
                    assert(records.push(record@).drop_last()==records);
                    assert((records.flatten()+record@)+stream.unread() =~= records.flatten()+(record@+stream.unread()));
                    rejected_record(records,record@,stream.unread(),data);
                }
                return Err(CompactValidationError::Syntax(number,pos,e));
            }
        };
        let ghost c=cmd.value(input::symbols(line@));
        let ghost before=checker.state();
        if let Err(e)=checker.step(cmd,&line) {
            if let Some(c)=checker.capacity() { return Err(CompactValidationError::Capacity(number,c)); }
            proof {
                let w = choose|w:nat| #[trigger] refused(before,c,w);
                let rs = records.push(record@);
                records.lemma_flatten_push(record@);
                assert(rs.drop_last()==records);
                assert(rs.flatten().is_prefix_of(data));
                rejected_command(rs,parsed,c,data,before,fuel,w);
            }
            return Err(CompactValidationError::Checker(number,e));
        }
        proof {
            let bound=choose|n:nat| #[trigger] step_from(before,c,checker.state(),n);
            push(parsed,before,fuel,c,checker.state(),bound);
            fuel=if fuel>=bound {fuel} else {bound};
            records.lemma_flatten_push(record@);
            assert(records.push(record@).drop_last() == records);
            assert forall|i:int| 0<=i<records.len()+1 implies lf_record(#[trigger] records.push(record@)[i]) by {
                if i<records.len(){assert(records.push(record@)[i]==records[i]);}
            }
            records=records.push(record@);
            parsed=wire::File{commands:parsed.commands.push(c),..parsed};
            assert(wire::decode(records)==Some(parsed));
        }
    }
}

/// Direct compact validation from a finite byte slice. A successful result
/// has the named statements and declarations of an evaluation of these bytes.
pub fn validate_compact_bytes(data:&[u8],names:&[Vec<u8>])->(out:Result<Valid,CompactValidationError>)
    ensures compact_validation_result(data@,bytes(names@),out),
        !(out matches Err(CompactValidationError::Capacity(..))) ==>
            (out is Ok <==> exists|s:St| #[trigger] file::accepts_bytes(data@,bytes(names@),s)),
        out matches Err(e) ==> compact_error(data@,bytes(names@),e),
        !(out matches Err(CompactValidationError::Input(_))),
        !(out matches Err(CompactValidationError::TooManyLines))
{
    let _len=data.len();
    let mut source=crate::io::validate::slice(data);
    let mut header=Vec::new();
    match source.read(&mut header) {
        Ok(true)=>check_after_header(source,header,names),
        Ok(false)=>{
            assert forall|f:wire::File| !#[trigger] wire::parses(data@,f) by {
                if wire::parses(data@,f) {wire::parsed_ends_in_lf(data@,f);}
            }
            Err(CompactValidationError::Header("not a HOLTrace-c file: unknown first line"))
        },
        Err(e)=>Err(CompactValidationError::Input(e)),
    }
}

/// The source bytes determine all declarations and named sequents in the
/// resulting ordinary file. The header selects explicit or implicit claims.
pub fn expand_compact_bytes(data:&[u8],claimed:bool)->(r:Result<Vec<u8>,ExpandError>)
    ensures expansion_result(data@,claimed,r)
{
    let _len=data.len();
    let mut source=crate::io::validate::slice(data);
    let mut header=Vec::new();
    match source.read(&mut header) {
        Ok(false)=>{
            assert forall|f:wire::File| !#[trigger] wire::parses(data@,f) by {
                if wire::parses(data@,f) {wire::parsed_ends_in_lf(data@,f);}
            }
            return Err(ExpandError::Compact(CompactValidationError::Header("not a HOLTrace-c file")));
        },
        Err(e)=>return Err(ExpandError::Compact(CompactValidationError::Input(e))),
        Ok(true)=>{},
    }
    let ghost ns=Seq::<Name>::empty();
    let k=match replay_after_header(source,header,Ghost(ns),true) {
        Ok(k)=>k, Err(e)=>{
            assert(compact_error(data@,ns,e));
            assert(!(e is Input) && !(e is TooManyLines) && !(e is Names));
            return Err(ExpandError::Compact(e));
        },
    };
    let ghost s=machine::kernel(k.state());
    let b=match k.ordinary(claimed) {
        Ok(b)=>b,Err(e)=>{
            proof {
                use holtrace_spec::conversion::file::*;
                if e is Name && can_spell_expansion(data@,claimed) {
                    let t=choose|t:St| #[trigger] file::validates(data@,t) && expansion_names(t,claimed);
                    holtrace_spec::compact::fuel::unique(data@,s,t);
                }
            }
            return Err(ExpandError::Writer(e));
        }
    };
    proof {
        let rs=choose|rs:Seq<Seq<u8>>| rs.len()>0 && rs[0]==holtrace_spec::v1::header_bytes(claimed)
            && rs.flatten()==b@ && (#[trigger] holtrace_spec::v1::validate(rs) matches Some(t) &&
                t==(St{tys:t.tys,tms:t.tms,..s}));
        let t=holtrace_spec::v1::validate(rs)->Some_0;
        holtrace_spec::conversion::lossless::syntax_tables(t,s);
        assert(holtrace_spec::v1::replays_bytes(b@,t));
        assert(holtrace_spec::conversion::lossless::converts(b@,data@));
        holtrace_spec::conversion::file::written_expansion(data@,b@,claimed,s);
        reveal(Seq::flatten);
        assert(rs[0].is_prefix_of(b@));
    }
    Ok(b)
}

#[derive(Debug)]
pub enum ExpandError { Compact(CompactValidationError), Writer(OrdinaryWriteError) }

}

impl std::fmt::Display for ExpandError {
    fn fmt(&self, f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        match self {
            Self::Compact(CompactValidationError::Header(message))=>f.write_str(message),
            Self::Compact(CompactValidationError::Syntax(line,pos,message))=>
                write!(f,"line {line}, column {}: {message}",pos.saturating_add(1)),
            Self::Compact(CompactValidationError::Capacity(line,c))=>write!(f,"line {line}: checker capacity reached ({c})"),
            Self::Compact(CompactValidationError::Checker(line,message))=>write!(f,"line {line}: {message}"),
            Self::Compact(CompactValidationError::Input(message))=>f.write_str(message),
            Self::Compact(CompactValidationError::TooManyLines)=>f.write_str("too many lines"),
            Self::Compact(CompactValidationError::Names(_))=>f.write_str("required theorem name missing"),
            Self::Writer(OrdinaryWriteError::Name{bytes,delimited})=>{
                let field=if *delimited {"delimited"} else {"final"};
                write!(f,"ordinary {field} name field cannot spell {:?}",String::from_utf8_lossy(bytes))
            },
            Self::Writer(OrdinaryWriteError::Capacity{rows,count})=>
                write!(f,"ordinary {rows:?} table has reached {count} rows"),
        }
    }
}

impl CompactValidationError {
    pub(crate) fn message(self,names:&[String])->String {
        match self {
            Self::Header(s)=>s.into(), Self::Input(e)=>e,
            Self::Syntax(n,p,e)=>format!("line {n}, column {}: {e}",p.saturating_add(1)),
            Self::Capacity(n,c)=>format!("line {n}: checker capacity reached ({c})"),
            Self::Checker(n,e)=>format!("line {n}: {e}"),
            Self::TooManyLines=>"too many lines".into(),
            Self::Names(NameError::Missing(i))=>match names.get(i) {Some(name)=>format!("the trace has no theorem named {name}"),None=>"the trace has no requested theorem".into()},
            Self::Names(NameError::Empty)=>"no theorem has a name".into(),
        }
    }
}
