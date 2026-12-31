//! Whole-file validation from a finite byte source.
use crate::claims::tables::*;
use crate::claims::validate::{File, NameError, ReadError};
use crate::io::print::Valid;
use crate::spec::*;
use crate::proof::validation::*;
use crate::kernel::replay::Tab;
use crate::kernel::rules::Eng;
use holtrace_spec::hol::Decl;
use holtrace_spec::trace::claims::*;
use holtrace_spec::trace::state::St;
use holtrace_spec::trace::syntax::Name;
use holtrace_spec::v1;
use vstd::prelude::*;

verus! {

/// A read can fail. Successful reads return the next LF-delimited record,
/// including its delimiter, or the final unterminated suffix.
pub(crate) trait RecordSource {
    spec fn unread(&self) -> Seq<u8>;
    spec fn fallible() -> bool;

    fn read(&mut self, record: &mut Vec<u8>) -> (r: Result<bool, String>)
        ensures match r {
            Ok(true) => {
                &&& final(record)@.len() > 0
                &&& old(self).unread() == final(record)@ + final(self).unread()
                &&& v1::lf_record(final(record)@) ||
                    (final(self).unread().len() == 0 && final(record)@.last() != 10)
            },
            Ok(false) => old(self).unread().len() == 0 && final(self).unread().len() == 0,
            Err(_) => Self::fallible(),
        };
}

pub(crate) struct Slice<'a> { data: &'a [u8] }
pub(crate) fn slice(data:&[u8])->(r:Slice<'_>)
    ensures r.unread()==data@
{Slice{data}}
impl RecordSource for Slice<'_> {
    closed spec fn unread(&self) -> Seq<u8> { self.data@ }
    open spec fn fallible() -> bool { false }

    fn read(&mut self, record: &mut Vec<u8>) -> (r: Result<bool, String>) {
        if self.data.is_empty() { return Ok(false); }
        let data = self.data;
        let mut end = 0;
        while end < data.len() && data[end] != b'\n'
            invariant end <= data.len(), forall|i: int| 0 <= i<end ==> #[trigger] data@[i] != 10
            decreases data.len()-end
        { end += 1; }
        let ghost payload_end = end as int;
        if end < data.len() { end += 1; }
        record.clear();
        record.extend_from_slice(&data[..end]);
        self.data = &data[end..];
        assert(data@ =~= record@ + self.data@);
        assert forall|i: int| 0 <= i<record@.len()-1 implies #[trigger] record@[i] != 10 by {
            assert(record@[i] == data@[i]);
        }
        proof {
            if payload_end<data.len() { assert(record@.last() == data@[payload_end]); }
            else { assert(record@.last() == data@[data.len()-1]); }
        }
        Ok(true)
    }
}

/// The library I/O boundary. `read_until` supplies the next bytes through LF,
/// or through EOF for a truncated final record. The checker handles that
/// truncation, counts records, and validates their contents.
#[verifier::external_body]
pub(crate) struct Buffered<'a> { input: &'a mut dyn std::io::BufRead }

#[verifier::external_trait_specification]
trait ReadSpec {type ExternalTraitSpecificationFor:std::io::Read;}
#[verifier::external_trait_specification]
trait BufReadSpec:std::io::Read {type ExternalTraitSpecificationFor:std::io::BufRead;}

/// The reader supplies a fixed finite file. Its position may advance only
/// through this reader, including while other inputs are being read.
/// Buffered APIs require this I/O assumption when referring to original
/// bytes. The byte-slice entry points have no corresponding precondition.
pub uninterp spec fn finite_reader<R>(reader:&R)->bool;
/// Remaining bytes of a reader satisfying `finite_reader`.
pub uninterp spec fn reader_bytes<R>(reader:&R)->Seq<u8>;
#[verifier::external_body]
pub(crate) fn buffered<R:std::io::BufRead>(reader:&mut R)->(src:Buffered<'_>)
    requires finite_reader(old(reader))
    ensures src.unread()==reader_bytes(old(reader))
{Buffered{input:reader}}

uninterp spec fn buffered_bytes(input: &Buffered) -> Seq<u8>;

impl RecordSource for Buffered<'_> {
    closed spec fn unread(&self) -> Seq<u8> { buffered_bytes(self) }
    open spec fn fallible() -> bool { true }

    #[verifier::external_body]
    fn read(&mut self, record: &mut Vec<u8>) -> Result<bool, String> {
        crate::io::read::read_record(self.input, record)
    }
}

/// Diagnostics distinguish a refused proof from capacity and input errors.
#[derive(Debug)]
pub enum ValidationError {
    Input(String),
    Header(&'static str),
    Record(usize, ReadError),
    Names(NameError),
    TooManyLines,
}

impl ValidationError {
    pub open spec fn inconclusive(&self) -> bool {
        matches!(self, Self::Input(_) | Self::Record(_, ReadError::Limit(_)) | Self::TooManyLines)
    }
}

impl Valid {
    #[verifier::type_invariant]
    pub(crate) open spec fn wf(&self) -> bool {
        self.e.ar.wire@ && self.e.wf() && self.tab.tables(&self.e.ar) && self.tab.sound()
    }

    pub(crate) fn from_tables(e: Eng, tab: Tab) -> (v: Valid)
        requires e.ar.wire@, e.wf(), tab.tables(&e.ar), tab.sound()
        ensures v.state() == tab.st@, v.claims() == claims(&tab, &e.ar), v.declarations() == tab.decls@
    { Valid { e, tab } }

    pub closed spec fn state(&self) -> St { self.tab.st@ }
    pub(crate) proof fn table_state(&self)
        ensures self.state()==self.tab.st@
    {}

    pub closed spec fn claims(&self) -> Claims { claims(&self.tab, &self.e.ar) }
    pub closed spec fn declarations(&self) -> Seq<Decl> { self.tab.decls@ }
}

pub(crate) fn check<R: RecordSource>(source: R, names: &[Vec<u8>]) -> (r: Result<Valid, ValidationError>)
    ensures validation_result(source.unread(), bytes(names@), r),
        r matches Err(ValidationError::Input(_)) ==> R::fallible(),
        r matches Err(ValidationError::TooManyLines) ==> source.unread().len() > usize::MAX,
        r matches Err(ValidationError::Names(NameError::Missing(i))) ==> i < names.len(),
{
    let ghost data = source.unread();
    let ghost ns = bytes(names@);
    let mut stream = source;
    let mut record = Vec::new();
    match stream.read(&mut record) {
        Err(e) => return Err(ValidationError::Input(e)),
        Ok(false) => {
            proof { empty_ordinary(data, ns); }
            return Err(ValidationError::Header("not a HOLTrace 1 file"));
        },
        Ok(true) => {},
    }
    check_after_header(stream,record,names)
}

/// Continue ordinary replay with the first record already consumed. Both
/// format dispatch and the ordinary slice entry call this record loop.
pub(crate) fn check_after_header<R:RecordSource>(source:R, header:Vec<u8>,names:&[Vec<u8>])
    -> (r:Result<Valid,ValidationError>)
    requires header.len()>0, v1::lf_record(header@) || (source.unread().len()==0 && header@.last()!=10)
    ensures validation_result(header@+source.unread(),bytes(names@),r),
        r matches Err(ValidationError::Input(_)) ==> R::fallible(),
        r matches Err(ValidationError::TooManyLines) ==> header@.len()+source.unread().len()>usize::MAX,
        r matches Err(ValidationError::Names(NameError::Missing(i))) ==> i<names.len(),
{
    let ghost data=header@+source.unread();
    let file=match records_after_header(source,header) {
        Ok(f)=>f,
        Err(e)=>{
            proof {
                if !e.inconclusive() {
                    assert forall|s:St| !#[trigger] v1::accepts_bytes(data,bytes(names@),s) by {
                        if v1::accepts_bytes(data,bytes(names@),s) {
                            v1::soundness::accepted_replays(data,bytes(names@),s);
                        }
                    }
                }
            }
            return Err(e);
        }
    };
    match file.finish(names) {
        Ok((e,tab))=>Ok(Valid::from_tables(e,tab)),
        Err(e)=>Err(ValidationError::Names(e)),
    }
}

/// Consume the records before applying the caller's theorem-name policy.
fn records_after_header<R:RecordSource>(source:R, header:Vec<u8>) -> (r:Result<File,ValidationError>)
    requires header.len()>0, v1::lf_record(header@) || (source.unread().len()==0 && header@.last()!=10)
    ensures r matches Ok(f) ==> f.records().flatten()==header@+source.unread(),
        r matches Err(ValidationError::Record(_,ReadError::Limit(c))) ==> c.reached(),
        r matches Err(e) ==> e.inconclusive() ||
            forall|s:St| !#[trigger] v1::replays_bytes(header@+source.unread(),s),
        r matches Err(ValidationError::Input(_)) ==> R::fallible(),
        r matches Err(ValidationError::TooManyLines) ==> header@.len()+source.unread().len()>usize::MAX,
        !(r matches Err(ValidationError::Names(_)))
{
    let ghost data=header@+source.unread();
    let mut stream=source;
    let mut record=header;
    let mut file=match File::start(&record) {
        Ok(f)=>f,
        Err(e)=>{
            proof {
                let rs=seq![record@];
                rs.lemma_flatten_singleton();
                assert(rs.flatten().is_prefix_of(data));
                assert(rs[0]==record@);
                assert forall|s:St| !#[trigger] v1::replays_bytes(data,s) by {
                    if v1::replays_bytes(data,s) {
                        if v1::lf_record(record@) { v1::soundness::replayed_prefix(rs,data,s); }
                        else { v1::soundness::replayed_ends_in_lf(data,s); assert(data =~= record@); }
                    }
                }
            }
            return Err(ValidationError::Header(e));
        },
    };
    proof { seq![record@].lemma_flatten_singleton(); }
    let mut number=1usize;
    loop
        invariant file.records().flatten()+stream.unread()==data,
            data==header@+source.unread(), data.len()==header@.len()+source.unread().len(),
            number<=file.records().flatten().len(),
        decreases stream.unread().len()
    {
        let ghost prefix=file.records();
        match stream.read(&mut record) {
            Err(e)=>return Err(ValidationError::Input(e)),
            Ok(false)=>{assert(file.records().flatten() =~= data);return Ok(file);},
            Ok(true)=>{},
        }
        if number==usize::MAX {return Err(ValidationError::TooManyLines);}
        number+=1;
        proof {
            prefix.lemma_flatten_push(record@);
            assert(prefix.push(record@).flatten()+stream.unread() =~= data);
            assert(prefix.push(record@).flatten().is_prefix_of(data));
        }
        file=match file.read(&record) {
            Ok(f)=>f,
            Err(e)=>{
                proof {
                    if !(e is Limit) {
                        let rs=prefix.push(record@);
                        assert forall|s:St| !#[trigger] v1::replays_bytes(data,s) by {
                            if v1::replays_bytes(data,s) {
                                if v1::lf_record(record@) {
                                    assert forall|i:int| 0<=i<rs.len() implies v1::lf_record(#[trigger] rs[i]) by {
                                        if i<prefix.len() {assert(rs[i]==prefix[i]);}
                                    }
                                    v1::soundness::replayed_prefix(rs,data,s);
                                } else {
                                    v1::soundness::replayed_ends_in_lf(data,s);
                                    assert(data.last()==record@.last());
                                }
                            }
                        }
                    }
                }
                return Err(ValidationError::Record(number,e));
            },
        }
    }
}

/// Replay a complete byte slice regardless of the number of named theorems.
pub(crate) fn replay_bytes(data:&[u8])->(r:Result<Valid,ValidationError>)
    ensures r matches Ok(v) ==> v1::replays_bytes(data@,v.state()) && v.claims()==st_claims(v.state()),
        r matches Err(e) ==> e.inconclusive() || forall|s:St| !#[trigger] v1::replays_bytes(data@,s),
        r matches Err(ValidationError::Record(_,ReadError::Limit(c))) ==> c.reached(),
        !(r matches Err(ValidationError::Input(_))), !(r matches Err(ValidationError::TooManyLines))
{
    let _len=data.len();
    let mut stream=slice(data);
    let mut header=Vec::new();
    match stream.read(&mut header) {
        Err(e)=>Err(ValidationError::Input(e)),
        Ok(false)=>{
            assert forall|s:St| !#[trigger] v1::replays_bytes(data@,s) by {
                if v1::replays_bytes(data@,s) {v1::soundness::replayed_ends_in_lf(data@,s);}
            }
            Err(ValidationError::Header("not a HOLTrace 1 file"))
        },
        Ok(true)=>{
            let f=records_after_header(stream,header)?;
            let (e,tab)=f.replay();
            assert(v1::replays_bytes(data@,tab.st@));
            Ok(Valid::from_tables(e,tab))
        },
    }
}

/// Validate ordinary trace bytes against the requested theorem names.
pub fn validate_bytes(data: &[u8], names: &[Vec<u8>]) -> (r: Result<Valid, ValidationError>)
    ensures validation_result(data@, bytes(names@), r),
        !(r matches Err(ValidationError::Record(_, ReadError::Limit(_)))) ==>
            (r is Ok <==> exists|s: St| #[trigger] v1::accepts_bytes(data@,bytes(names@),s)),
        !(r matches Err(ValidationError::Input(_))),
        !(r matches Err(ValidationError::TooManyLines)),
        r matches Err(ValidationError::Names(NameError::Missing(i))) ==> i < names.len(),
{
    // A byte slice fits in usize, so its record count does too.
    let _len = data.len();
    let result=check(Slice { data }, names);
    proof {
        if let Ok(v)=&result { assert(v1::accepts_bytes(data@,bytes(names@),v.state())); }
    }
    result
}

}
