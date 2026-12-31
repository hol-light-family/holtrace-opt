//! The replay of one trace. Lines are read one at a time and not kept.
//! `File::finish` connects the LF-terminated records to the returned HOL claims.
use holtrace_spec::v1;
use crate::claims::*;
use holtrace_spec::trace::claims::*;
use crate::kernel::arena::Arena;
use crate::kernel::replay::*;
use crate::kernel::rules::*;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::state::*;
use holtrace_spec::trace::*;
use vstd::prelude::*;
verus! {

pub struct Single { e: Eng, tab: Tab, log: Ghost<Seq<LineX>> }
impl Single {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool { self.e.wf() && self.tab.tables(&self.e.ar) && self.tab.sound() && replay(lines(self.log@)) == Some(self.tab.st@) }
    /// What was read.
    pub closed spec fn trace(&self) -> Trace { lines(self.log@) }

    pub fn start() -> (r: Option<Single>)
        ensures r matches Some(s) && !s.wire() && s.trace()==seq![]
    {Self::with_names(Ghost(false))}

    pub fn with_names(Ghost(wire):Ghost<bool>) -> (r: Option<Single>)
        ensures r matches Some(s) && s.wire()==wire && s.trace()==seq![]
    {
        let mut e = match Eng::with_names(Ghost(wire)) { Some(e) => e, None => return None };
        let tab = match Tab::new(&mut e) { Some(t) => t, None => return None };
        proof { assert(lines(seq![]) =~= Seq::<Line>::empty()); }
        Some(Single { e, tab, log: Ghost(Seq::empty()) })
    }
    pub closed spec fn wire(&self)->bool {self.e.ar.wire@}
    pub(crate) fn tables(&self) -> (r: (&Tab, &Arena))
        ensures r.1.wf(), r.0.tables(r.1), replay(self.trace()) == Some(r.0.st@)
    {
        proof { use_type_invariant(self); }
        (&self.tab, &self.e.ar)
    }
    /// A semantic refusal means the decoded instruction has no successor.
    pub fn read(self, l: LineX) -> (r: Result<Single, ReadError>)
        requires self.wire() ==> printable_fields(l.v())
        ensures r matches Ok(s) ==> s.wire()==self.wire() && s.trace() == self.trace().push(l.v()),
            r matches Err(ReadError::Inference) ==> replay(self.trace().push(l.v())) is None,
            r matches Err(ReadError::Limit(c)) ==> c.reached(),
            r matches Err(err) ==> err is Inference || err is Limit
    { self.read_ref(&l) }

    /// Let the canonical writer reuse the decoded instruction after replay.
    pub(crate) fn read_ref(self, l: &LineX) -> (r: Result<Single, ReadError>)
        requires self.wire() ==> printable_fields(l.v())
        ensures r matches Ok(s) ==> s.wire()==self.wire() && s.trace() == self.trace().push(l.v()) && replay(s.trace()) is Some,
            r matches Err(ReadError::Inference) ==> replay(self.trace().push(l.v())) is None,
            r matches Err(ReadError::Limit(c)) ==> c.reached(),
            r matches Err(err) ==> err is Inference || err is Limit
    {
        proof { use_type_invariant(&self); }
        let Single { mut e, mut tab, log } = self; let ghost s = tab.st@;
        if !tab.step(&mut e, l) {
            proof { assert(self.trace().push(l.v()).drop_last() =~= self.trace()); }
            return Err(if let Some(c)=e.capacity() { ReadError::Limit(c) } else { ReadError::Inference });
        }
        proof { log_push(log@, *l, s, tab.st@); assert(lines(log@.push(*l)) =~= lines(log@).push(l.v())); }
        Ok(Single { e, tab, log: Ghost(log@.push(*l)) })
    }
    /// The recorded theorems follow in HOL from the recorded declarations.
    /// The tables also represent the decoded lines read by this checker.
    pub fn finish(self) -> (r: (Eng, Tab))
        ensures self.wire()==r.0.ar.wire@, correct(claims(&r.1, &r.0.ar)), justifies(r.1.decls@, claims(&r.1, &r.0.ar)),
            r.0.wf(), r.1.tables(&r.0.ar), r.1.sound(), replay(self.trace()) == Some(r.1.st@)
    {
        proof { use_type_invariant(&self); crate::proof::link::tables_correct(&self.tab, &self.e.ar); }
        (self.e, self.tab)
    }
}
/// Streaming validation of a HOLTrace 1 file, starting with its header.
pub struct File {
    decoder: crate::io::decode::Decoder,
    single: Single,
    records: Ghost<Seq<Seq<u8>>>,
}

#[derive(Debug)]
pub enum ReadError { Syntax(&'static str), Inference, Limit(crate::Capacity) }
#[derive(Debug)]
pub enum NameError { Missing(usize), Empty }

pub(crate) fn named(tab: &Tab, e: &Eng, name: &Vec<u8>) -> (found: bool)
    requires e.wf(), tab.tables(&e.ar)
    ensures found == has_name(tab.st@, name@)
{
    let id = match e.ar.find_name(name) {
        Some(id) => id,
        None => {
            proof {
                assert forall|j: int| 0 <= j < tab.names.len() implies (#[trigger] tab.st@.names[j]).0 != name@ by {
                    let k = tab.names@[j].0;
                    assert(tab.st@.names[j].0 == e.ar.nv@[k as int]);
                    assert(e.ar.nv@.contains(e.ar.nv@[k as int]));
                }
            }
            return false;
        },
    };
    match find2(&tab.names, id) {
        Some(th) => {
            proof {
                let j = choose|j: int| 0 <= j < tab.names.len() && #[trigger] tab.names@[j] == (id, th);
                assert(tab.st@.names[j].0 == name@);
            }
            true
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < tab.names.len() implies (#[trigger] tab.st@.names[j]).0 != name@ by {
                    let k = tab.names@[j].0;
                    e.ar.inj_name(k as int, id as int);
                }
            }
            false
        },
    }
}

impl File {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.single.wire() && self.records@.len() > 0
            && v1::decode(self.records@) == Some((self.decoder.view(), self.single.trace()))
    }
    pub closed spec fn records(&self) -> Seq<Seq<u8>> { self.records@ }

    pub fn start(header: &[u8]) -> (r: Result<File, &'static str>)
        ensures r is Ok <==> v1::header(header@) is Some,
            r is Err && v1::lf_record(header@) ==> forall|file: Seq<u8>, ns: Seq<Name>, s: St|
                header@.is_prefix_of(file) ==> !#[trigger] v1::accepts_bytes(file, ns, s),
            r matches Ok(f) ==> f.records() == seq![header@]
    {
        let decoder = match crate::io::decode::read_header(header) {
            Some(d) => d,
            None => {
                proof {
                    let rs = seq![header@];
                    rs.lemma_flatten_singleton();
                    assert(rs[0]==header@);
                    assert(rs.flatten() =~= header@);
                    if v1::lf_record(header@) {
                        assert forall|i:int| 0<=i<rs.len() implies v1::lf_record(#[trigger] rs[i]) by { assert(rs[i]==header@); }
                        assert forall|file: Seq<u8>, ns: Seq<Name>, s: St| header@.is_prefix_of(file)
                            implies !#[trigger] v1::accepts_bytes(file,ns,s) by {
                            if v1::accepts_bytes(file,ns,s) { holtrace_spec::v1::soundness::file_prefix(rs,file,ns,s); }
                        }
                    }
                }
                return Err("not a HOLTrace 1 file");
            },
        };
        let single = match Single::with_names(Ghost(true)) { Some(s) => s, None => return Err("no memory") };
        let ghost records = seq![header@];
        Ok(File { decoder, single, records: Ghost(records) })
    }

    pub fn read(self, record: &[u8]) -> (r: Result<File, ReadError>)
        ensures
            forall|i:int| 0<=i<self.records().len() ==> v1::lf_record(#[trigger] self.records()[i]),
            r matches Ok(f) ==> f.records() == self.records().push(record@) && v1::validate(f.records()) is Some,
            r matches Err(ReadError::Limit(c)) ==> c.reached(),
            !(r matches Err(ReadError::Limit(_))) ==> (r is Ok <==> v1::validate(self.records().push(record@)) is Some),
            r matches Err(err) && !(err is Limit) && v1::lf_record(record@) ==>
                forall|file: Seq<u8>, ns: Seq<Name>, s: St|
                    self.records().push(record@).flatten().is_prefix_of(file) ==> !#[trigger] v1::accepts_bytes(file, ns, s)
    {
        proof { use_type_invariant(&self); }
        let File { mut decoder, single, records } = self;
        let ghost extended = records@.push(record@);
        proof {
            use_type_invariant(&single);
            assert(extended.drop_last() =~= records@);
            holtrace_spec::v1::soundness::decoded_records_are_framed(records@);
            if v1::lf_record(record@) {
                assert forall|i:int| 0<=i<extended.len() implies v1::lf_record(#[trigger] extended[i]) by {
                    if i<records@.len() { assert(extended[i]==records@[i]); } else { assert(extended[i]==record@); }
                }
                assert forall|file: Seq<u8>, ns: Seq<Name>, s: St| extended.flatten().is_prefix_of(file)
                    && #[trigger] v1::accepts_bytes(file,ns,s) implies v1::validate(extended) is Some by {
                    holtrace_spec::v1::soundness::file_prefix(extended,file,ns,s);
                }
            }
        }
        // The decoder changes its counters on success only. Test capacity on
        // failure, so a larger table can still serve a representable reference.
        let single = match decoder.read(record) {
            Ok(None) => single,
            Ok(Some(l)) => single.read(l)?,
            Err(e) => return Err(if let Some(c)=decoder.capacity() { ReadError::Limit(c) } else { ReadError::Syntax(e) }),
        };
        proof { use_type_invariant(&single); }
        Ok(File { decoder, single, records: Ghost(extended) })
    }

    pub(crate) fn replay(self) -> (r: (Eng,Tab))
        ensures r.0.ar.wire@, r.0.wf(), r.1.tables(&r.0.ar), r.1.sound(),
            v1::validate(self.records())==Some(r.1.st@),
            claims(&r.1,&r.0.ar)==st_claims(r.1.st@),
            justifies(r.1.decls@,claims(&r.1,&r.0.ar)), correct(claims(&r.1,&r.0.ar))
    {
        proof { use_type_invariant(&self); }
        let (e,tab)=self.single.finish();
        proof { crate::proof::link::claims_are(&tab,&e.ar); }
        (e,tab)
    }

    pub fn finish(self, requested: &[Vec<u8>]) -> (r: Result<(Eng, Tab), NameError>)
        ensures r is Ok <==> exists|s: St| #[trigger] v1::accepts_bytes(self.records().flatten(), bytes(requested@), s),
            r matches Err(NameError::Missing(i)) ==> i < requested.len(),
            r matches Ok((e, tab)) ==> e.ar.wire@ && e.wf() && tab.tables(&e.ar) && tab.sound()
            && v1::accepts(self.records(), bytes(requested@), tab.st@)
            && v1::accepts_bytes(self.records().flatten(), bytes(requested@), tab.st@)
            && claims(&tab, &e.ar) == st_claims(tab.st@)
            && justifies(tab.decls@, claims(&tab, &e.ar)) && correct(claims(&tab, &e.ar))
    {
        proof { use_type_invariant(&self); }
        let (e, tab) = self.replay();
        let ghost rs = self.records();
        let ghost ns = bytes(requested@);
        proof {
            if exists|s: St| #[trigger] v1::accepts_bytes(rs.flatten(), ns, s) {
                let s = choose|s: St| #[trigger] v1::accepts_bytes(rs.flatten(), ns, s);
                holtrace_spec::v1::soundness::v1_file_records(rs, ns, s);
                assert(s == tab.st@);
            }
        }
        let mut i = 0;
        while i < requested.len()
            invariant i <= requested.len(), e.wf(), tab.tables(&e.ar), rs == self.records(), ns == bytes(requested@),
                (exists|s: St| #[trigger] v1::accepts_bytes(rs.flatten(), ns, s)) ==> v1::accepts(rs, ns, tab.st@),
                forall|j: int| 0 <= j < i ==> has_name(tab.st@, #[trigger] requested@[j]@)
            decreases requested.len() - i
        {
            if !named(&tab, &e, &requested[i]) {
                proof {
                    assert(ns[i as int] == requested@[i as int]@);
                    assert(!has_name(tab.st@, ns[i as int]));
                    assert(!v1::accepts(rs, ns, tab.st@));
                }
                return Err(NameError::Missing(i));
            }
            i += 1;
        }
        if tab.names.len() == 0 { return Err(NameError::Empty); }
        proof {
            assert forall|j: int| 0 <= j < requested.len() implies has_name(tab.st@, #[trigger] bytes(requested@)[j]) by {
                assert(has_name(tab.st@, requested@[j]@));
            }
            assert(v1::accepts(self.records(), bytes(requested@), tab.st@));
            assert(v1::accepts_bytes(rs.flatten(), ns, tab.st@));
            assert(exists|s: St| #[trigger] v1::accepts_bytes(rs.flatten(), ns, s));
        }
        Ok((e, tab))
    }
}

}
