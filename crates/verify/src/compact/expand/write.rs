use crate::kernel::replay::*;
use crate::kernel::subst::clone_bytes;
use holtrace_spec::{spelling, trace, v1};
use holtrace_spec::trace::state::*;
use holtrace_spec::v1::write::{self,claimed};
use vstd::prelude::*;
use vstd::string::*;
verus! {

pub(super) struct File {
    pub bytes: Vec<u8>, pub records: Ghost<Seq<Seq<u8>>>, pub trace: Ghost<trace::Trace>,
    pub claimed: bool, pub ready: bool, pub types: usize, pub terms: usize, pub theorems: usize,
}

impl File {
    pub(super) open spec fn state(&self)->St { trace::replay(self.trace@)->Some_0 }
    pub(super) open spec fn wf(&self)->bool {
        let s=self.state();
        &&& trace::replay(self.trace@) is Some
        &&& self.records@.len()>0 && self.records@[0]==v1::header_bytes(self.claimed)
        &&& self.bytes@ == self.records@.flatten()
        &&& v1::decode(self.records@) == Some((if self.claimed {claimed::file_state(s,self.ready)} else {write::counts(s)},self.trace@))
        &&& self.types == s.tys.len() && self.terms == s.tms.len() && self.theorems==s.ths.len()
        &&& self.ready || self.claimed && s.ths.len()>0
    }
    pub(super) fn new(mode:bool)->(r:File)
        ensures r.wf(),r.state()==init(),r.claimed==mode,r.ready
    {
        let text=if mode {v1::CLAIMED_HEADER} else {v1::NOCLAIMS_HEADER};
        let mut bytes=Vec::new();
        bytes.extend_from_slice(text.as_bytes());
        proof {
            v1::headers_differ();
            assert(bytes@==v1::header_bytes(mode));
            reveal(Seq::flatten);
            seq![bytes@].lemma_flatten_singleton();
            assert(claimed::sequence(0) =~= Seq::<nat>::empty());
        }
        let ghost rs=seq![bytes@];
        File {bytes,records:Ghost(rs),trace:Ghost(Seq::empty()),claimed:mode,ready:true,types:0,terms:0,theorems:0}
    }

    pub(super) fn push(&mut self,l:LineX)->(r:Result<(),Error>)
        requires old(self).wf(),trace::step(old(self).state(),l.v()) is Some,
            if l is Claim { !old(self).ready } else { old(self).ready || write::syntax(l.v()) }
        ensures r matches Err(e) ==> e.genuine() && e.field(l.v()),
            r is Ok ==> final(self).wf() && final(self).trace@==old(self).trace@.push(l.v()) &&
            final(self).state()==trace::step(old(self).state(),l.v())->Some_0 &&
            final(self).claimed==old(self).claimed &&
            final(self).ready==(!old(self).claimed || l is Claim || old(self).ready && final(self).state().ths.len()==old(self).state().ths.len())
    {
        let line=record(&l)?;
        let ghost s=self.state(); let ghost t=trace::step(s,l.v())->Some_0;
        let ghost c=if self.claimed {claimed::file_state(s,self.ready)} else {write::counts(s)};
        match &l {
            LineX::TyVar(..) | LineX::TyApp(..) => {
                if self.types==usize::MAX {return Err(Error::Capacity{rows:Rows::Types,count:self.types});}
                self.types+=1;
            }
            LineX::Var(..) | LineX::Const(..) | LineX::Comb(..) | LineX::Abs(..) => {
                if self.terms==usize::MAX {return Err(Error::Capacity{rows:Rows::Terms,count:self.terms});}
                self.terms+=1;
            },
            _=>{},
        }
        let more=match &l { LineX::TyVar(..)|LineX::TyApp(..)|LineX::Var(..)|LineX::Const(..)|
            LineX::Comb(..)|LineX::Abs(..)|LineX::Claim(..)|LineX::Name(..)=>false,_=>true };
        proof {
            if let trace::Line::Claim(xs)=l.v() {claimed::encoded_claim(s,xs);}
            else {
                assert(write::aligned_claims(c) || write::syntax(l.v()));
                write::encoded_step(s,l.v(),c);
                assert(t.ths.len()==s.ths.len()+(if more {1int} else {0int})) by {
                    match l { LineX::Refl(..)|LineX::Assume(..)|LineX::Beta(..)|LineX::AbsR(..)|LineX::MkComb(..)|
                        LineX::EqMp(..)|LineX::Deduct(..)|LineX::Trans(..)|LineX::Inst(..)|LineX::InstType(..)=>{
                            assert(exists|th| #[trigger] trace::inference_result(s,l.v(),th));
                        }, _=>{} }
                }
            }
        }
        if more {
            if self.theorems==usize::MAX {return Err(Error::Capacity{rows:Rows::Theorems,count:self.theorems});}
            self.theorems+=1;
        }
        self.ready = !self.claimed || matches!(l,LineX::Claim(_)) || self.ready && !more;
        self.bytes.extend_from_slice(&line);
        self.records=Ghost(self.records@.push(line@)); self.trace=Ghost(self.trace@.push(l.v()));
        proof {
            assert(self.trace@.drop_last() =~= old(self).trace@);
            assert(self.records@.drop_last() =~= old(self).records@);
            assert(v1::after(c,l.v()) == if self.claimed {claimed::file_state(t,self.ready)} else {write::counts(t)});
            old(self).records@.lemma_flatten_push(line@);
            assert(self.records@[0] == old(self).records@[0]);
            assert(self.records@.last()==line@ && self.trace@.last()==l.v());
            assert(self.state()==t);
            assert(v1::decode(self.records@) == Some((v1::after(c,l.v()),self.trace@)));
            assert(self.types==t.tys.len() && self.terms==t.tms.len()) by { match l { _=>{} } }
            assert(self.theorems==t.ths.len());
            assert(self.bytes@ == self.records@.flatten());
            assert(self.ready || self.claimed && t.ths.len()>0);
            assert(self.wf());
        }
        Ok(())
    }
}

#[derive(Debug,PartialEq,Eq)]
pub enum Rows { Types, Terms, Theorems }

#[derive(Debug,PartialEq,Eq)]
pub enum Error {
    Name { bytes: Vec<u8>, delimited: bool },
    Capacity { rows: Rows, count: usize },
}

impl Error {
    pub(super) open spec fn field(&self,l:trace::Line)->bool {
        match self {
            Self::Name{bytes,delimited} => match l {
                trace::Line::TyVar(n)|trace::Line::TyApp(n,_)|trace::Line::Var(n,_)|trace::Line::Const(n,_)|trace::Line::Def(n,_)|trace::Line::Name(n,_)=>!*delimited && bytes@==n,
                trace::Line::TyDef(_,_,_,n,a,r,vs)=>*delimited && (bytes@==n || bytes@==a || bytes@==r || vs.contains(bytes@)),
                _=>false,
            },
            Self::Capacity{..}=>true,
        }
    }
    pub(super) proof fn writable_field(&self,l:trace::Line)
        requires self.genuine(),self.field(l),write::writable(l) || l is Claim
        ensures !(self is Name)
    {
        if let Error::Name{bytes,..}=self {
            if let trace::Line::TyDef(_,_,_,n,a,r,vs)=l {
                let ns=seq![n,a,r]+vs;
                let i=if bytes@==n {0int}else if bytes@==a{1}else if bytes@==r{2}else{
                    3+(choose|j:int|0<=j<vs.len() && vs[j]==bytes@)
                };
                assert(ns[i]==bytes@);
                assert(spelling::printable_name(ns[i]) && !ns[i].contains(b']'));
            }
        }
    }

    pub open spec fn genuine(&self) -> bool {
        match self {
            Self::Name { bytes, delimited } => !spelling::printable_name(bytes@) ||
                (if *delimited { bytes@.contains(b']') } else { bytes.len()==0 }),
            Self::Capacity { rows: Rows::Theorems, count } => *count == usize::MAX,
            Self::Capacity { count, .. } => *count as nat > u32::MAX as nat || *count == usize::MAX,
        }
    }
}

fn number(n:usize,b:&mut Vec<u8>)
    ensures final(b)@ == old(b)@ + spelling::base32(n as nat)
    decreases n
{
    if n>=32 {number(n/32,b);}
    let d=(n%32) as u8;
    b.push(if d<10 { b'0'+d } else {b'A'+(d-10)});
    assert(b@ =~= old(b)@ + spelling::base32(n as nat));
}

fn field(n:usize,b:&mut Vec<u8>)
    ensures final(b)@ == old(b)@ + spelling::field(n as nat)
{
    number(n,b);b.push(b' ');
    assert(b@ =~= old(b)@ + spelling::field(n as nat));
}

fn numbers(xs:&Vec<u32>,b:&mut Vec<u8>)
    ensures final(b)@ == old(b)@ + spelling::numbers(nats(xs@))
{
    let mut i=0;
    while i<xs.len()
        invariant i<=xs.len(), b@ == old(b)@ + spelling::numbers(nats(xs@.take(i as int)))
        decreases xs.len()-i
    {
        let n=xs[i]; field(n as usize,b);
        proof {write::numbers_push(nats(xs@.take(i as int)),n as nat);
            assert(nats(xs@.take(i as int+1)) =~= nats(xs@.take(i as int)).push(n as nat));}
        i+=1;
    }
    assert(xs@.take(i as int) =~= xs@);
}

proof fn pairs_push(xs:Seq<(nat,nat)>,p:(nat,nat))
    ensures write::pair_bytes(xs.push(p)) == write::pair_bytes(xs)+spelling::field(p.0)+spelling::field(p.1)
    decreases xs.len()
{
    if xs.len()==0 { reveal_with_fuel(write::pair_bytes,2); assert(xs.push(p).skip(1) =~= seq![]); }
    else {assert(xs.push(p).skip(1) =~= xs.skip(1).push(p)); pairs_push(xs.skip(1),p); }
}
fn pairs(xs:&Vec<(u32,u32)>,b:&mut Vec<u8>)
    ensures final(b)@ == old(b)@ + write::pair_bytes(nat2(xs@))
{
    let mut i=0;
    while i<xs.len()
        invariant i<=xs.len(), b@ == old(b)@ + write::pair_bytes(nat2(xs@.take(i as int)))
        decreases xs.len()-i
    {
        let (x,y)=xs[i]; field(x as usize,b); field(y as usize,b);
        proof {pairs_push(nat2(xs@.take(i as int)),(x as nat,y as nat));
            assert(nat2(xs@.take(i as int+1)) =~= nat2(xs@.take(i as int)).push((x as nat,y as nat)));}
        i+=1;
    }
    assert(xs@.take(i as int) =~= xs@);
}

fn name(n:&Vec<u8>,delim:bool,b:&mut Vec<u8>)->(r:Result<(),Error>)
    ensures r matches Err(e) ==> e.genuine() && (e matches Error::Name{bytes,delimited} && bytes@==n@ && delimited==delim),
        r is Ok ==> final(b)@ == old(b)@+n@ && spelling::printable_name(n@)
        && (delim ==> !n@.contains(b']')) && (!delim ==> n.len()>0)
{
    if !delim && n.is_empty() {return Err(Error::Name{bytes:clone_bytes(n),delimited:delim});}
    let mut i=0;
    while i<n.len()
        invariant i<=n.len(),forall|j:int| 0<=j<i ==> 32<=#[trigger] n@[j]<=126 && (delim ==> n@[j]!=b']')
        decreases n.len()-i
    {
        let c=n[i]; if c<32 || c>126 || delim && c==b']' {
            assert(n@[i as int]==c);
            return Err(Error::Name{bytes:clone_bytes(n),delimited:delim});} i+=1;
    }
    b.extend_from_slice(n); Ok(())
}

fn names(ns:&Vec<Vec<u8>>,b:&mut Vec<u8>)->(r:Result<(),Error>)
    ensures r matches Err(e) ==> e.genuine() && (e matches Error::Name{bytes,delimited} && delimited && names_of(ns@).contains(bytes@)),
        r is Ok ==> final(b)@==old(b)@+spelling::delimited(names_of(ns@)) &&
        forall|j:int| 0<=j<ns.len() ==> spelling::printable_name(#[trigger] ns@[j]@) && !ns@[j]@.contains(b']')
{
    let ghost xs=names_of(ns@);
    proof {assert(xs.skip(0) =~= xs);}
    let mut i=0;
    while i<ns.len()
        invariant i<=ns.len(),xs==names_of(ns@),
            b@+spelling::delimited(xs.skip(i as int)) == old(b)@+spelling::delimited(xs),
            forall|j:int| 0<=j<i ==> spelling::printable_name(#[trigger] ns@[j]@) && !ns@[j]@.contains(b']')
        decreases ns.len()-i
    {
        assert(xs.contains(ns@[i as int]@)) by {assert(xs[i as int]==ns@[i as int]@);}
        name(&ns[i],true,b)?; b.push(b']');
        proof {assert(xs.skip(i as int).skip(1) =~= xs.skip(i as int+1));}
        i+=1;
    }
    proof {assert(xs.skip(i as int) =~= seq![]);}
    Ok(())
}

fn tag(l:&LineX)->(c:u8)
    ensures c == write::form(l.v()).tag
{
    match l {
        LineX::TyVar(..)=>b'a',LineX::TyApp(..)=>b'b',LineX::Const(..)=>b'c',LineX::Var(..)=>b'd',
        LineX::Comb(..)=>b'e',LineX::Abs(..)=>b'f',LineX::Refl(..)=>b'R',LineX::Assume(..)=>b'U',
        LineX::Beta(..)=>b'B',LineX::Axiom(..)=>b'X',LineX::MkComb(..)=>b'E',LineX::Trans(..)=>b'V',
        LineX::EqMp(..)=>b'P',LineX::Deduct(..)=>b'Z',LineX::AbsR(..)=>b'F',LineX::Inst(..)=>b'S',
        LineX::InstType(..)=>b'T',LineX::Def(..)=>b'C',LineX::TyDef(..)=>b'A',LineX::TyDef2(..)=>b'D',
        LineX::Name(..)=>b'/',LineX::Claim(..)=>b't',
    }
}

proof fn fixed1(l:trace::Line,tag:u8,x:nat)
    requires write::form(l).tag==tag,write::form(l).operands==seq![x]
    ensures write::body(l)==seq![tag]+spelling::field(x)+write::form(l).tail
{reveal_with_fuel(spelling::numbers,2);assert(seq![x].skip(1) =~= seq![]);}
proof fn fixed2(l:trace::Line,tag:u8,x:nat,y:nat)
    requires write::form(l).tag==tag,write::form(l).operands==seq![x,y]
    ensures write::body(l)==seq![tag]+spelling::field(x)+spelling::field(y)+write::form(l).tail
{reveal_with_fuel(spelling::numbers,3);assert(seq![x,y].skip(1) =~= seq![y]);assert(seq![y].skip(1) =~= seq![]);}
proof fn fixed3(l:trace::Line,tag:u8,x:nat,y:nat,z:nat)
    requires write::form(l).tag==tag,write::form(l).operands==seq![x,y,z]
    ensures write::body(l)==seq![tag]+spelling::field(x)+spelling::field(y)+spelling::field(z)+write::form(l).tail
{reveal_with_fuel(spelling::numbers,4);assert(seq![x,y,z].skip(1) =~= seq![y,z]);assert(seq![y,z].skip(1) =~= seq![z]);assert(seq![z].skip(1) =~= seq![]);}
#[verifier::rlimit(20)]
fn record(l:&LineX)->(r:Result<Vec<u8>,Error>)
    ensures r matches Err(e) ==> e.genuine() && e.field(l.v()),
        r matches Ok(b) ==> b@==write::body(l.v()).push(10) && (write::writable(l.v()) || l is Claim)
{
    let mut b=Vec::new();
    let tag_byte=tag(l); b.push(tag_byte);
    match l {
        LineX::TyVar(n)=>{name(n,false,&mut b)?; assert(b@ =~= write::body(l.v())) by {reveal_with_fuel(spelling::numbers,1);} }
        LineX::TyApp(n,xs)=>{field(xs.len(),&mut b);numbers(xs,&mut b);name(n,false,&mut b)?; assert(b@ =~= write::body(l.v())) by {fixed1(l.v(),tag_byte,xs.len() as nat);}}
        LineX::Var(n,i)|LineX::Const(n,i)|LineX::Def(n,i)|LineX::Name(n,i)=>{field(*i as usize,&mut b);name(n,false,&mut b)?; assert(b@ =~= write::body(l.v())) by {fixed1(l.v(),tag_byte,*i as nat);}}
        LineX::Comb(y,f,x)|LineX::Abs(y,f,x)=>{field(*y as usize,&mut b);field(*f as usize,&mut b);field(*x as usize,&mut b); assert(b@ =~= write::body(l.v())) by {fixed3(l.v(),tag_byte,*y as nat,*f as nat,*x as nat);} }
        LineX::Refl(i)|LineX::Assume(i)|LineX::Beta(i)|LineX::Axiom(i)|LineX::TyDef2(i)=>{
            field(*i as usize,&mut b);
            assert(b@ =~= write::body(l.v())) by { fixed1(l.v(),tag_byte,*i as nat); }
        },
        LineX::MkComb(x,y)|LineX::Trans(x,y)|LineX::EqMp(x,y)|LineX::Deduct(x,y)|LineX::AbsR(x,y)=>{
            field(*x as usize,&mut b);field(*y as usize,&mut b);
            assert(b@ =~= write::body(l.v())) by {fixed2(l.v(),tag_byte,*x as nat,*y as nat);}
        },
        LineX::Inst(i,ps)|LineX::InstType(i,ps)=>{field(*i as usize,&mut b);pairs(ps,&mut b); assert(b@ =~= write::body(l.v())) by {fixed1(l.v(),tag_byte,*i as nat);} }
        LineX::TyDef(y,p,h,n,ab,rep,vs)=>{
            field(*y as usize,&mut b);field(*p as usize,&mut b);field(*h as usize,&mut b);
            b.push(b']');
            name(n,true,&mut b)?;b.push(b']');name(ab,true,&mut b)?;b.push(b']');name(rep,true,&mut b)?;b.push(b']');
            names(vs,&mut b)?;
            proof {
                fixed3(l.v(),tag_byte,*y as nat,*p as nat,*h as nat);
                let ns=seq![n@,ab@,rep@]+names_of(vs@);
                assert(ns.skip(1).skip(1).skip(1) =~= names_of(vs@));
                reveal_with_fuel(spelling::delimited,4);
                assert forall|i:int| 0<=i<ns.len() implies spelling::printable_name(#[trigger] ns[i]) && !ns[i].contains(b']')
                    by { if i>=3 {assert(ns[i]==vs@[i-3]@);} }
            }
        },
        LineX::Claim(xs)=>{numbers(xs,&mut b); assert(b@ =~= write::body(l.v())) by {reveal(spelling::numbers);} },
    }
    assert(b@ =~= write::body(l.v())); b.push(10); Ok(b)
}
}
