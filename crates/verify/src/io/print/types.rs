use super::Show;
use crate::kernel::arena::*;
use holtrace_spec::{trace::syntax::*,presentation::text::*};
use vstd::prelude::*;
use vstd::string::*;

verus! {

pub(super) trait Labels {
    spec fn valid(&self,a:&Arena)->bool;
    spec fn type_text(&self)->NameText;
    spec fn term_text(&self)->NameText;
    fn put_term(&self,a:&Arena,n:u32,out:&mut String)
        requires a.wf(),self.valid(a),n<a.nv@.len()
        ensures final(out)@==old(out)@+(self.term_text())(a.nv@[n as int]);
    fn put(&self,a:&Arena,n:u32,out:&mut String)
        requires a.wf(),self.valid(a),n<a.nv@.len()
        ensures final(out)@==old(out)@+(self.type_text())(a.nv@[n as int]);
}

pub(super) open spec fn declared(s:&Show)->Set<Name> {s.state@.tycons.dom()}

pub(super) fn write_type<L:Labels>(show:&Show,k:u32,outer:u8,out:&mut String,labels:&L)
    requires show.knows(show.state@),k<show.a.tv@.len(),labels.valid(show.a)
    ensures final(out)@==ty(show.a.tv@[k as int],outer,old(out)@,declared(show),labels.type_text())
    decreases k
{
    let len=out.as_str().as_bytes().len();
    assert(len==vstd::utf8::encode_utf8(out@).len());
    if len>LONGEST {return;}
    let a=show.a;
    proof {reveal(Arena::wf_tys);assert(ty_ok(a.nv@,a.tv@,a.tys@[k as int],k as int));}
    let ghost t=a.tv@[k as int];
    let ghost start=out@;
    assert(!full(start));
    match &a.tys[k as usize] {
        TyNode::Var(n)=>{
            if show.is_type_name(*n) {out.push('\'');}
            assert(out@ =~= start+(if declared(show).contains(t->Var_0){seq!['\'']}else{seq![]}));
            labels.put(a,*n,out);
            assert(out@==ty(t,outer,start,declared(show),labels.type_text()));
        },
        TyNode::App(n,xs)=>{
            if xs.is_empty() {labels.put(a,*n,out);
                assert(out@==ty(t,outer,start,declared(show),labels.type_text()));}
            else if *n==a.fun_id && xs.len()==2 {
                proof {reveal(Arena::wf_base);assert(t->App_0==n_fun());}
                if outer>0 {out.push('(');}
                let ghost before=out@;
                write_type(show,xs[0],1,out,labels);
                assert(out@==ty(t->App_1[0],1,before,declared(show),labels.type_text()));
                let ghost left=out@;
                out.push('-');out.push('>');
                assert(out@ =~= left+seq!['-','>']);
                write_type(show,xs[1],0,out,labels);
                if outer>0 {out.push(')');}
                assert(out@==ty(t,outer,start,declared(show),labels.type_text()));
            } else {
                proof {reveal(Arena::wf_base);a.inj_name(*n as int,a.fun_id as int);}
                let ghost ts=t->App_1;
                for i in 0..xs.len()
                    invariant show.knows(show.state@),a==show.a,labels.valid(a),t is App,ts==t->App_1,
                        ts==xs@.map_values(|x:u32|a.tv@[x as int]),k<a.tv@.len(),
                        forall|j:int|0<=j<xs.len() ==> (#[trigger] xs@[j])<k,
                        out@==arguments(ts.take(i as int),old(out)@,declared(show),labels.type_text())
                {
                    proof {assert(xs@[i as int]<k);assert(ts.take(i+1int).drop_last() =~= ts.take(i as int));}
                    out.push(if i==0 {'('}else{','});
                    write_type(show,xs[i],0,out,labels);
                }
                assert(ts.take(xs.len() as int) =~= ts);
                out.push(')');labels.put(a,*n,out);
                assert(out@==ty(t,outer,start,declared(show),labels.type_text()));
            }
        }
    }
}

pub(super) struct RustLabels(pub(super) Ghost<bool>);

pub(super) fn ordinary(c:u8)->(r:bool) ensures r==standard(c)
{(b'a'<=c&&c<=b'z') || (b'A'<=c&&c<=b'Z') || (b'0'<=c&&c<=b'9') || c==b'_' || c==b'?' || c==b'\''}

fn classify(n:&[u8])->(r:Option<bool>)
    ensures r is Some <==> holtrace_spec::spelling::printable_name(n@),
        r matches Some(plain) ==> plain==(n.len()>0 && n@[0]!=b'\'' &&
            forall|j:int|0<=j<n.len() ==> standard(#[trigger] n@[j]))
{
    let mut plain=!n.is_empty() && n[0]!=b'\'';
    for i in 0..n.len()
        invariant forall|j:int|0<=j<i ==> 32<=#[trigger] n@[j]<=126,
            plain==(n.len()>0 && n@[0]!=b'\'' && forall|j:int|0<=j<i ==> standard(#[trigger] n@[j]))
    {
        let c=n[i];if c<32||c>126 {return None;}
        if !ordinary(c) {plain=false;}
    }
    Some(plain)
}

fn operator(c:u8)->(r:bool) ensures r==holtrace_spec::presentation::term::symbolic(c)
{33<=c&&c<=126&&!ordinary(c)&&c!=b'"'&&c!=b'('&&c!=b')'&&c!=b'['&&c!=b']'&&c!=b'{'&&c!=b'}'&&c!=b':'&&c!=b';'}

pub(super) uninterp spec fn unicode_type_name(n:Name)->Seq<char>;

// Rust supplies lossy UTF-8 decoding, Unicode character classes and Debug
// escaping only when the name is outside the printable ASCII wire alphabet.
#[verifier::external_body]
fn put_unicode(n:&[u8],out:&mut String)
    requires !holtrace_spec::spelling::printable_name(n@)
    ensures final(out)@==old(out)@+unicode_type_name(n@)
{
    let raw=String::from_utf8_lossy(n);
    let s:String=raw.chars().flat_map(|c|if c.is_control(){c.escape_default().collect::<Vec<_>>()}else{vec![c]}).collect();
    let usual=!s.starts_with('\'')&&s.chars().all(|c|c.is_alphanumeric()||matches!(c,'_'|'?'|'\''));
    if usual {out.push_str(&s);} else {out.push_str(&format!("{s:?}"));}
}

impl Labels for RustLabels {
    open spec fn valid(&self,a:&Arena)->bool {self.0@==a.wire@}
    open spec fn type_text(&self)->NameText {|n:Name|if self.0@ || holtrace_spec::spelling::printable_name(n) {ascii_type_name(n)} else {unicode_type_name(n)}}

    fn put(&self,a:&Arena,id:u32,out:&mut String) {
        proof {reveal(Arena::wf_names);}
        let name=&a.names[id as usize];let n=name.as_slice();
        assert(a.wire@ ==> holtrace_spec::spelling::printable_name(n@));
        let plain=match classify(n) {Some(p)=>p,None=>{put_unicode(n,out);return;}};
        ascii(n,plain,out);
    }

    open spec fn term_text(&self)->NameText {|n:Name|if self.0@ || holtrace_spec::spelling::printable_name(n) {holtrace_spec::presentation::term::ascii_term_name(n)} else {unicode_term_name(n)}}

    fn put_term(&self,a:&Arena,id:u32,out:&mut String) {
        proof {reveal(Arena::wf_names);}
        let name=&a.names[id as usize];let n=name.as_slice();
        assert(a.wire@ ==> holtrace_spec::spelling::printable_name(n@));
        let mut word=true;let mut symbol=true;
        for i in 0..n.len()
            invariant id<a.nv@.len(),n@==a.nv@[id as int],out@==old(out)@,
                self.0@ ==> holtrace_spec::spelling::printable_name(n@),
                forall|j:int| 0<=j<i ==> 32<=#[trigger] n@[j]<=126,
                word==(forall|j:int|0<=j<i ==> standard(#[trigger] n@[j]) || n@[j]==b'%'),
                symbol==(forall|j:int|0<=j<i ==> holtrace_spec::presentation::term::symbolic(#[trigger] n@[j])),
        {
            let c=n[i];if c<32 || c>126 {put_term_unicode(n,out);return;}
            if !ordinary(c)&&c!=b'%' {word=false;}
            if !operator(c) {symbol=false;}
        }
        let plain=n.len()>0&&!super::notation::equal(n,b"|-")&&(!(b'0'<=n[0]&&n[0]<=b'9')&&word||symbol);
        assert(plain==holtrace_spec::presentation::term::plain(n@));
        ascii(n,plain,out);
    }
}

pub(super) fn ascii(n:&[u8],plain:bool,out:&mut String)
    ensures final(out)@==old(out)@+(if plain {n@.map_values(|b:u8|b as char)} else { seq!['"']+quote_body(n@)+seq!['"'] })
{
        if !plain {out.push('"');}
        let ghost start=out@;
        for i in 0..n.len()
            invariant out@==start+(if plain {n@.take(i as int).map_values(|c:u8|c as char)} else {quote_body(n@.take(i as int))})
        {
            let c=n[i];
            if !plain&&(c==b'\\'||c==b'"') {out.push('\\');}
            out.push(c as char);
            assert(n@.take(i+1int).drop_last() =~= n@.take(i as int));
            assert(n@.take(i+1int).map_values(|b:u8|b as char) =~= n@.take(i as int).map_values(|b:u8|b as char).push(c as char));
        }
        assert(n@.take(n.len() as int) =~= n@);
        if !plain {out.push('"');}
}

pub(super) uninterp spec fn unicode_term_name(n:Name)->Seq<char>;

#[verifier::external_body]
fn put_term_unicode(n:&[u8],out:&mut String)
    requires !holtrace_spec::spelling::printable_name(n@)
    ensures final(out)@==old(out)@+unicode_term_name(n@)
{
    let raw=String::from_utf8_lossy(n);
    let s:String=raw.chars().flat_map(|c|if c.is_control(){c.escape_default().collect::<Vec<_>>()}else{vec![c]}).collect();
    if s.contains([' ', '(', ')', '"']) {out.push_str(&format!("{s:?}"));}
    else {out.push_str(&s);}
}

}
