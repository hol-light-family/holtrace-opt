use crate::hol::{Name,Ty};
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub const LONGEST:usize=1<<20;
pub type NameText=spec_fn(Name)->Seq<char>;

pub open spec fn full(s:Seq<char>)->bool {vstd::utf8::encode_utf8(s).len()>LONGEST}

pub open spec fn standard(c:u8)->bool {
    b'a'<=c<=b'z' || b'A'<=c<=b'Z' || b'0'<=c<=b'9' || c==b'_' || c==b'?' || c==b'\''
}

pub open spec fn quote_body(n:Name)->Seq<char>
    decreases n.len()
{
    if n.len()==0 {seq![]} else {
        let c=n.last();
        let prefix=quote_body(n.drop_last());
        if c==b'\\'||c==b'"'{prefix.push('\\').push(c as char)}else{prefix.push(c as char)}
    }
}

pub open spec fn ascii_type_name(n:Name)->Seq<char> {
    if (n.len()==0 || n[0]!=b'\'') && forall|i:int|0<=i<n.len() ==> standard(#[trigger] n[i]) {
        n.map_values(|b:u8|b as char)
    } else { seq!['"']+quote_body(n)+seq!['"'] }
}

pub open spec fn ty(t:Ty,outer:u8,s:Seq<char>,declared:Set<Name>,label:NameText)->Seq<char>
    decreases t, 0nat
{
    if full(s) {s} else {
        match t {
            Ty::Var(n)=>s+(if declared.contains(n){seq!['\'']}else{seq![]})+label(n),
            Ty::App(n,xs)=>if xs.len()==0 {s+label(n)}
                else if is_fun(t) {
                    let start=if outer>0{s.push('(')}else{s};
                    let a=ty(xs[0],1,start,declared,label);
                    let b=ty(xs[1],0,a+seq!['-','>'],declared,label);
                    if outer>0{b.push(')')}else{b}
                } else {arguments(xs,s,declared,label).push(')')+label(n)}
        }
    }
}

pub open spec fn arguments(xs:Seq<Ty>,s:Seq<char>,declared:Set<Name>,label:NameText)->Seq<char>
    decreases xs, 1nat
{
    if xs.len()==0 {s} else {
        let before=arguments(xs.drop_last(),s,declared,label);
        ty(xs.last(),0,before.push(if xs.len()==1 {'('}else{','}),declared,label)
    }
}
}
