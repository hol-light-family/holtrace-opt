//! Terms in the report of `validate`, in HOL Light's notation. `form` chooses
//! the notation for a term, and `render` writes it.
use crate::trace::{state::*,syntax::*};
use crate::presentation::*;
use vstd::prelude::*;
verus! {

/// The name of a constant that needs no type annotation with `args` arguments
pub open spec fn head(s:St,t:Tm,args:nat)->Option<Name>{
    match t {Tm::Const(n,_) if s.consts.dom().contains(n) && exposed(s.consts[n],args)=>Some(n),_=>None}
}

/// The value of a numeral's binary digits, of which at most `remaining` are read
pub open spec fn bits(s:St,t:Tm,remaining:nat)->Option<nat>
    decreases t
{
    match t {
        Tm::Comb(f,x) if remaining>0=>{
            let op=head(s,*f,1);
            if op==Some(b"BIT0"@) || op==Some(b"BIT1"@) {
                match bits(s,*x,(remaining-1) as nat) {Some(n)=>Some(2*n+if op==Some(b"BIT1"@){1nat}else{0nat}),None=>None}
            } else {None}
        },
        _=>if head(s,t,0)==Some(b"_0"@) {Some(0)} else {None},
    }
}

/// The value of `NUMERAL n`, for at most 128 binary digits
pub open spec fn numeral(s:St,t:Tm)->Option<nat> {
    match t {
        Tm::Comb(f,x) if head(s,*f,1)==Some(b"NUMERAL"@)=>bits(s,*x,128),
        _=>None,
    }
}

/// n in decimal
pub open spec fn decimal(n:nat)->Seq<char>
    decreases n
{
    if n<10 {seq![((48+n) as u8) as char]}
    else {decimal(n/10).push(((48+n%10) as u8) as char)}
}

/// The notation for a term
pub enum Form {
    Variable(Name,Ty), Constant(Name,Ty), Number(nat),
    Binder(char,Name,Ty,Tm), Infix(Name,u8,bool,Tm,Tm), Neg(Tm), Apply(Tm,Tm),
}

/// Constants that are written as binders
pub open spec fn quantifier(n:Name)->Option<char>{
    if n==b"!"@ {Some('!')} else if n==b"?"@ {Some('?')} else if n==b"@"@ {Some('@')} else {None}
}

/// Operators that stand in brackets if they have no arguments
pub open spec fn bare_operator(n:Name)->bool {
    infix(n) is Some || quantifier(n) is Some || n==b"~"@
}

/// Chooses the notation from the outermost constant and its arguments
pub open spec fn form(s:St,t:Tm)->Form {
    match t {
        Tm::Var(n,y)=>Form::Variable(n,y),
        Tm::Const(n,y)=>Form::Constant(n,y),
        Tm::Abs(n,y,b)=>Form::Binder('\\',n,y,*b),
        Tm::Comb(f,x)=>{
            if let Some(v)=numeral(s,t) {Form::Number(v)}
            else {
                let h=head(s,*f,1);
                let q=match h {Some(n)=>quantifier(n),None=>None};
                if q is Some && *x is Abs {Form::Binder(q->Some_0,x->Abs_0,x->Abs_1,*x->Abs_2)}
                else {
                    let op=match *f {Tm::Comb(o,_)=>head(s,*o,2),_=>None};
                    let inf=match op {Some(n)=>infix(n),None=>None};
                    if let Some((k,r))=inf {Form::Infix(op->Some_0,k,r,*f->Comb_1,*x)}
                    else if h==Some(b"~"@) {Form::Neg(*x)}
                    else {Form::Apply(*f,*x)}
                }
            }
        },
    }
}

/// Characters of operators such as `==>`. Blanks, quotes, brackets and the
/// punctuation of the report are not among them.
pub open spec fn symbolic(c:u8)->bool {
    33<=c<=126 && !text::standard(c) && c!=b'"' && c!=b'(' && c!=b')' && c!=b'[' && c!=b']'
        && c!=b'{' && c!=b'}' && c!=b':' && c!=b';'
}

/// Names that need no quotes: a word that does not start with a digit, or an
/// operator other than the turnstile. HOL Light's generated names contain `%`.
pub open spec fn plain(n:Name)->bool {
    n.len()>0 && n!=b"|-"@ && (
        !(b'0'<=n[0]<=b'9') && (forall|i:int|0<=i<n.len() ==> text::standard(#[trigger] n[i]) || n[i]==b'%')
        || forall|i:int|0<=i<n.len() ==> symbolic(#[trigger] n[i]))
}

/// A name in a term, in quotes if it could be read as something else
pub open spec fn ascii_term_name(n:Name)->Seq<char>{
    if plain(n) {n.map_values(|b:u8|b as char)}
    else {seq!['"']+text::quote_body(n)+seq!['"']}
}

/// Appends the bracket c if needed
pub open spec fn paren(s:Seq<char>,needed:bool,c:char)->Seq<char> {
    if needed {s.push(c)} else {s}
}

/// Appends the text of t to `out`. `outer` is the binding strength of the context,
/// `args` the number of arguments that follow t, and `bound` the enclosing
/// binders. A free variable is written `(x:ty)`. A constant that could be taken for
/// a variable is written `(const c)`, or `(const c:ty)` if it needs its type.
pub open spec fn render(s:St,t:Tm,outer:u8,args:nat,bound:Seq<Tm>,out:Seq<char>,
    term_name:text::NameText,type_name:text::NameText)->Seq<char>
    decreases size(t) via render_decreases
{
    if text::full(out){out}
    else {match form(s,t) {
        Form::Variable(n,y)=>if crate::presentation::bound(bound,t) {out+term_name(n)} else {
            text::ty(y,0,(out.push('(')+term_name(n)).push(':'),s.tycons.dom(),type_name).push(')')
        },
        Form::Constant(n,y)=>{
            let label=if bare_operator(n) {seq!['(']+term_name(n)+seq![')']} else {term_name(n)};
            if head(s,t,args) is Some {
                if crate::presentation::shadowed(bound,n) {(out+"(const "@+label).push(')')} else {out+label}
            } else {
                text::ty(y,0,(out+"(const "@+label).push(':'),s.tycons.dom(),type_name).push(')')
            }
        },
        Form::Number(v)=>out+decimal(v),
        Form::Binder(ch,n,y,b)=>{
            let open=paren(out,outer>0,'(').push(ch);
            let a=text::ty(y,0,(open+term_name(n)).push(':'),s.tycons.dom(),type_name)+seq!['.',' '];
            paren(render(s,b,0,0,bound.push(Tm::Var(n,y)),a,term_name,type_name),outer>0,')')
        },
        Form::Infix(n,k,r,l,x)=>{
            let open=paren(out,outer>k,'(');
            let mid=render(s,l,(k+1) as u8,0,bound,open,term_name,type_name);
            let right=(mid.push(' ')+n.map_values(|c:u8|c as char)).push(' ');
            paren(render(s,x,if r{k}else{(k+1) as u8},0,bound,right,term_name,type_name),outer>k,')')
        },
        Form::Neg(x)=>paren(render(s,x,31,0,bound,paren(out,outer>30,'(').push('~'),term_name,type_name),outer>30,')'),
        Form::Apply(f,x)=>{
            let open=paren(out,outer>30,'(');
            let mid=render(s,f,30,args+1,bound,open,term_name,type_name);
            paren(render(s,x,31,0,bound,mid.push(' '),term_name,type_name),outer>30,')')
        },
    }}
}

#[verifier::decreases_by]
proof fn render_decreases(s:St,t:Tm,outer:u8,args:nat,bound:Seq<Tm>,out:Seq<char>,
    term_name:text::NameText,type_name:text::NameText)
{
    reveal_with_fuel(size,3);
    match t {Tm::Comb(f,x)=>{match (*f,*x) {_=>{}}},_=>{}}
}

/// The text of a whole term, with a remark if it passed the limit
pub open spec fn statement(s:St,t:Tm,term_name:text::NameText,type_name:text::NameText)->Seq<char> {
    let bytes=render(s,t,0,0,seq![],seq![],term_name,type_name);
    if text::full(bytes) {bytes+" ... (too long)"@} else {bytes}
}

}
