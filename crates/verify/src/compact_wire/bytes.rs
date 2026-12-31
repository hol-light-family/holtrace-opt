//! Reading the source symbols used by expressions and macro bodies.
#![allow(unexpected_cfgs)]
use super::format::{digit, read_number, read_op, Symbol};
#[cfg(all(feature = "wire-proof", verus_keep_ghost))]
use holtrace_spec::compact::wire as grammar;
#[cfg(feature = "wire-proof")]
use vstd::prelude::*;
#[cfg(all(feature = "wire-proof", verus_keep_ghost))]
use vstd::string::*;

/// Decode one complete expression symbol from the input. Errors can leave a
/// partially consumed token, since replay stops at the first syntax error.
#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures
    final(rest)@.len() <= old(rest)@.len(),
    match r {
        Ok(s) => grammar::token(old(rest)@,0) matches Some((x,j))
            && x == s.view() && final(rest)@ == old(rest)@.skip(j),
        Err(_) => grammar::token(old(rest)@,0) is None,
    }))]
pub(crate) fn read_symbol(rest: &mut &[u8]) -> Result<Symbol, &'static str> {
    if rest.is_empty() {
        return Err("the expression is not complete");
    }
    let c = rest[0];
    let op = match read_op(c) {
        Some(op) => op,
        None => return Err("unknown symbol"),
    };
    *rest = &rest[1..];
    let number = if op.has_number() {
        if rest.is_empty() || digit(rest[0]).is_none() {
            return Err("a number is expected");
        }
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        proof! {
            let original = old(rest)@;
            grammar::digit_suffix(original,1,1,0);
            grammar::digit_bounds(original,1,0);
        }
        match read_number(rest) {
            Some(n) => n,
            None => return Err("a number is too large"),
        }
    } else {
        0
    };
    if op.letter() == b'Y' && number >= 0x4000_0000 {
        return Err("a number is too large for 30 binary digits");
    }
    #[cfg(feature = "wire-proof")]
    proof! {
        let original = old(rest)@;
        if grammar::numbered(c) {
            let j = grammar::number(original,1,false).end;
            assert(original.skip(1).skip(j-1) =~= original.skip(j));
        }
    }
    Ok(Symbol { op, number })
}

/// The optional separating blank belongs to the preceding number.
#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures
    match r {
        Ok(n) => grammar::number(old(rest)@,0,blank).value == n
            && 0 < grammar::number(old(rest)@,0,blank).end <= old(rest)@.len()
            && final(rest)@ == old(rest)@.skip(grammar::number(old(rest)@,0,blank).end),
        Err(_) => grammar::number(old(rest)@,0,blank).end < 0 && final(rest)@.len() <= old(rest)@.len(),
    }))]
pub(crate) fn required_number(rest: &mut &[u8], blank: bool) -> Result<u32, &'static str> {
    if rest.is_empty() || digit(rest[0]).is_none() {
        return Err("a number is expected");
    }
    let n = match read_number(rest) {
        Some(n) => n,
        None => return Err("a number is too large"),
    };
    #[cfg(feature = "wire-proof")]
    proof! {
        let b=old(rest)@;
        grammar::digit_bounds(b,1,(holtrace_spec::compact::wire::digit_value(b[0])) as nat);
        let j=grammar::digits(b,0,0).end;
        if j<b.len() { assert(b.skip(j)[0] == b[j]); }
        if j<b.len() { assert(b.skip(j).skip(1) =~= b.skip(j+1)); }
    }
    if blank && !rest.is_empty() && rest[0] == b' ' {
        *rest = &rest[1..];
    }
    Ok(n)
}

#[cfg_attr(feature = "wire-proof", verus_verify)]
pub const HEADER_TEXT: &str = "HOLTrace-c ";

#[cfg_attr(feature = "wire-proof", verus_spec(r => ensures
    match r {
        Ok(n) => grammar::header_body(b@) == Some(n as nat),
        Err(_) => grammar::header_body(b@) is None,
    }))]
pub(crate) fn header(b: &[u8]) -> Result<u32, &'static str> {
    let prefix = HEADER_TEXT.as_bytes();
    if b.len() < prefix.len() {
        return Err("not a HOLTrace-c file: unknown first line");
    }
    let mut i = 0;
    while i < prefix.len() {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([
            verus_proof_expr!(prefix@ == grammar::HEADER.spec_bytes() && i <= prefix.len() && prefix.len() <= b.len() && b@.take(i as int)==prefix@.take(i as int)),
        ]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((prefix.len() - i,));
        if b[i] != prefix[i] {
            #[cfg(feature = "wire-proof")]
            proof! { assert(b@.take(prefix.len() as int)[i as int]==b@[i as int]);
            assert(b@.take(prefix.len() as int)!=prefix@); }
            return Err("not a HOLTrace-c file: unknown first line");
        }
        #[cfg(feature = "wire-proof")]
        proof! { assert(b@.take(i as int+1) =~= prefix@.take(i as int+1)); }
        i += 1;
    }
    #[cfg(feature = "wire-proof")]
    proof! {
        assert(prefix@.take(prefix.len() as int)==prefix@);
        grammar::number_suffix(b@,i as int,i as int,false);
    }
    let mut rest = &b[i..];
    let n = required_number(&mut rest, false)?;
    if rest.is_empty() {
        Ok(n)
    } else {
        Err("text after the number in the first line")
    }
}

/// Tokenize a macro body; an empty body is legal.
#[cfg_attr(feature="wire-proof",verus_spec(r => ensures
    final(rest)@.len() <= old(rest)@.len(),
    match r {
        Ok(v) => grammar::symbols(old(rest)@,0)==Some(v@.map_values(|s:Symbol|s.view())) && final(rest)@.len()==0,
        Err(_) => grammar::symbols(old(rest)@,0) is None,
    }))]
pub(crate) fn macro_body(rest: &mut &[u8]) -> Result<Vec<Symbol>, &'static str> {
    let mut v = Vec::new();
    while !rest.is_empty() {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([verus_proof_expr!({
            let b=old(rest)@;
            let i=b.len()-rest@.len();
            let a=v@.map_values(|x:Symbol|x.view());
            &&& 0 <= i <= b.len() && rest@ == b.skip(i)
            &&& grammar::symbols(b,0)==match grammar::symbols(b,i) { Some(xs) => Some(a+xs), None => None }
        })]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((rest.len(),));
        #[cfg(feature = "wire-proof")]
        proof! {
            let b=old(rest)@;
            grammar::token_suffix(b,b.len()-rest@.len());
        }
        let s = read_symbol(rest)?;
        v.push(s);
        #[cfg(feature = "wire-proof")]
        proof! {
            let b=old(rest)@;
            let i=b.len()-rest@.len();
            let a=v@.drop_last().map_values(|x:Symbol|x.view());
            assert(v@.map_values(|x:Symbol|x.view()) =~= a.push(s.view()));
            if let Some(xs)=grammar::symbols(b,i) {
                assert(a+(seq![s.view()]+xs) =~= a.push(s.view())+xs);
            }
        }
    }
    Ok(v)
}

/// An absolute reference and the position following it, for replay errors.
#[cfg_attr(feature = "wire-proof", verus_verify)]
#[derive(Clone, Copy)]
pub struct Ref {
    pub id: u32,
    pub end: usize,
}

#[cfg_attr(feature = "wire-proof", verus_verify)]
pub enum Plain<'a> {
    TyVar(&'a [u8]),
    TyApp(Vec<Ref>, &'a [u8]),
    Const(Ref, &'a [u8]),
    Var(Ref, &'a [u8]),
    Axiom(Ref),
    Def(Ref, &'a [u8]),
    TyDef(Ref, Ref, Ref, &'a [u8]),
    TyDef2(Ref),
    Name(Ref, &'a [u8]),
}

#[cfg(feature = "wire-proof")]
verus! {
impl<'a> Plain<'a> {
    pub open spec fn view(&self) -> grammar::Command {
        use grammar::Command;
        match *self {
            Plain::TyVar(n) => Command::TyVar(n@),
            Plain::TyApp(ref xs,n) => Command::TyApp(n@,xs@.map_values(|r:Ref| r.id as nat)),
            Plain::Const(r,n) => Command::Const(n@,r.id as nat), Plain::Var(r,n) => Command::Var(n@,r.id as nat),
            Plain::Axiom(r) => Command::Axiom(r.id as nat), Plain::Def(r,n) => Command::Def(n@,r.id as nat),
            Plain::TyDef(y,t,h,ns) => Command::TyDef(y.id as nat,t.id as nat,h.id as nat,
                if ns.len() > 0 && ns@[0] == b']' {
                    grammar::delimited(ns@,1,1,seq![]).unwrap_or(seq![])
                } else { seq![] }),
            Plain::TyDef2(r) => Command::TyDef2(r.id as nat), Plain::Name(r,n) => Command::Name(n@,r.id as nat),
        }
    }
}
}

#[cfg_attr(feature="wire-proof",verus_spec(r => requires 0 <= *old(p) <= b.len(), ensures
    match r {
        Ok(x) => x.id == grammar::number(b@,*old(p) as int,true).value
            && x.end == *final(p) && x.end == grammar::number(b@,*old(p) as int,true).end
            && *old(p) < x.end <= b.len(),
        Err(_) => grammar::number(b@,*old(p) as int,true).end < 0 && *final(p)<=b.len(),
    }))]
fn reference(b: &[u8], p: &mut usize) -> Result<Ref, &'static str> {
    #[cfg(feature = "wire-proof")]
    proof! { grammar::number_suffix(b@,*p as int,*p as int,true); }
    let mut rest = &b[*p..];
    let result = required_number(&mut rest, true);
    #[cfg(feature = "wire-proof")]
    proof! {
        let i=*old(p) as int;
        let a=b@.skip(i);
        let j=grammar::number(a,0,true).end;
        assert(a.len()==b@.len()-i);
        if result is Ok { assert(rest@==a.skip(j)); }
    }
    *p = b.len() - rest.len();
    #[cfg(feature = "wire-proof")]
    proof! {
        let f=grammar::number(b@,*old(p) as int,true);
        if result is Ok {
            assert(f.value==result->Ok_0);
            assert(f.end==*p);
            assert(*old(p)<*p);
        } else {
            assert(f.end<0);
            assert(*p<=b.len());
        }
    }
    match result {
        Ok(id) => Ok(Ref { id, end: *p }),
        Err(e) => Err(e),
    }
}

#[cfg_attr(feature="wire-proof",verus_spec(r => requires *old(p)<=b.len(), ensures
    match r {
        Ok(xs) => grammar::arguments(b@,*old(p) as int,n as nat)
            == Some((xs@.map_values(|r:Ref|r.id as nat),*final(p) as int))
            && *final(p)<=b.len(),
        Err(_) => grammar::arguments(b@,*old(p) as int,n as nat) is None && *final(p)<=b.len(),
    }))]
fn arguments(b: &[u8], p: &mut usize, n: u32) -> Result<Vec<Ref>, &'static str> {
    let mut xs = Vec::new();
    while xs.len() < n as usize {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([verus_proof_expr!({
            let start=*old(p) as int;
            let args=xs@.map_values(|r:Ref|r.id as nat);
            &&& xs.len()<=n && *p<=b.len()
            &&& grammar::arguments(b@,start,n as nat) ==
                match grammar::arguments(b@,*p as int,(n-xs.len()) as nat) {
                    Some((ys,k)) => Some((args+ys,k)), None=>None,
                }
        })]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((n as usize - xs.len(),));
        let x = reference(b, p)?;
        xs.push(x);
        #[cfg(feature = "wire-proof")]
        proof! {
            let prev=xs@.drop_last().map_values(|r:Ref|r.id as nat);
            assert(xs@.map_values(|r:Ref|r.id as nat) =~= prev.push(x.id as nat));
            if let Some((ys,_))=grammar::arguments(b@,*p as int,(n-xs.len()) as nat) {
                assert(prev+(seq![x.id as nat]+ys) =~= prev.push(x.id as nat)+ys);
            }
        }
    }
    Ok(xs)
}

#[cfg_attr(feature="wire-proof",verus_spec(r => ensures
    r == (grammar::delimited(b@,1,1,seq![]) matches Some(xs) && xs.len()>=3
        && b.len()>0 && b@[0]==b']')))]
fn type_names(b: &[u8]) -> bool {
    if b.is_empty() || b[0] != b']' {
        return false;
    }
    let mut i = 1;
    let mut count: usize = 0;
    let mut start = 1;
    #[cfg(feature = "wire-proof")]
    proof_decl! { let ghost mut names=Seq::<Seq<u8>>::empty(); }
    while i < b.len() {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(1<=start<=i<=b.len() && count==names.len() && count<i
            && grammar::delimited(b@,1,1,seq![]) == grammar::delimited(b@,start as int,i as int,names))]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((b.len() - i,));
        #[cfg(feature = "wire-proof")]
        proof! { grammar::delimited_step(b@,start as int,i as int,names); }
        if b[i] == b']' {
            #[cfg(feature = "wire-proof")]
            proof! { names=names.push(b@.subrange(start as int,i as int)); }
            count += 1;
            start = i + 1;
        }
        i += 1;
    }
    #[cfg(feature = "wire-proof")]
    proof! { grammar::delimited_step(b@,start as int,i as int,names); }
    start == i && count >= 3
}

#[cfg_attr(feature="wire-proof",verus_spec(r => ensures r == (forall|i:int|0<=i<b@.len() ==> 32<=#[trigger] b@[i]<=126)))]
fn printable(b: &[u8]) -> bool {
    let mut i = 0;
    while i < b.len() {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i<=b.len() && forall|j:int| 0<=j<i ==> 32<=#[trigger] b@[j]<=126)]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((b.len() - i,));
        if b[i] < 32 || b[i] > 126 {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(feature="wire-proof",verus_spec(r => requires *old(p)==1 && b.len()>0 && grammar::plain_tag(b@[0]), ensures
    *final(p)<=b.len(),
    match r {
        Ok(c) => grammar::printable(b@) && grammar::command_body(b@)==Some(c.view()),
        Err(_) => !grammar::printable(b@) || grammar::command_body(b@) is None,
    }))]
pub(crate) fn plain<'a>(b: &'a [u8], p: &mut usize) -> Result<Plain<'a>, &'static str> {
    #[cfg(feature = "wire-proof")]
    proof! { reveal(grammar::command_body); }
    let op = b[0];
    let c = match op {
        b'a' => Plain::TyVar(&b[1..]),
        b'b' => {
            let first = reference(b, p)?;
            let xs = arguments(b, p, first.id)?;
            Plain::TyApp(xs, &b[*p..])
        }
        b'c' | b'd' | b'C' | b'/' => {
            let x = reference(b, p)?;
            let name = &b[*p..];
            match op {
                b'c' => Plain::Const(x, name),
                b'd' => Plain::Var(x, name),
                b'C' => Plain::Def(x, name),
                _ => Plain::Name(x, name),
            }
        }
        b'X' | b'D' => {
            let x = reference(b, p)?;
            if *p != b.len() {
                return Err("the line goes on after its number");
            }
            if op == b'X' {
                Plain::Axiom(x)
            } else {
                Plain::TyDef2(x)
            }
        }
        b'A' => {
            let y = reference(b, p)?;
            let t = reference(b, p)?;
            let h = reference(b, p)?;
            let ns = &b[*p..];
            if !ns.is_empty() {
                #[cfg(feature = "wire-proof")]
                proof! { grammar::delimited_suffix(b@,*p as int,*p as int+1,*p as int+1,seq![]); }
            }
            if !type_names(ns) {
                *p = b.len();
                return Err("type definition: bad names");
            }
            Plain::TyDef(y, t, h, ns)
        }
        _ => return Err("unknown kind of line"),
    };
    if *p == b.len() && op != b'X' && op != b'D' && op != b'A' {
        return Err("a name is missing");
    }
    if !printable(b) {
        *p = b.len();
        return Err("a name has a character that is not printable ASCII");
    }
    *p = b.len();
    Ok(c)
}

/// Return the payload up to the next LF, including empty payloads between
/// adjacent delimiters. A nonempty suffix without LF is a truncation error.
#[cfg_attr(feature="wire-proof",verus_spec(r => ensures
    match r {
        Ok(Some(line)) => old(rest)@ == line@ + seq![10u8] + final(rest)@
            && forall|i:int| 0<=i<line@.len() ==> #[trigger] line@[i]!=10u8,
        Ok(None) => old(rest)@.len()==0 && final(rest)@.len()==0,
        Err(_) => old(rest)@.len()>0 && !(old(rest)@.contains(10u8)) && final(rest)@ == old(rest)@,
    }))]
pub(crate) fn line<'a>(rest: &mut &'a [u8]) -> Result<Option<&'a [u8]>, &'static str> {
    let b = *rest;
    if b.is_empty() {
        return Ok(None);
    }
    let mut i = 0;
    while i < b.len() {
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        invariant([
            verus_proof_expr!(i<=b.len() && b.len()>0 && b==*rest && b==*old(rest) && forall|j:int|0<=j<i ==> #[trigger] b@[j]!=10u8),
        ]);
        #[cfg(all(feature = "wire-proof", verus_keep_ghost_body))]
        decreases((b.len() - i,));
        if b[i] == b'\n' {
            #[cfg(feature = "wire-proof")]
            proof! { assert(b@ =~= b@.take(i as int)+seq![10u8]+b@.skip(i as int+1)); }
            *rest = &b[i + 1..];
            return Ok(Some(&b[..i]));
        }
        i += 1;
    }
    Err("the last line does not end with a newline: is the file complete?")
}
