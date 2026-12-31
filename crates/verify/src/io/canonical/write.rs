//! Canonical compact byte spellings for a decoded ordinary instruction.
use crate::kernel::{ops::*,replay::*,arena::*};
use holtrace_spec::{compact::{self as model,explicit,wire,write},spelling};
use holtrace_spec::trace::{state::St,syntax::Tm};
use vstd::prelude::*;

verus! {

fn field(n:u32,out:&mut Vec<u8>)
    ensures final(out)@==old(out)@+spelling::field(n as nat)
{
    crate::compact_wire::format::write_number(n,out);
    out.push(b' ');
}

fn operand(op:u8,n:u32,out:&mut Vec<u8>)
    requires wire::numbered(op)
    ensures final(out)@==old(out)@+write::tokens(seq![explicit::sym(op,n as nat)])
{
    out.push(op);
    crate::compact_wire::format::write_number(n,out);
    assert(old(out)@.push(op)==old(out)@ + seq![op]);
    reveal_with_fuel(write::tokens,2);
    assert(seq![explicit::sym(op,n as nat)].drop_first()==Seq::<wire::Symbol>::empty());
}

proof fn tokens_join(a:wire::Symbols,b:wire::Symbols)
    ensures write::tokens(a+b)==write::tokens(a)+write::tokens(b)
    decreases a.len()
{
    if a.len()>0 {
        assert((a+b).drop_first() =~= a.drop_first()+b);
        tokens_join(a.drop_first(),b);
    } else {assert(a+b =~= b);}
}

proof fn fields_join(ns:Seq<nat>,ys:Seq<nat>)
    ensures spelling::numbers(ns+ys)==spelling::numbers(ns)+spelling::numbers(ys)
    decreases ns.len()
{
    if ns.len()>0 {assert((ns+ys).skip(1) =~= ns.skip(1)+ys);fields_join(ns.skip(1),ys);}
    else {assert(ns+ys =~= ys);}
}

fn fields(xs:&Vec<u32>,out:&mut Vec<u8>)
    ensures final(out)@==old(out)@+spelling::numbers(nats(xs@))
{
    let mut i=0usize;
    while i<xs.len()
        invariant i<=xs.len(),out@==old(out)@+spelling::numbers(nats(xs@).take(i as int))
        decreases xs.len()-i
    {
        let ghost before=out@;
        field(xs[i],out);
        proof {
            let a=nats(xs@).take(i as int);let z=seq![xs@[i as int] as nat];
            assert(nats(xs@).take(i+1) =~= a+z);assert(z.skip(1)==Seq::<nat>::empty());fields_join(a,z);
            reveal_with_fuel(spelling::numbers,2);
            assert(spelling::numbers(z)==spelling::field(xs@[i as int] as nat));
            assert(out@==before+spelling::field(xs@[i as int] as nat));
            assert(out@ =~= old(out)@ + spelling::numbers(a+z));
        }
        i+=1;
    }
    assert(nats(xs@).take(i as int) =~= nats(xs@));
}

proof fn names_join(ns:Seq<Seq<u8>>,ys:Seq<Seq<u8>>)
    ensures spelling::delimited(ns+ys)==spelling::delimited(ns)+spelling::delimited(ys)
    decreases ns.len()
{
    if ns.len()>0 {assert((ns+ys).skip(1) =~= ns.skip(1)+ys);names_join(ns.skip(1),ys);}
    else {assert(ns+ys =~= ys);}
}

fn names(xs:&Vec<Vec<u8>>,out:&mut Vec<u8>)
    ensures final(out)@==old(out)@+spelling::delimited(names_of(xs@))
{
    let mut i=0usize;
    while i<xs.len()
        invariant i<=xs.len(),out@==old(out)@+spelling::delimited(names_of(xs@).take(i as int))
        decreases xs.len()-i
    {
        let ghost before=out@;
        out.extend_from_slice(&xs[i]);out.push(b']');
        proof {
            let a=names_of(xs@).take(i as int);let z=seq![xs@[i as int]@];
            assert(names_of(xs@).take(i+1) =~= a+z);assert(z.skip(1)==Seq::<Seq<u8>>::empty());names_join(a,z);
            reveal_with_fuel(spelling::delimited,2);
            assert(spelling::delimited(z)==xs@[i as int]@.push(b']'));
            assert(out@ =~= old(out)@+spelling::delimited(a+z));
        }
        i+=1;
    }
    assert(names_of(xs@).take(i as int) =~= names_of(xs@));
}

fn pair_operands(op:u8,ps:&Vec<(u32,u32)>,out:&mut Vec<u8>)
    requires wire::numbered(op)
    ensures final(out)@==old(out)@+write::tokens(explicit::operands(op,nat2(ps@)))
{
    let mut i=0usize;
    while i<ps.len()
        invariant i<=ps.len(),wire::numbered(op),out@==old(out)@+write::tokens(explicit::operands(op,nat2(ps@).take(i as int)))
        decreases ps.len()-i
    {
        let (a,b)=ps[i];operand(op,a,out);operand(op,b,out);
        proof {
            let qs=nat2(ps@).take(i as int);
            let pair=seq![explicit::sym(op,a as nat),explicit::sym(op,b as nat)];
            let rows=nat2(ps@).take(i+1).map_values(|q:(nat,nat)|seq![explicit::sym(op,q.0),explicit::sym(op,q.1)]);
            assert(rows =~= qs.map_values(|q:(nat,nat)|seq![explicit::sym(op,q.0),explicit::sym(op,q.1)]).push(pair));
            let prev=qs.map_values(|q:(nat,nat)|seq![explicit::sym(op,q.0),explicit::sym(op,q.1)]);
            prev.lemma_flatten_push(pair);
            assert(prev.flatten()==explicit::operands(op,qs)) by {reveal(explicit::operands);}
            assert(rows.flatten()==explicit::operands(op,nat2(ps@).take(i+1))) by {reveal(explicit::operands);}
            assert(explicit::operands(op,nat2(ps@).take(i+1)) =~= explicit::operands(op,qs)+pair);
            tokens_join(explicit::operands(op,qs),pair);
            reveal_with_fuel(write::tokens,3);
        }
        i+=1;
    }
    assert(nat2(ps@).take(i as int) =~= nat2(ps@));
}

pub(super) open spec fn bounded(l:LineX)->bool {
    match l {
        LineX::Inst(_,ps)|LineX::InstType(_,ps)=>ps.len()<=u32::MAX,
        LineX::TyApp(_,xs)=>xs.len()<=u32::MAX,_=>true,
    }
}

fn expression1(out:&mut Vec<u8>,tag:u8,op:u8,arg:u8,n:u32)
    requires !wire::numbered(op),wire::numbered(arg)
    ensures final(out)@==old(out)@+seq![tag]+write::tokens(seq![explicit::sym(op,0),explicit::sym(arg,n as nat)])
{
    out.push(tag);out.push(op);operand(arg,n,out);
    proof { reveal_with_fuel(write::tokens,3); }
}

fn expression2(out:&mut Vec<u8>,tag:u8,op:u8,x:u8,n:u32,y:u8,m:u32)
    requires !wire::numbered(op),wire::numbered(x),wire::numbered(y)
    ensures final(out)@==old(out)@+seq![tag]+write::tokens(seq![explicit::sym(op,0),explicit::sym(x,n as nat),explicit::sym(y,m as nat)])
{
    out.push(tag);out.push(op);operand(x,n,out);operand(y,m,out);
    proof { reveal_with_fuel(write::tokens,4); }
}

fn substitutions(out:&mut Vec<u8>,op:u8,arg:u8,h:u32,ps:&Vec<(u32,u32)>)
    requires wire::numbered(op),wire::numbered(arg),ps.len()<=u32::MAX
    ensures final(out)@==old(out)@+seq![b'=']+write::tokens(
        seq![explicit::sym(op,ps.len() as nat),explicit::sym(b'#',h as nat)]+explicit::operands(arg,nat2(ps@)))
{
    out.push(b'=');operand(op,ps.len() as u32,out);operand(b'#',h,out);pair_operands(arg,ps,out);
    proof {tokens_join(seq![explicit::sym(op,ps.len() as nat),explicit::sym(b'#',h as nat)],explicit::operands(arg,nat2(ps@)));
        reveal_with_fuel(write::tokens,3);}
}



enum Body<'a> {
    TyVar(&'a Vec<u8>),
    TyApp(&'a Vec<u8>, &'a Vec<u32>),
    Named(u8,u32,&'a Vec<u8>),
    Number(u8,u32),
    TyDef(u32,u32,u32,&'a Vec<u8>,&'a Vec<u8>,&'a Vec<u8>,&'a Vec<Vec<u8>>),
    Unary(u8,u32),
    Binary(u8,u8,u8,u32,u8,u32),
    Substitution(u8,u8,u32,&'a Vec<(u32,u32)>),
}

impl Body<'_> {
    spec fn bytes(&self)->Seq<u8> {
        match self {
            Self::TyVar(n)=>seq![b'a']+n@,
            Self::TyApp(n,ys)=>seq![b'b']+spelling::field(ys.len() as nat)+spelling::numbers(nats(ys@))+n@,
            Self::Named(tag,i,n)=>seq![*tag]+spelling::field(*i as nat)+n@,
            Self::Number(tag,i)=>seq![*tag]+spelling::base32(*i as nat),
            Self::TyDef(y,p,h,n,a,b,vs)=>seq![b'A']+spelling::field(*y as nat)+spelling::field(*p as nat)+spelling::field(*h as nat)
                +seq![b']']+spelling::delimited(seq![n@,a@,b@]+names_of(vs@)),
            Self::Unary(op,n)=>seq![b'=']+write::tokens(seq![explicit::sym(*op,0),explicit::sym(b'%',*n as nat)]),
            Self::Binary(tag,op,x,n,y,m)=>seq![*tag]+write::tokens(seq![explicit::sym(*op,0),explicit::sym(*x,*n as nat),explicit::sym(*y,*m as nat)]),
            Self::Substitution(op,arg,h,ps)=>seq![b'=']+write::tokens(seq![explicit::sym(*op,ps.len() as nat),explicit::sym(b'#',*h as nat)]+explicit::operands(*arg,nat2(ps@))),
        }
    }

    spec fn fits(&self)->bool {
        match self {
            Self::TyApp(_,xs)=>xs.len()<=u32::MAX,
            Self::Unary(op,_)=>!wire::numbered(*op),
            Self::Binary(_,op,x,_,y,_)=>!wire::numbered(*op)&&wire::numbered(*x)&&wire::numbered(*y),
            Self::Substitution(op,arg,_,ps)=>wire::numbered(*op)&&wire::numbered(*arg)&&ps.len()<=u32::MAX,
            _=>true,
        }
    }

    fn emit(&self,out:&mut Vec<u8>)
        requires self.fits()
        ensures final(out)@==old(out)@+self.bytes()
    {
        hide(write::tokens);hide(spelling::delimited);hide(spelling::numbers);hide(explicit::operands);
        match self {
            Self::TyVar(n)=>{out.push(b'a');out.extend_from_slice(n);}
            Self::TyApp(n,xs)=>{out.push(b'b');field(xs.len() as u32,out);fields(xs,out);out.extend_from_slice(n);}
            Self::Named(tag,i,n)=>{out.push(*tag);field(*i,out);out.extend_from_slice(n);}
            Self::Number(tag,i)=>{out.push(*tag);crate::compact_wire::format::write_number(*i,out);}
            Self::TyDef(y,p,h,n,a,b,vs)=>{
                out.push(b'A');field(*y,out);field(*p,out);field(*h,out);out.push(b']');
                out.extend_from_slice(n);out.push(b']');out.extend_from_slice(a);out.push(b']');out.extend_from_slice(b);out.push(b']');
                names(vs,out);
                proof {names_join(seq![n@,a@,b@],names_of(vs@));reveal_with_fuel(spelling::delimited,4);}
            }
            Self::Unary(op,n)=>expression1(out,b'=',*op,b'%',*n),
            Self::Binary(tag,op,x,n,y,m)=>expression2(out,*tag,*op,*x,*n,*y,*m),
            Self::Substitution(op,arg,h,ps)=>substitutions(out,*op,*arg,*h,ps),
        }
    }
}

fn body(l:&LineX,ordered:bool,Ghost(s):Ghost<St>)->(b:Option<Body<'_>>)
    requires bounded(*l),model::explicit(l.v()) matches Some(r) ==> ordered==explicit::ordered(s,r)
    ensures b is Some <==> model::explicit(l.v()) is Some,
        b matches Some(v) ==> v.fits() && v.bytes()==write::body(explicit::command_in(s,model::explicit(l.v())->Some_0))
{
    hide(write::tokens);hide(spelling::delimited);hide(spelling::numbers);hide(explicit::operands);
    Some(match l {
        LineX::Claim(_)=>return None,
        LineX::TyVar(n)=>Body::TyVar(n),
        LineX::TyApp(n,xs)=>Body::TyApp(n,xs),
        LineX::Const(n,i)=>Body::Named(b'c',*i,n),
        LineX::Var(n,i)=>Body::Named(b'd',*i,n),
        LineX::Def(n,i)=>Body::Named(b'C',*i,n),
        LineX::Name(n,i)=>Body::Named(b'/',*i,n),
        LineX::Axiom(i)=>Body::Number(b'X',*i),
        LineX::TyDef2(i)=>Body::Number(b'D',*i),
        LineX::TyDef(y,p,h,n,a,b,vs)=>Body::TyDef(*y,*p,*h,n,a,b,vs),
        LineX::Comb(_,f,x)=>Body::Binary(b':',b'@',b'%',*f,b'%',*x),
        LineX::Abs(_,f,x)=>Body::Binary(b':',b'\\',b'%',*f,b'%',*x),
        LineX::Refl(t)=>Body::Unary(b'r',*t),
        LineX::Beta(t)=>Body::Unary(b'b',*t),
        LineX::Assume(t)=>Body::Unary(b'u',*t),
        LineX::AbsR(v,a)=>Body::Binary(b'=',b'f',b'%',*v,b'#',*a),
        LineX::MkComb(a,b)=>Body::Binary(b'=',b'e',b'#',*a,b'#',*b),
        LineX::Trans(a,b)=>Body::Binary(b'=',b'v',b'#',*a,b'#',*b),
        LineX::EqMp(a,b)=>Body::Binary(b'=',b'q',b'#',*a,b'#',*b),
        LineX::Deduct(a,b)=>Body::Binary(b'=',b'z',b'#',*a,b'#',*b),
        LineX::Inst(h,ps)=>Body::Substitution(if ordered{b'o'}else{b's'},b'%',*h,ps),
        LineX::InstType(h,ps)=>Body::Substitution(b't',b'&',*h,ps),
    })
}

pub(super) fn record(l:&LineX,ordered:bool,out:&mut Vec<u8>,Ghost(s):Ghost<St>)
    requires bounded(*l),model::explicit(l.v()) matches Some(r) ==> ordered==explicit::ordered(s,r)
    ensures final(out)@==old(out)@+match model::explicit(l.v()) {
        None=>seq![],Some(r)=>write::body(explicit::command_in(s,r)).push(10u8),
    }
{
    hide(write::body);hide(explicit::command_in);hide(model::explicit);
    if let Some(b)=body(l,ordered,Ghost(s)) {b.emit(out);out.push(10u8);}
}
}
