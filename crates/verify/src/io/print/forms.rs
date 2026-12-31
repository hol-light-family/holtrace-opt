use super::{notation,numbers,Show};
use crate::kernel::arena::*;
use holtrace_spec::presentation::{self,term::*};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub(super) enum Printed {
    Var(u32,u32), Const(u32,u32), Number(u128), Binder(char,u32,u32,u32,u32),
    Infix(u32,u8,bool,u32,u32), Neg(u32), Apply(u32,u32)
}

impl Printed {
    pub(super) open spec fn form(&self,a:&Arena)->Form {
        match *self {
            Self::Var(n,y)=>Form::Variable(a.nv@[n as int],a.tv@[y as int]),
            Self::Const(n,y)=>Form::Constant(a.nv@[n as int],a.tv@[y as int]),
            Self::Number(v)=>Form::Number(v as nat),
            Self::Binder(q,v,n,y,b)=>Form::Binder(q,a.nv@[n as int],a.tv@[y as int],a.mv@[b as int]),
            Self::Infix(n,k,r,l,x)=>Form::Infix(a.nv@[n as int],k,r,a.mv@[l as int],a.mv@[x as int]),
            Self::Neg(x)=>Form::Neg(a.mv@[x as int]),
            Self::Apply(f,x)=>Form::Apply(a.mv@[f as int],a.mv@[x as int]),
        }
    }
    pub(super) open spec fn ready(&self,a:&Arena,id:u32)->bool {
        match *self {
            Self::Var(n,y)|Self::Const(n,y)=>n<a.nv@.len() && y<a.tv@.len(),
            Self::Binder(_,v,n,y,b)=>n<a.nv@.len() && y<a.tv@.len() && b<id && v<a.mv@.len() &&
                a.mv@[v as int]==Tm::Var(a.nv@[n as int],a.tv@[y as int]),
            Self::Infix(n,k,r,l,x)=>n<a.nv@.len() && k<30 && l<id && x<id,
            Self::Neg(x)=>x<id, Self::Apply(f,x)=>f<id && x<id,Self::Number(_)=>true,
        }
    }
}

pub(super) fn quant(n:&[u8])->(r:Option<char>)
    ensures r==quantifier(n@)
{
    if notation::equal(n,b"!"){Some('!')}else if notation::equal(n,b"?"){Some('?')}
    else if notation::equal(n,b"@"){Some('@')}else{None}
}

pub(super) fn root(sh:&Show,id:u32)->(r:Printed)
    requires sh.knows(sh.state@),id<sh.a.mv@.len()
    ensures r.form(sh.a)==form(sh.state@,sh.a.mv@[id as int]),r.ready(sh.a,id)
{
    let a=sh.a;proof {reveal(Arena::wf_names);}
    match a.node(id) {
        TmNode::Var(n,y)=>Printed::Var(n,y),TmNode::Const(n,y)=>Printed::Const(n,y),
        TmNode::Abs(v,b)=>{
            let TmNode::Var(n,y)=a.node(v) else {unreachable!()};
            Printed::Binder('\\',v,n,y,b)
        },
        TmNode::Comb(f,x)=>{
            if let Some(n)=numbers::number(sh,id) {return Printed::Number(n);}
            let h=numbers::constant(sh,f,1);
            if let Some(n)=h {
                if let Some(q)=quant(&a.names[n as usize]) {
                    if let TmNode::Abs(v,b)=a.node(x){
                        let TmNode::Var(n,y)=a.node(v) else {unreachable!()};
                        return Printed::Binder(q,v,n,y,b);
                    }
                }
            }
            if let TmNode::Comb(op,l)=a.node(f) {
                if let Some(n)=numbers::constant(sh,op,2) {
                    if let Some((k,r))=notation::infix(&a.names[n as usize]){
                        return Printed::Infix(n,k,r,l,x);
                    }
                }
            }
            if let Some(n)=h {if notation::equal(&a.names[n as usize],b"~"){return Printed::Neg(x);}}
            Printed::Apply(f,x)
        }
    }
}
}
