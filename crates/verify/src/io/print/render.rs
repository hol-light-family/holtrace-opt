use super::{forms::{self,Printed},notation,types::{self,Labels,RustLabels},numbers,Show};
use crate::kernel::arena::*;
use holtrace_spec::{presentation::{self,term::*,text::*},trace::syntax::*};
use vstd::prelude::*;
use vstd::string::*;

verus! {

fn mark(out:&mut String,needed:bool,ch:char)
    ensures final(out)@==paren(old(out)@,needed,ch)
{if needed {out.push(ch);}}

fn type_mark<L:Labels>(sh:&Show,y:u32,out:&mut String,l:&L)
    requires sh.knows(sh.state@),l.valid(sh.a),y<sh.a.tv@.len()
    ensures final(out)@==ty(sh.a.tv@[y as int],0,old(out)@.push(':'),sh.state@.tycons.dom(),l.type_text()).push(')')
{
    out.push(':');types::write_type(sh,y,0,out,l);out.push(')');
}

fn op(n:&[u8])->(r:bool) ensures r==bare_operator(n@)
{notation::infix(n).is_some() || forms::quant(n).is_some() || notation::equal(n,b"~")}

fn raw(n:&[u8],out:&mut String)
    ensures final(out)@==old(out)@+n@.map_values(|b:u8|b as char)
{
    for i in 0..n.len()
        invariant out@==old(out)@+n@.take(i as int).map_values(|b:u8|b as char)
    {
        out.push(n[i] as char);
        assert(n@.take(i+1int).map_values(|b:u8|b as char) =~= n@.take(i as int).map_values(|b:u8|b as char).push(n@[i as int] as char));
    }
    assert(n@.take(n.len() as int) =~= n@);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(24)]
fn draw<L:Labels>(sh:&Show,id:u32,outer:u8,args:u64,stack:&mut Vec<u32>,out:&mut String,l:&L)
    requires sh.knows(sh.state@),l.valid(sh.a),id<sh.a.mv@.len(),args+id<=u64::MAX,
        forall|j:int|0<=j<old(stack).len() ==> (#[trigger] old(stack)@[j])<sh.a.mv@.len()
    ensures final(stack)@==old(stack)@,
        final(out)@==render(sh.state@,sh.a.mv@[id as int],outer,args as nat,
            old(stack)@.map_values(|v:u32|sh.a.mv@[v as int]),old(out)@,l.term_text(),l.type_text())
    decreases id
{
    let a=sh.a;let ghost s=sh.state@;let ghost t=a.mv@[id as int];let ghost start=out@;
    let ghost ctx=stack@.map_values(|v:u32|a.mv@[v as int]);
    let len=out.as_str().as_bytes().len();assert(len==vstd::utf8::encode_utf8(start).len());
    if len>LONGEST{return;}
    proof {reveal(Arena::wf_names);}
    assert(!full(start));
    let ghost result=render(s,t,outer,args as nat,ctx,start,l.term_text(),l.type_text());
    let z=forms::root(sh,id);
    assert(z.form(a)==form(s,t));
    match z {
        Printed::Var(n,y)=>{
            assert(t is Var) by {match t {_=>{}}}
            let is_bound=notation::bound(a,stack,id);
            if !is_bound {out.push('(');}
            l.put_term(a,n,out);
            if !is_bound {type_mark(sh,y,out,l);}
            assert(out@==result);
        },
        Printed::Const(n,y)=>{
            assert(t is Const && t->Const_0==a.nv@[n as int]) by {match t {_=>{}}}
            let fixed=sh.is_fixed(n,args);
            let hidden=notation::shadowed(a,stack,n);
            if !fixed||hidden {out.push_str("(const ");}
            let ghost before=out@;
            let ghost name_term=(l.term_text())(a.nv@[n as int]);
            let decorate=op(&a.names[n as usize]);
            mark(out,decorate,'(');l.put_term(a,n,out);mark(out,decorate,')');
            let ghost label=if decorate {seq!['(']+name_term+seq![')']}else{name_term};
            assert(out@ =~= before+label);
            assert(before =~= if !fixed||hidden {start+"(const "@}else{start});
            assert(fixed==(head(s,t,args as nat) is Some));
            if !fixed {type_mark(sh,y,out,l);} else if hidden {out.push(')');}
            assert(out@==result);
        },
        Printed::Number(v)=>{numbers::put(v,out);assert(out@==result);},
        Printed::Binder(ch,v,n,y,b)=>{
            mark(out,outer>0,'(');out.push(ch);l.put_term(a,n,out);out.push(':');
            types::write_type(sh,y,0,out,l);let ghost typed=out@;out.push('.');out.push(' ');
            assert(out@ =~= typed+seq!['.',' ']);
            stack.push(v);
            assert(stack@.map_values(|v:u32|a.mv@[v as int]) =~= ctx.push(Tm::Var(a.nv@[n as int],a.tv@[y as int])));
            draw(sh,b,0,0,stack,out,l);stack.pop();mark(out,outer>0,')');
            assert(stack@ =~= old(stack)@);assert(out@==result);
        },
        Printed::Infix(n,k,right,f,x)=>{
            mark(out,outer>k,'(');draw(sh,f,k+1,0,stack,out,l);
            out.push(' ');raw(&a.names[n as usize],out);out.push(' ');
            draw(sh,x,if right{k}else{k+1},0,stack,out,l);
            mark(out,outer>k,')');assert(out@==result);
        },
        Printed::Neg(x)=>{
            mark(out,outer>30,'(');out.push('~');draw(sh,x,31,0,stack,out,l);mark(out,outer>30,')');assert(out@==result);
        },
        Printed::Apply(f,x)=>{
            mark(out,outer>30,'(');draw(sh,f,30,args+1,stack,out,l);out.push(' ');
            draw(sh,x,31,0,stack,out,l);mark(out,outer>30,')');assert(out@==result);
        },
    }
}

pub(super) fn statement_text(sh:&Show,id:u32)->(r:String)
    requires sh.knows(sh.state@),id<sh.a.mv@.len()
    ensures r@==statement(sh.state@,sh.a.mv@[id as int],RustLabels(Ghost(sh.a.wire@)).term_text(),RustLabels(Ghost(sh.a.wire@)).type_text())
{
    let mut out=String::new();let mut bound=Vec::new();
    draw(sh,id,0,0,&mut bound,&mut out,&RustLabels(Ghost(sh.a.wire@)));
    assert(bound@.map_values(|v:u32|sh.a.mv@[v as int]) =~= seq![]);
    let len=out.as_str().as_bytes().len();assert(len==vstd::utf8::encode_utf8(out@).len());
    if len>LONGEST {out.push_str(" ... (too long)");}
    out
}

}
