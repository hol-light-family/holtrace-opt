//! A term expression consumes symbols, may save intermediate terms, and
//! constructs its result in the independently checked ordinary syntax arena.
use super::input::*;
use super::macros::*;
use super::numeral;
use crate::kernel::arena::*;
use holtrace_spec::compact::{cursor,machine,terms};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub struct Tables {
    pub terms:Vec<u32>,
    pub scope:Vec<u32>,
    pub digits:Option<[u32;3]>,
}

pub open spec fn within(ids:Seq<u32>, count:nat)->bool {
    forall|j:int| 0<=j<ids.len() ==> (#[trigger] ids[j])<count
}
pub open spec fn values(a:&Arena, ids:Seq<u32>)->Seq<Tm> {
    ids.map_values(|i:u32| a.mv@[i as int])
}

impl Tables {
    pub open spec fn valid(&self,a:&Arena)->bool {
        within(self.terms@,a.mv@.len()) && within(self.scope@,a.mv@.len())
            && match self.digits {
                Some(d)=>forall|j:int| 0<=j<3 ==> (#[trigger] d[j])<a.mv@.len(), None=>true,
            }
    }

    pub open spec fn apply(&self,a:&Arena,s:machine::State)->machine::State {
        machine::State {
            terms:values(a,self.terms@),scope:values(a,self.scope@),
            digits:match self.digits {Some(d)=>Some((a.mv@[d[0] as int],a.mv@[d[1] as int],a.mv@[d[2] as int])),None=>None},
            ..s
        }
    }
}

pub open spec fn state(s:machine::State, a:&Arena, t:&Tables, ms:&Macros, c:&Input)->machine::State {
    machine::State {input:c.value(),macros:bodies(&ms.rows), ..t.apply(a,s)}
}

pub(crate) proof fn extends(a:&Arena,b:&Arena,t:&Tables,s:machine::State)
    requires a.ext(b), t.valid(b)
    ensures t.valid(a), t.apply(a,s)==t.apply(b,s)
{
    assert(values(a,t.terms@) =~= values(b,t.terms@));
    assert(values(a,t.scope@) =~= values(b,t.scope@));
}

proof fn read_more(s:machine::State, x:Symbol, input:cursor::Cursor, k:nat, f:nat)
    requires k<=f, cursor::next(s.macros,s.input,k)==Some((x.value(),input))
    ensures machine::read(s,f)==Some((machine::State {input,..s},x.value()))
{ cursor::next_stable(s.macros,s.input,k,f); }

/// Every success has a finite witness for the mathematical evaluator.
/// Larger fuels give exactly the same term and remaining input.
#[verifier::spinoff_prover]
pub fn term(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,
    Ghost(base):Ghost<machine::State>)->(result:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows)
    ensures result.0 is Some ==> final(c).remaining(&final(ms).rows)<old(c).remaining(&old(ms).rows),
        final(a).wf(), final(a).ext(old(a)),final(t).valid(final(a)),
        final(ms).valid(),final(ms).rows==old(ms).rows,final(c).valid(&final(ms).rows),
        final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        match result.0 {
            Some(i)=> i<final(a).mv@.len() &&
                forall|f:nat| result.1@<=f ==> #[trigger] terms::term(state(base,old(a),old(t),old(ms),old(c)),f)==
                    Some((state(base,final(a),final(t),final(ms),final(c)),final(a).mv@[i as int])),
            None=>final(a).full() || forall|f:nat| result.1@<=f ==>
                #[trigger] terms::term(state(base,old(a),old(t),old(ms),old(c)),f) is None,
        }
    decreases old(c).remaining(&old(ms).rows), 0nat
{
    hide(terms::term);hide(machine::read);hide(terms::numeral);hide(machine::apply);
    let ghost s0=state(base,a,t,ms,c);
    let (x,Ghost(k))=c.next(ms);
    let x=match x{Some(x)=>x,None=>{
        assert forall|f:nat| #[trigger] terms::term(s0,f) is None by{reveal(terms::term);reveal(machine::read);}
        return (None,Ghost(0nat));
    }};
    let ghost line_start=c.value();
    let ghost s1=state(base,a,t,ms,c);
    assert forall|f:nat|k<=f implies #[trigger] machine::read(s0,f)==Some((s1,x.value())) by{
        read_more(s0,x,line_start,k,f);
    }
    match x.op {
        b'%'|b'~'|b'$' => reference(a,t,ms,c,x,Ghost(s0),Ghost(k),Ghost(base)),
        b'@'|b'\\' => construct(a,t,ms,c,x,Ghost(s0),Ghost(k),Ghost(base)),
        b'*' => save(a,t,ms,c,x,Ghost(s0),Ghost(k),Ghost(base)),
        b'X'|b'Y' => digits(a,t,ms,c,x,Ghost(s0),Ghost(k),Ghost(base)),
        b'?' => argument(a,t,ms,c,x,Ghost(s0),Ghost(k),Ghost(base)),
        _=> {proof{reveal(terms::term);} (None,Ghost(k+1))}
    }
}

#[verifier::spinoff_prover]
fn reference(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,Ghost(s0):Ghost<machine::State>,Ghost(k):Ghost<nat>,Ghost(base):Ghost<machine::State>)->(result:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),matches!(x.op,b'%'|b'~'|b'$'),
        cursor::next(s0.macros,s0.input,k)==Some((x.value(),old(c).value())),
        state(base,old(a),old(t),old(ms),old(c))==(machine::State{input:old(c).value(),..s0})
    ensures result.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        result.0 matches Some(i) ==> i<final(a).mv@.len() && (forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f)==Some((state(base,final(a),final(t),final(ms),final(c)),final(a).mv@[i as int]))),
        result.0 is None && !final(a).full() ==> forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f) is None
    decreases old(c).remaining(&old(ms).rows), 1nat
{
    hide(terms::term);hide(machine::read);hide(terms::numeral);hide(machine::apply);
    let ghost line_start=c.value();
    let ghost s1=state(base,a,t,ms,c);
    assert forall|f:nat|k<=f implies #[trigger] machine::read(s0,f)==Some((s1,x.value())) by{read_more(s0,x,line_start,k,f);}
    let ghost mut need=k+1;
            let n=x.number as usize;
            let id=if x.op==b'%' {
                if n>=t.terms.len(){proof{reveal(terms::term);}return (None,Ghost(k+1));}
                t.terms[n]
            } else if x.op==b'~' {
                if n==0 || n>t.terms.len(){proof{reveal(terms::term);}return (None,Ghost(k+1));}
                t.terms[t.terms.len()-n]
            } else {
                if n>=t.scope.len(){proof{reveal(terms::term);}return (None,Ghost(k+1));}
                t.scope[t.scope.len()-n-1]
            };
            assert(id<a.mv@.len());
            assert forall|f:nat|need<=f implies #[trigger] terms::term(s0,f)==Some((s1,a.mv@[id as int])) by {
                read_more(s0,x,line_start,k,f);reveal(terms::term);
            }
            (Some(id),Ghost(need))
}

#[verifier::spinoff_prover]
fn construct(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,Ghost(s0):Ghost<machine::State>,Ghost(k):Ghost<nat>,Ghost(base):Ghost<machine::State>)->(result:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),matches!(x.op,b'@'|b'\\'),
        cursor::next(s0.macros,s0.input,k)==Some((x.value(),old(c).value())),
        state(base,old(a),old(t),old(ms),old(c))==(machine::State{input:old(c).value(),..s0})
    ensures result.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        result.0 matches Some(i) ==> i<final(a).mv@.len() && (forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f)==Some((state(base,final(a),final(t),final(ms),final(c)),final(a).mv@[i as int]))),
        result.0 is None && !final(a).full() ==> forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f) is None
    decreases old(c).remaining(&old(ms).rows), 1nat
{
    hide(terms::term);hide(machine::read);hide(terms::numeral);hide(machine::apply);
    let ghost line_start=c.value();
    let ghost s1=state(base,a,t,ms,c);
    assert forall|f:nat|k<=f implies #[trigger] machine::read(s0,f)==Some((s1,x.value())) by{read_more(s0,x,line_start,k,f);}
    let ghost mut need=k+1;
            let (v,Ghost(vf))=term(a,t,ms,c,Ghost(base));
            let v=match v{Some(v)=>v,None=>{
                assert forall|f:nat| !a.full() && k+vf+1<=f implies #[trigger] terms::term(s0,f) is None by{
                    assert(terms::term(s1,(f-1) as nat) is None);
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                }
                return (None,Ghost(k+vf+1));
            }};
            let ghost a1=*a;
            let ghost mid=state(base,a,t,ms,c);
            let (b,Ghost(bf))=term(a,t,ms,c,Ghost(base));
            proof {a.ext_trans(&a1,old(a));}
            let b=match b{Some(b)=>b,None=>{
                assert forall|f:nat| !a.full() && k+vf+bf+1<=f implies #[trigger] terms::term(s0,f) is None by{
                    reveal(terms::term);assert(terms::term(s1,(f-1) as nat)==Some((mid,a1.mv@[v as int])));
                    assert(terms::term(mid,(f-1) as nat) is None);
                }
                return (None,Ghost(k+vf+bf+1));
            }};
            let ghost a2=*a;
            let ghost last=state(base,a,t,ms,c);
            let r=if x.op==b'@' {numeral::apply(a,v,b)} else {
                match a.node(v){TmNode::Var(..)=>a.mk_abs(v,b),_=>None}
            };
            proof {a.ext_trans(&a2,old(a));extends(a,&a2,t,base);}
            let i=match r{Some(i)=>i,None=>{
                assert forall|f:nat| !a.full() && k+vf+bf+1<=f implies #[trigger] terms::term(s0,f) is None by{
                    reveal(terms::term);assert(terms::term(s1,(f-1) as nat)==Some((mid,a1.mv@[v as int])));
                    assert(terms::term(mid,(f-1) as nat)==Some((last,a2.mv@[b as int])));
                    if x.op==b'@'{assert(machine::apply(last,a2.mv@[v as int],a2.mv@[b as int]) is None);}
                }
                return (None,Ghost(k+vf+bf+1));
            }};
            proof {
                need=k+vf+bf+1;
                assert forall|f:nat| need<=f implies #[trigger] terms::term(s0,f)==Some((last,a.mv@[i as int])) by {
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                    reveal(terms::term);assert(terms::term(s1,(f-1) as nat)==Some((mid,a1.mv@[v as int])));
                    assert(terms::term(mid,(f-1) as nat)==Some((last,a2.mv@[b as int])));
                }
            }
            assert(i<a.mv@.len());
            (Some(i),Ghost(need))
}

#[verifier::spinoff_prover]
fn save(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,Ghost(s0):Ghost<machine::State>,Ghost(k):Ghost<nat>,Ghost(base):Ghost<machine::State>)->(result:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),x.op==b'*',
        cursor::next(s0.macros,s0.input,k)==Some((x.value(),old(c).value())),
        state(base,old(a),old(t),old(ms),old(c))==(machine::State{input:old(c).value(),..s0})
    ensures result.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        result.0 matches Some(i) ==> i<final(a).mv@.len() && (forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f)==Some((state(base,final(a),final(t),final(ms),final(c)),final(a).mv@[i as int]))),
        result.0 is None && !final(a).full() ==> forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f) is None
    decreases old(c).remaining(&old(ms).rows), 1nat
{
    hide(terms::term);hide(machine::read);hide(terms::numeral);hide(machine::apply);
    let ghost line_start=c.value();
    let ghost s1=state(base,a,t,ms,c);
    assert forall|f:nat|k<=f implies #[trigger] machine::read(s0,f)==Some((s1,x.value())) by{read_more(s0,x,line_start,k,f);}
    let ghost mut need=k+1;
            let (v,Ghost(vf))=term(a,t,ms,c,Ghost(base));
            let v=match v{Some(v)=>v,None=>{
                assert forall|f:nat| !a.full() && k+vf+1<=f implies #[trigger] terms::term(s0,f) is None by{
                    assert(terms::term(s1,(f-1) as nat) is None);
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                }
                return (None,Ghost(k+vf+1));
            }};
            let ghost oldterms=t.terms@;
            let ghost child=state(base,a,t,ms,c);
            t.terms.push(v);
            proof {
                need=k+vf+1;
                assert(values(a,t.terms@) =~= values(a,oldterms).push(a.mv@[v as int]));
                assert forall|f:nat| need<=f implies #[trigger] terms::term(s0,f)==Some((state(base,a,t,ms,c),a.mv@[v as int])) by {
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                    assert(terms::term(s1,(f-1) as nat)==Some((child,a.mv@[v as int])));
                }
            }
            assert(v<a.mv@.len());
            (Some(v),Ghost(need))
}

#[verifier::spinoff_prover]
fn digits(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,Ghost(s0):Ghost<machine::State>,Ghost(k):Ghost<nat>,Ghost(base):Ghost<machine::State>)->(result:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),matches!(x.op,b'X'|b'Y'),
        cursor::next(s0.macros,s0.input,k)==Some((x.value(),old(c).value())),
        state(base,old(a),old(t),old(ms),old(c))==(machine::State{input:old(c).value(),..s0})
    ensures result.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        result.0 matches Some(i) ==> i<final(a).mv@.len() && (forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f)==Some((state(base,final(a),final(t),final(ms),final(c)),final(a).mv@[i as int]))),
        result.0 is None && !final(a).full() ==> forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f) is None
    decreases old(c).remaining(&old(ms).rows), 1nat
{
    hide(terms::term);hide(machine::read);hide(terms::numeral);hide(machine::apply);
    let ghost line_start=c.value();
    let ghost s1=state(base,a,t,ms,c);
    assert forall|f:nat|k<=f implies #[trigger] machine::read(s0,f)==Some((s1,x.value())) by{read_more(s0,x,line_start,k,f);}
    let ghost mut need=k+1;
            let (base_term,bits)=if x.op==b'X'{
                match t.digits{Some(d)=>(d[2],numeral::bit_length(x.number)),None=>{proof{reveal(terms::term);}return (None,Ghost(need))}}
            } else {
                let (v,Ghost(vf))=term(a,t,ms,c,Ghost(base));
                proof {need=k+vf+1;}
                match v{Some(v)=>(v,30),None=>{
                    assert forall|f:nat| !a.full() && need<=f implies #[trigger] terms::term(s0,f) is None by{
                        assert(terms::term(s1,(f-1) as nat) is None);
                        read_more(s0,x,line_start,k,f);reveal(terms::term);
                    }
                    return (None,Ghost(need));
                }}
            };
            let d=match t.digits{Some(d)=>d,None=>{
                let ghost child=state(base,a,t,ms,c);
                assert forall|f:nat| need<=f implies #[trigger] terms::term(s0,f) is None by {
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                    if x.op==b'Y' {
                        assert(terms::term(s1,(f-1) as nat)==Some((child,a.mv@[base_term as int])));
                        reveal(terms::numeral);assert(terms::numeral(child,x.number as nat,30,a.mv@[base_term as int]) is None);
                    }
                }
                return(None,Ghost(need));
            }};
            let ghost prev=*a;
            let ghost child=state(base,a,t,ms,c);
            let r=numeral::numeral(a,d,x.number,bits,base_term,Ghost(child));
            proof {a.ext_trans(&prev,old(a));extends(a,&prev,t,base);}
            let i=match r{Some(i)=>i,None=>{
                assert forall|f:nat| !a.full() && need<=f implies #[trigger] terms::term(s0,f) is None by {
                    reveal(terms::term);if x.op==b'Y' { assert(terms::term(s1,(f-1) as nat)==Some((child,prev.mv@[base_term as int]))); }
                    assert(terms::numeral(child,x.number as nat,bits as nat,prev.mv@[base_term as int]) is None);
                }
                return (None,Ghost(need));
            }};
            proof {
                assert forall|f:nat| need<=f implies #[trigger] terms::term(s0,f)==Some((child,a.mv@[i as int])) by {
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                    reveal(terms::term);if x.op==b'Y' { assert(terms::term(s1,(f-1) as nat)==Some((child,prev.mv@[base_term as int]))); }
                    assert(terms::numeral(child,x.number as nat,bits as nat,prev.mv@[base_term as int])==Some((child,a.mv@[i as int])));
                }
            }
            assert(i<a.mv@.len());
            (Some(i),Ghost(need))
}

#[verifier::spinoff_prover]
fn argument(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,x:Symbol,Ghost(s0):Ghost<machine::State>,Ghost(k):Ghost<nat>,Ghost(base):Ghost<machine::State>)->(result:(Option<u32>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),x.op==b'?',
        cursor::next(s0.macros,s0.input,k)==Some((x.value(),old(c).value())),
        state(base,old(a),old(t),old(ms),old(c))==(machine::State{input:old(c).value(),..s0})
    ensures result.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),final(ms).valid(),final(ms).rows==old(ms).rows,
        final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        result.0 matches Some(i) ==> i<final(a).mv@.len() && (forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f)==Some((state(base,final(a),final(t),final(ms),final(c)),final(a).mv@[i as int]))),
        result.0 is None && !final(a).full() ==> forall|f:nat| result.1@<=f ==> #[trigger] terms::term(s0,f) is None
    decreases old(c).remaining(&old(ms).rows), 1nat
{
    hide(terms::term);hide(machine::read);hide(terms::numeral);hide(machine::apply);
    let ghost line_start=c.value();
    let ghost s1=state(base,a,t,ms,c);
    assert forall|f:nat|k<=f implies #[trigger] machine::read(s0,f)==Some((s1,x.value())) by{read_more(s0,x,line_start,k,f);}
    let ghost mut need=k+1;
            let call=match c.leave(&ms.rows){Some(f)=>f,None=>{proof{reveal(terms::term);}return(None,Ghost(need))}};
            let ghost caller=state(base,a,t,ms,c);
            let (v,Ghost(vf))=term(a,t,ms,c,Ghost(base));
            let v=match v{Some(v)=>v,None=>{
                assert forall|f:nat| !a.full() && k+vf+1<=f implies #[trigger] terms::term(s0,f) is None by{
                    assert(terms::term(caller,(f-1) as nat) is None);
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                }
                return (None,Ghost(k+vf+1));
            }};
            let ghost child=state(base,a,t,ms,c);
            c.restore(&ms.rows,call);
            proof {
                need=k+vf+1;
                assert forall|f:nat| need<=f implies #[trigger] terms::term(s0,f)==Some((state(base,a,t,ms,c),a.mv@[v as int])) by {
                    read_more(s0,x,line_start,k,f);reveal(terms::term);
                    assert(terms::term(caller,(f-1) as nat)==Some((child,a.mv@[v as int])));
                }
            }
            assert(v<a.mv@.len());
            (Some(v),Ghost(need))
}

}
