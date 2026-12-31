//! The number of symbols left when all macros are expanded. It decreases with each
//! symbol that is read, which shows that reading ends. A call counts as well, so
//! that an empty macro makes progress.
use super::*;
use vstd::prelude::*;

verus! {

pub closed spec fn rank(ms:Macros)->Seq<nat> {
    choose|r:Seq<nat>| r.len()==ms.len()
        && forall|a:nat,b:nat| #[trigger] calls(ms,a,b) ==> r[a as int]>r[b as int]
}

proof fn edge(ms:Macros,a:nat,b:nat)
    requires acyclic(ms), calls(ms,a,b)
    ensures rank(ms)[a as int]>rank(ms)[b as int]
{reveal(rank);}

pub closed spec fn suffix(ms:Macros,id:nat,off:nat)->nat
    decreases rank(ms)[id as int], ms[id as int].len()-off
    when id<ms.len()
{
    if off>=ms[id as int].len() {0}
    else {
        let x=ms[id as int][off as int];
        let child=if acyclic(ms) && x.op==b'!' && x.number<ms.len()
                 && rank(ms)[x.number as int]<rank(ms)[id as int] {suffix(ms,x.number,0)} else {0nat};
        1+child+suffix(ms,id,off+1)
    }
}

pub open spec fn weight(ms:Macros,x:Symbol)->nat {
    1+if acyclic(ms) && x.op==b'!' && x.number<ms.len() {suffix(ms,x.number,0)} else {0nat}
}

proof fn body_step(ms:Macros,id:nat,off:nat)
    requires id<ms.len(), off<ms[id as int].len()
    ensures suffix(ms,id,off)==weight(ms,ms[id as int][off as int])+suffix(ms,id,off+1)
{
    let x=ms[id as int][off as int];
    if acyclic(ms) && x.op==b'!' && x.number<ms.len() {
        assert(calls(ms,id,x.number)) by {assert(ms[id as int].contains(x));}
        edge(ms,id,x.number);
    }
}

pub closed spec fn line(ms:Macros,xs:Symbols)->nat
    decreases xs.len()
{
    if xs.len()==0 {0} else {weight(ms,xs[0])+line(ms,xs.skip(1))}
}

pub open spec fn frame(ms:Macros,f:Frame)->nat {
    if f.body<ms.len() {suffix(ms,f.body,f.offset)} else {0nat}
}

pub closed spec fn stack(ms:Macros,fs:Seq<Frame>)->nat
    decreases fs.len()
{
    if fs.len()==0 {0} else {stack(ms,fs.drop_last())+frame(ms,fs.last())}
}

pub open spec fn remaining(ms:Macros,c:Cursor)->nat {line(ms,c.rest)+stack(ms,c.stack)}

pub proof fn pushed(ms:Macros,c:Cursor,f:Frame)
    ensures remaining(ms,Cursor{stack:c.stack.push(f),..c})==remaining(ms,c)+frame(ms,f)
{
    assert(c.stack.push(f).drop_last()==c.stack);
}

pub proof fn resumed(ms:Macros,c:Cursor)
    ensures remaining(ms,resume(ms,c))==remaining(ms,c)
    decreases c.stack.len()
{
    if c.stack.len()>0 {
        let f=c.stack.last();
        if f.body<ms.len() && f.offset>=ms[f.body as int].len() {
            resumed(ms,Cursor{stack:c.stack.drop_last(),..c});
        }
    }
}

pub proof fn got(ms:Macros,c:Cursor,x:Symbol,end:Cursor)
    requires get(ms,c)==Some((x,end))
    ensures remaining(ms,c)==weight(ms,x)+remaining(ms,end)
{
    resumed(ms,c);
    let k=resume(ms,c);
    if k.stack.len()>0 {
        let f=k.stack.last();
        body_step(ms,f.body,f.offset);
        pushed(ms,Cursor{stack:k.stack.drop_last(),..k},Frame{offset:f.offset+1,..f});
    }
}

pub proof fn next_spends(ms:Macros,c:Cursor,x:Symbol,end:Cursor,fuel:nat)
    requires next(ms,c,fuel)==Some((x,end))
    ensures remaining(ms,end)<remaining(ms,c)
    decreases fuel
{
    let (op,k)=get(ms,c)->Some_0;
    got(ms,c,op,k);
    if op.op==b'!' {
        let f=Frame{body:op.number,offset:0};
        pushed(ms,k,f);
        next_spends(ms,Cursor{stack:k.stack.push(f),..k},x,end,(fuel-1) as nat);
    }
}

pub proof fn left(ms:Macros,c:Cursor,f:Frame,k:Cursor)
    requires leave(c)==Some((f,k))
    ensures remaining(ms,c)==remaining(ms,k)+frame(ms,f)
{}

pub proof fn restored(ms:Macros,c:Cursor,f:Frame)
    ensures remaining(ms,restore(ms,c,f))==remaining(ms,c)+frame(ms,f)
{resumed(ms,c); pushed(ms,resume(ms,c),f);}

}
