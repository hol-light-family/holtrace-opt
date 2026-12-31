use crate::kernel::{arena::*,replay::*};
use holtrace_spec::{hol::Name,presentation,trace::{state::*,syntax::*}};
use vstd::prelude::*;
use vstd::string::*;

verus! {

pub(super) fn equal(x:&[u8],y:&[u8])->(r:bool) ensures r==(x@==y@)
{
    if x.len()!=y.len() {return false;}
    for i in 0..x.len() invariant x.len()==y.len(),forall|j:int|0<=j<i ==> (#[trigger] x@[j])==y@[j]
    {if x[i]!=y[i] {return false;}}
    assert(x@ =~= y@);true
}

pub(super) fn infix(n:&[u8])->(r:Option<(u8,bool)>)
    ensures r==presentation::infix(n@)
{
    if equal(n,b"==>") {Some((4,true))}
    else if equal(n,b"\\/") {Some((6,true))}
    else if equal(n,b"/\\") {Some((8,true))}
    else if equal(n,b"=") || equal(n,b"<=") || equal(n,b"<") {Some((12,false))}
    else if equal(n,b",") {Some((14,true))}
    else if equal(n,b"+") {Some((16,false))}
    else if equal(n,b"-") {Some((18,false))}
    else if equal(n,b"*") {Some((20,false))}
    else if equal(n,b"EXP") {Some((24,false))}
    else {None}
}

pub(super) fn bound(a:&Arena,stack:&Vec<u32>,t:u32)->(r:bool)
    requires a.wf(),t<a.mv@.len(),a.mv@[t as int] is Var,
        forall|i:int|0<=i<stack.len() ==> (#[trigger] stack@[i])<a.mv@.len()
    ensures r==presentation::bound(stack@.map_values(|v:u32|a.mv@[v as int]),a.mv@[t as int])
{
    let TmNode::Var(n,_) = a.node(t) else {unreachable!()};
    let ghost vs=stack@.map_values(|v:u32|a.mv@[v as int]);
    let mut i=stack.len();
    assert(vs.take(i as int) =~= vs);
    while i>0
        invariant i<=stack.len(),vs==stack@.map_values(|v:u32|a.mv@[v as int]),
            presentation::bound(vs.take(i as int),a.mv@[t as int])==presentation::bound(vs,a.mv@[t as int]),
            a.wf(),t<a.mv@.len(),a.mv@[t as int] is Var,a.mv@[t as int]->Var_0==a.nv@[n as int],n<a.nv@.len(),
            forall|j:int|0<=j<stack.len() ==> (#[trigger] stack@[j])<a.mv@.len()
        decreases i
    {
        let ghost prefix=vs.take(i as int);
        i-=1;
        let v=stack[i];
        assert(prefix.last()==a.mv@[v as int] && prefix.drop_last()==vs.take(i as int));
        if let TmNode::Var(m,_) = a.node(v) {
            proof {a.inj_name(m as int,n as int);}
            if m==n {proof {a.inj(v as int,t as int);}return v==t;}
        }
    }
    false
}

pub(super) fn shadowed(a:&Arena,stack:&Vec<u32>,n:u32)->(r:bool)
    requires a.wf(),n<a.nv@.len(),
        forall|i:int|0<=i<stack.len() ==> (#[trigger] stack@[i])<a.mv@.len()
    ensures r==presentation::shadowed(stack@.map_values(|v:u32|a.mv@[v as int]),a.nv@[n as int])
{
    let ghost vs=stack@.map_values(|v:u32|a.mv@[v as int]);
    for i in 0..stack.len()
        invariant vs==stack@.map_values(|v:u32|a.mv@[v as int]),a.wf(),n<a.nv@.len(),
            forall|j:int|0<=j<stack.len() ==> (#[trigger] stack@[j])<a.mv@.len(),
            forall|j:int|0<=j<i ==> !(#[trigger] vs[j] matches Tm::Var(m,_) && m==a.nv@[n as int]),
    {
        let v=stack[i];
        assert(vs[i as int]==a.mv@[v as int]);
        if let TmNode::Var(m,_) = a.node(v) {
            proof {a.inj_name(m as int,n as int);}
            if m==n {return true;}
        }
    }
    false
}

pub(super) open spec fn wanted(names:Seq<String>)->Seq<Name> {
    names.map_values(|s:String|vstd::utf8::encode_utf8(s@))
}

fn selected(names:&[String],n:&Vec<u8>)->(r:bool)
    ensures r==presentation::selected(wanted(names@),n@)
{
    if names.is_empty() {return true;}
    for i in 0..names.len()
        invariant forall|j:int|0<=j<i ==> (#[trigger] wanted(names@)[j])!=n@
    {if names[i].as_str().as_bytes()==n.as_slice() {assert(wanted(names@)[i as int]==n@);return true;}}
    false
}

pub(super) fn selected_rows(t:&Tab,a:&Arena,names:&[String])->(r:Vec<(u32,u32)>)
    requires t.tables(a),a.wf()
    ensures forall|j:int|0<=j<r.len() ==> {let row=#[trigger] r@[j];row.0<a.nv@.len() && row.1<t.ths.len()},
        r@.map_values(|row:(u32,u32)|(a.nv@[row.0 as int],t.ths@[row.1 as int].v(a)))==
            presentation::named_rows(t.st@,wanted(names@))
{
    let mut rows=Vec::new();
    let ghost view=|row:(u32,u32)|(a.nv@[row.0 as int],t.ths@[row.1 as int].v(a));
    let ghost select=|row:(Name,Thm)|presentation::selected(wanted(names@),row.0);
    proof {reveal(Arena::wf_names);}
    for i in 0..t.names.len()
        invariant t.tables(a),a.wf(),t.names.len()==t.st@.names.len(),
            view==(|row:(u32,u32)|(a.nv@[row.0 as int],t.ths@[row.1 as int].v(a))),
            select==(|row:(Name,Thm)|presentation::selected(wanted(names@),row.0)),
            rows@.map_values(view)==t.st@.names.take(i as int).filter(select),
            forall|j:int|0<=j<rows.len() ==> {let row=#[trigger] rows@[j];row.0<a.nv@.len() && row.1<t.ths.len()},
            a.names.len()==a.nv@.len(),forall|j:int|0<=j<a.nv@.len() ==> (#[trigger] a.names@[j])@==a.nv@[j]
    {
        let (n,h)=t.names[i];
        proof {
            assert(n<a.nv@.len() && h<t.ths.len());
            assert(t.ths@[h as int].v(a)==t.st@.ths[h as int]);
            assert(t.st@.names[i as int]==(a.nv@[n as int],t.st@.ths[h as int])) by {
                assert(t.names@[i as int].0==n);
            }
            assert(view((n,h))==t.st@.names[i as int]);
            t.st@.names.take(i as int).lemma_filter_push(t.st@.names[i as int],select);
            assert(t.st@.names.take(i+1int) =~= t.st@.names.take(i as int).push(t.st@.names[i as int]));
        }
        let yes=selected(names,&a.names[n as usize]);
        assert(yes==select(t.st@.names[i as int]));
        if yes {
            let ghost before=rows@;rows.push((n,h));
            assert(rows@.map_values(view) =~= before.map_values(view).push(view((n,h))));
        }
    }
    assert(t.st@.names.take(t.names.len() as int) =~= t.st@.names);rows
}

}
