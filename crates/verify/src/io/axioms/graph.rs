//! Read the immediate dependency edges from interned syntax and declarations.
use crate::kernel::{arena::*, replay::*};
use holtrace_spec::trace::{axioms::*, syntax::*, Sym};
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy,PartialEq,Eq)]
pub(crate) enum Node { Term(u32), Type(u32), Const(u32), Tycon(u32) }

impl Node {
    pub(crate) open spec fn valid(self,a:&Arena)->bool {
        match self {
            Self::Term(i)=>i<a.mv@.len(), Self::Type(i)=>i<a.tv@.len(),
            Self::Const(i)|Self::Tycon(i)=>i<a.nv@.len(),
        }
    }

    pub(crate) open spec fn value(self,a:&Arena)->Vertex {
        match self {
            Self::Term(i)=>Vertex::Term(a.mv@[i as int]),
            Self::Type(i)=>Vertex::Type(a.tv@[i as int]),
            Self::Const(i)=>Vertex::Symbol(Sym::Const(a.nv@[i as int])),
            Self::Tycon(i)=>Vertex::Symbol(Sym::Ty(a.nv@[i as int])),
        }
    }

    pub(super) open spec fn code(self)->u64 {
        match self {
            Self::Term(i)=>(4*i) as u64,
            Self::Type(i)=>(4*i+1) as u64,
            Self::Const(i)=>(4*i+2) as u64,
            Self::Tycon(i)=>(4*i+3) as u64,
        }
    }

    pub(super) fn key(self)->(r:u64)
        ensures r==self.code()
    {
        match self {
            Self::Term(i)=>4*(i as u64),
            Self::Type(i)=>4*(i as u64)+1,
            Self::Const(i)=>4*(i as u64)+2,
            Self::Tycon(i)=>4*(i as u64)+3,
        }
    }

    pub(super) fn symbol(self)->(r:bool)
        ensures r == (self.value(arbitrary()) is Symbol),
            forall|a:&Arena| r == (self.value(a) is Symbol)
    { matches!(self,Self::Const(_)|Self::Tycon(_)) }

    pub(super) proof fn same(self,other:Self,a:&Arena)
        requires self.valid(a),other.valid(a),a.wf()
        ensures (self.value(a)==other.value(a)) == (self==other), (self.code()==other.code()) == (self==other)
    {
        match (self,other) {
            (Self::Term(i),Self::Term(j))=>a.inj(i as int,j as int),
            (Self::Type(i),Self::Type(j))=>a.inj_ty(i as int,j as int),
            (Self::Const(i),Self::Const(j))|(Self::Tycon(i),Self::Tycon(j))=>a.inj_name(i as int,j as int),
            _=>{},
        }
    }
}

pub(crate) open spec fn values(a:&Arena,ns:Seq<Node>)->Seq<Vertex> {ns.map_values(|n:Node|n.value(a))}

spec fn def_at(a:&Arena,tab:&Tab,node:Node,limit:int,t:Tm)->bool {
    exists|i:int| 0<=i<limit && (#[trigger] tab.st@.defs[i]).1==t
        && node.value(a)==Vertex::Symbol(Sym::Const(tab.st@.defs[i].0))
}

spec fn tydef_at(a:&Arena,tab:&Tab,node:Node,limit:int,t:Tm)->bool {
    exists|i:int| 0<=i<limit && {
        let d=#[trigger] tab.st@.tydefs[i];
        (t==d.ath.c || t==d.rth.c) &&
            (node.value(a)==Vertex::Symbol(Sym::Ty(d.ty)) || node.value(a)==Vertex::Symbol(Sym::Const(d.abs))
                || node.value(a)==Vertex::Symbol(Sym::Const(d.rep)))
    }
}

pub(crate) proof fn member_push<A>(xs:Seq<A>,x:A,y:A)
    ensures xs.push(x).contains(y)==(xs.contains(y)||x==y)
{
    if xs.push(x).contains(y) {
        let i=choose|i:int|0<=i<xs.len()+1 && #[trigger] xs.push(x)[i]==y;
        if i<xs.len() {assert(xs[i]==y);} else {assert(x==y);}
    } else if xs.contains(y) {
        let i=choose|i:int|0<=i<xs.len() && #[trigger] xs[i]==y;
        assert(xs.push(x)[i]==y);
    } else {assert(xs.push(x)[xs.len() as int]==x);}
}

proof fn next_def(a:&Arena,tab:&Tab,n:Node,i:int,t:Tm)
    requires 0<=i<tab.st@.defs.len()
    ensures def_at(a,tab,n,i+1,t) == (def_at(a,tab,n,i,t) ||
        (tab.st@.defs[i].1==t && n.value(a)==Vertex::Symbol(Sym::Const(tab.st@.defs[i].0))))
{
    if def_at(a,tab,n,i+1,t) {
        let j=choose|j:int|0<=j<i+1 && (#[trigger] tab.st@.defs[j]).1==t && n.value(a)==Vertex::Symbol(Sym::Const(tab.st@.defs[j].0));
        if j<i {assert(def_at(a,tab,n,i,t));}
    }
    if def_at(a,tab,n,i,t) {
        let j=choose|j:int|0<=j<i && (#[trigger] tab.st@.defs[j]).1==t && n.value(a)==Vertex::Symbol(Sym::Const(tab.st@.defs[j].0));
        assert(j<i+1);
    }
}

spec fn matches_type(a:&Arena,n:Node,d:holtrace_spec::trace::state::TyDefn,t:Tm)->bool {
    (t==d.ath.c || t==d.rth.c) && (n.value(a)==Vertex::Symbol(Sym::Ty(d.ty))
        || n.value(a)==Vertex::Symbol(Sym::Const(d.abs)) || n.value(a)==Vertex::Symbol(Sym::Const(d.rep)))
}

proof fn next_tydef(a:&Arena,tab:&Tab,n:Node,j:int,t:Tm)
    requires 0<=j<tab.st@.tydefs.len()
    ensures tydef_at(a,tab,n,j+1,t)==(tydef_at(a,tab,n,j,t)||matches_type(a,n,tab.st@.tydefs[j],t))
{
    if tydef_at(a,tab,n,j+1,t) {
        let k=choose|k:int|0<=k<j+1 && matches_type(a,n,#[trigger] tab.st@.tydefs[k],t);
        if k<j {assert(tydef_at(a,tab,n,j,t));}
    }
    if tydef_at(a,tab,n,j,t) {
        let k=choose|k:int|0<=k<j && matches_type(a,n,#[trigger] tab.st@.tydefs[k],t);
        assert(k<j+1);
    }
}

fn definitions(a:&Arena,tab:&Tab,node:Node)->(out:Vec<Node>)
    requires a.wf(),tab.tables(a),node.valid(a),node.value(a) is Symbol
    ensures forall|i:int| 0<=i<out.len() ==> (#[trigger] out@[i]).valid(a) && out@[i] is Term,
        forall|v:Vertex| #[trigger] values(a,out@).contains(v) == edge(tab.st@,node.value(a),v)
{
    let mut out=Vec::new();
    let mut i=0usize;
    while i<tab.defs.len()
        invariant i<=tab.defs.len(),a.wf(),tab.tables(a),node.valid(a),
            forall|j:int| 0<=j<out.len() ==> (#[trigger] out@[j]).valid(a) && out@[j] is Term,
            forall|v:Vertex| #[trigger] values(a,out@).contains(v) == (v matches Vertex::Term(t) && def_at(a,tab,node,i as int,t))
        decreases tab.defs.len()-i
    {
        let (n,c)=tab.defs[i];
        let found=matches!(node,Node::Const(id) if id==n);
        proof {node.same(Node::Const(n),a);}
        let ghost old=out@;
        if found {out.push(Node::Term(c));}
        assert forall|v:Vertex| #[trigger] values(a,out@).contains(v) == (v matches Vertex::Term(t) && def_at(a,tab,node,i+1,t)) by {
            if found {assert(values(a,out@) =~= values(a,old).push(Node::Term(c).value(a)));member_push(values(a,old),Node::Term(c).value(a),v);}
            if let Vertex::Term(t)=v {
                next_def(a,tab,node,i as int,t);
                assert(values(a,old).contains(v)==def_at(a,tab,node,i as int,t));
                assert(found==(node.value(a)==Node::Const(n).value(a)));
                assert(tab.st@.defs[i as int]==(a.nv@[n as int],a.mv@[c as int]));
                if found {assert(values(a,out@).contains(v)==(values(a,old).contains(v)||v==Node::Term(c).value(a)));}
            }
        }
        i+=1;
    }
    let mut j=0usize;
    while j<tab.tydefs.len()
        invariant j<=tab.tydefs.len(),a.wf(),tab.tables(a),node.valid(a),
            forall|i:int| 0<=i<out.len() ==> (#[trigger] out@[i]).valid(a) && out@[i] is Term,
            forall|v:Vertex| #[trigger] values(a,out@).contains(v) == (v matches Vertex::Term(t)
                && (def_at(a,tab,node,tab.defs.len() as int,t) || tydef_at(a,tab,node,j as int,t)))
        decreases tab.tydefs.len()-j
    {
        let d=&tab.tydefs[j];
        let found=match node {Node::Tycon(n)=>d.ty==n,Node::Const(n)=>d.an==n || d.rn==n,_=>false};
        proof {
            assert(d.is(a,tab.st@.tydefs[j as int]));
            node.same(Node::Tycon(d.ty),a);node.same(Node::Const(d.an),a);node.same(Node::Const(d.rn),a);
        }
        let ghost old=out@;
        if found {out.push(Node::Term(d.ath.c));out.push(Node::Term(d.rth.c));}
        assert forall|v:Vertex| #[trigger] values(a,out@).contains(v) == (v matches Vertex::Term(t)
            && (def_at(a,tab,node,tab.defs.len() as int,t) || tydef_at(a,tab,node,j+1,t))) by {
            if found {let x=Node::Term(d.ath.c).value(a);let y=Node::Term(d.rth.c).value(a);
                assert(values(a,out@) =~= values(a,old).push(x).push(y));member_push(values(a,old),x,v);member_push(values(a,old).push(x),y,v);}
            if let Vertex::Term(t)=v {
                next_tydef(a,tab,node,j as int,t);
                assert(values(a,old).contains(v)==(def_at(a,tab,node,tab.defs.len() as int,t)||tydef_at(a,tab,node,j as int,t)));
                let dd=tab.st@.tydefs[j as int];
                assert(found==(node.value(a)==Vertex::Symbol(Sym::Ty(dd.ty)) || node.value(a)==Vertex::Symbol(Sym::Const(dd.abs)) || node.value(a)==Vertex::Symbol(Sym::Const(dd.rep))));
                if found {assert(values(a,out@).contains(v)==(values(a,old).contains(v)||v==Vertex::Term(dd.ath.c)||v==Vertex::Term(dd.rth.c)));}
            }
        }
        j+=1;
    }
    out
}

proof fn prefix_member(a:&Arena,p:Seq<Node>,v:Vertex)
    requires p.len()<=2
    ensures values(a,p).contains(v) == ((p.len()>=1 && v==p[0].value(a)) || (p.len()==2 && v==p[1].value(a)))
{ if values(a,p).contains(v) {let j=choose|j:int|0<=j<p.len() && #[trigger] values(a,p)[j]==v;assert(j==0||j==1);} else {if p.len()>0 {assert(values(a,p)[0]==p[0].value(a));}if p.len()>1{assert(values(a,p)[1]==p[1].value(a));}} }

pub(super) fn children(a:&Arena,tab:&Tab,node:Node)->(out:Vec<Node>)
    requires a.wf(),tab.tables(a),node.valid(a)
    ensures forall|i:int| 0<=i<out.len() ==> (#[trigger] out@[i]).valid(a),
        forall|v:Vertex| #[trigger] values(a,out@).contains(v) == edge(tab.st@,node.value(a),v),
        node.value(a) is Symbol ==> forall|i:int| 0<=i<out.len() ==> (#[trigger] out@[i]) is Term
{
    let mut out=Vec::new();
    match node {
        Node::Term(i)=>{match a.node(i) {
            TmNode::Var(_,y)=>out.push(Node::Type(y)),
            TmNode::Const(n,y)=>{out.push(Node::Type(y));out.push(Node::Const(n));},
            TmNode::Comb(x,y)|TmNode::Abs(x,y)=>{out.push(Node::Term(x));out.push(Node::Term(y));},
        }
            assert forall|v:Vertex| #[trigger] values(a,out@).contains(v)==edge(tab.st@,node.value(a),v) by {prefix_member(a,out@,v);}
        },
        Node::Type(i)=>{
            proof {reveal(Arena::wf_tys); assert(ty_ok(a.nv@,a.tv@,a.tys@[i as int],i as int));}
            if let TyNode::App(n,args)=&a.tys[i as usize] {
                out.push(Node::Tycon(*n));
                let ghost ys=a.tv@[i as int]->App_1;
                assert(ys =~= args@.map_values(|id:u32|a.tv@[id as int]));
                let mut j=0usize;
                while j<args.len()
                    invariant j<=args.len(),ys==args@.map_values(|id:u32|a.tv@[id as int]),a.tv@[i as int]==Ty::App(a.nv@[*n as int],ys),out.len()==j+1,out@[0]==Node::Tycon(*n),*n<a.nv@.len(),
                        forall|k:int|0<k<=j ==> #[trigger] out@[k]==Node::Type(args@[k-1]),
                        forall|k:int|0<=k<args.len() ==> (#[trigger] args@[k])<a.tv@.len()
                    decreases args.len()-j
                {out.push(Node::Type(args[j]));j+=1;}
                assert forall|h:int|0<=h<out.len() implies (#[trigger] out@[h]).valid(a) by {if h>0 {assert(out@[h]==Node::Type(args@[h-1]));}}
                assert forall|v:Vertex| #[trigger] values(a,out@).contains(v) == edge(tab.st@,node.value(a),v) by {
                    if values(a,out@).contains(v) {
                        let k=choose|k:int| 0<=k<out.len() && #[trigger] values(a,out@)[k]==v;
                        if k>0 {assert(out@[k]==Node::Type(args@[k-1]));assert(v==Vertex::Type(ys[k-1]));}
                    } else if exists|k:int|0<=k<ys.len() && v==Vertex::Type(#[trigger] ys[k]) {
                        let k=choose|k:int|0<=k<ys.len() && v==Vertex::Type(#[trigger] ys[k]);
                        assert(values(a,out@)[k+1]==v);
                    } else {assert(values(a,out@)[0]==Node::Tycon(*n).value(a));}
                }
            }
        },
        _=>return definitions(a,tab,node),
    }
    out
}
}
