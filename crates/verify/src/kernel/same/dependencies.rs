//! Collect every symbol reachable from an output axiom or selected sequent.
use super::*;
use crate::io::axioms::{graph::{self,Node},walk::closure};
use holtrace_spec::trace::{axioms::*,comparison::*};

verus! {

spec fn prefix(a:&Arena,nodes:Seq<Node>,end:int,x:Sym)->bool {
    exists|i:int|0<=i<end && #[trigger] nodes[i].value(a)==Vertex::Symbol(x)
}

impl Marks {
    fn include(&mut self,a:&Arena,node:Node)
        requires a.wf(),old(self).ok(a),node.valid(a)
        ensures final(self).ok(a),
            forall|x:Sym| #[trigger] final(self).v(a)(x)==(old(self).v(a)(x) || node.value(a)==Vertex::Symbol(x))
    {
        match node {
            Node::Const(n)=>self.mc.set(n as usize,true),
            Node::Tycon(n)=>self.mt.set(n as usize,true),
            _=>return,
        }
        assert forall|x:Sym| #[trigger] self.v(a)(x)==(old(self).v(a)(x) || node.value(a)==Vertex::Symbol(x)) by {
            if self.v(a)(x) {
                let n=match x {Sym::Const(n)|Sym::Ty(n)=>n};
                let i=choose|i:int|0<=i<a.nv@.len() && #[trigger] a.nv@[i]==n &&
                    (if x is Const {self.mc@[i]}else{self.mt@[i]});
                if node.value(a)!=Vertex::Symbol(x) {
                    assert(if x is Const {old(self).mc@[i]}else{old(self).mt@[i]});
                }
            } else if old(self).v(a)(x) {
                let n=match x {Sym::Const(n)|Sym::Ty(n)=>n};
                let i=choose|i:int|0<=i<a.nv@.len() && #[trigger] a.nv@[i]==n &&
                    (if x is Const {old(self).mc@[i]}else{old(self).mt@[i]});
                assert(if x is Const {self.mc@[i]}else{self.mt@[i]});
            } else if node.value(a)==Vertex::Symbol(x) {
                match node {
                    Node::Const(n)=>{assert(self.mc@[n as int]);assert(x==Sym::Const(a.nv@[n as int]));}
                    Node::Tycon(n)=>{assert(self.mt@[n as int]);assert(x==Sym::Ty(a.nv@[n as int]));}
                    _=>{},
                }
            }
        }
    }

    fn include_root(&mut self,a:&Arena,tab:&Tab,seed:u32)
        requires a.wf(),tab.tables(a),old(self).ok(a),seed<a.mv@.len()
        ensures final(self).ok(a),forall|x:Sym| #[trigger] final(self).v(a)(x) ==
            (old(self).v(a)(x) || reachable(tab.st@,a.mv@[seed as int],Vertex::Symbol(x)))
    {
        let (_,nodes)=closure(a,tab,seed);
        let mut i=0;
        while i<nodes.len()
            invariant i<=nodes.len(),self.ok(a),a.wf(),
                forall|k:int|0<=k<nodes.len() ==> (#[trigger] nodes@[k]).valid(a),
                forall|x:Sym| #[trigger] self.v(a)(x)==(old(self).v(a)(x)||prefix(a,nodes@,i as int,x))
            decreases nodes.len()-i
        {
            self.include(a,nodes[i]);
            assert forall|x:Sym| #[trigger] prefix(a,nodes@,i+1,x)==(prefix(a,nodes@,i as int,x)||nodes@[i as int].value(a)==Vertex::Symbol(x)) by {
                if prefix(a,nodes@,i+1,x) {
                    let j=choose|j:int|0<=j<i+1 && #[trigger] nodes@[j].value(a)==Vertex::Symbol(x);
                    if j<i {assert(prefix(a,nodes@,i as int,x));}
                } else if prefix(a,nodes@,i as int,x) {
                    let j=choose|j:int|0<=j<i && #[trigger] nodes@[j].value(a)==Vertex::Symbol(x);
                    assert(j<i+1);
                }
            }
            i+=1;
        }
        assert forall|x:Sym| #[trigger] prefix(a,nodes@,i as int,x)==graph::values(a,nodes@).contains(Vertex::Symbol(x)) by {
            if prefix(a,nodes@,i as int,x) {
                let j=choose|j:int|0<=j<i && #[trigger] nodes@[j].value(a)==Vertex::Symbol(x);
                assert(graph::values(a,nodes@)[j]==Vertex::Symbol(x));
            } else if graph::values(a,nodes@).contains(Vertex::Symbol(x)) {
                let j=choose|j:int|0<=j<nodes.len() && #[trigger] graph::values(a,nodes@)[j]==Vertex::Symbol(x);
                assert(nodes@[j].value(a)==Vertex::Symbol(x));
            }
        }
    }
}

spec fn parts(h:Thm)->Seq<Tm> { h.hyps.push(h.c) }

spec fn root_terms(s:St,n:Seq<(Name,Thm)>)->Seq<Tm> {
    s.axioms+n.map_values(|p:(Name,Thm)|parts(p.1)).flatten()
}

proof fn flatten_contains<A>(rows:Seq<Seq<A>>,x:A)
    ensures rows.flatten().contains(x)==(exists|i:int|0<=i<rows.len() && (#[trigger] rows[i]).contains(x))
    decreases rows.len()
{
    if rows.len()>0 {
        let rest=rows.drop_last();
        let last=rows.last();
        flatten_contains(rest,x);
        assert(rows =~= rest.push(last));
        rest.lemma_flatten_push(last);
        assert((rest.flatten()+last).contains(x)==(rest.flatten().contains(x)||last.contains(x))) by {
            let a=rest.flatten();
            if (a+last).contains(x) {
                let j=choose|j:int|0<=j<a.len()+last.len() && #[trigger] (a+last)[j]==x;
                if j<a.len() {assert(a[j]==x);} else {assert(last[j-a.len()]==x);}
            } else if a.contains(x) {
                let j=choose|j:int|0<=j<a.len() && #[trigger] a[j]==x;assert((a+last)[j]==x);
            } else if last.contains(x) {
                let j=choose|j:int|0<=j<last.len() && #[trigger] last[j]==x;assert((a+last)[a.len()+j]==x);
            }
        }
        if exists|i:int|0<=i<rows.len() && (#[trigger] rows[i]).contains(x) {
            let j=choose|j:int|0<=j<rows.len() && (#[trigger] rows[j]).contains(x);
            if j<rest.len() {assert(rest[j]==rows[j]);}
        } else if rest.flatten().contains(x) {
            let j=choose|j:int|0<=j<rest.len() && (#[trigger] rest[j]).contains(x);
            assert(rows[j]==rest[j]);
        }
    } else {reveal(Seq::flatten);}
}

proof fn roots_exact(s:St,n:Seq<(Name,Thm)>,t:Tm)
    ensures root_terms(s,n).contains(t)==root_term(s,n,t)
{
    let hs=n.map_values(|p:(Name,Thm)|parts(p.1));
    flatten_contains(hs,t);
    let a=s.axioms;
    let b=hs.flatten();
    assert((a+b).contains(t)==(a.contains(t)||b.contains(t))) by {
        if (a+b).contains(t) {let i=choose|i:int|0<=i<a.len()+b.len() && #[trigger] (a+b)[i]==t;
            if i<a.len(){assert(a[i]==t);}else{assert(b[i-a.len()]==t);}
        } else if a.contains(t) {let i=choose|i:int|0<=i<a.len() && #[trigger] a[i]==t;assert((a+b)[i]==t);}
        else if b.contains(t) {let i=choose|i:int|0<=i<b.len() && #[trigger] b[i]==t;assert((a+b)[a.len()+i]==t);}
    }
    if b.contains(t) {
        let i=choose|i:int|0<=i<hs.len() && (#[trigger] hs[i]).contains(t);
        crate::io::axioms::graph::member_push(n[i].1.hyps,n[i].1.c,t);
        assert(hs[i]==parts(n[i].1));
    } else if root_term(s,n,t) && !a.contains(t) {
        let i=choose|i:int|0<=i<n.len() && ((#[trigger] n[i]).1.c==t || n[i].1.hyps.contains(t));
        crate::io::axioms::graph::member_push(n[i].1.hyps,n[i].1.c,t);
        assert(hs[i]==parts(n[i].1));
    }
}

fn roots(a:&Arena,tab:&Tab,sel:&Vec<u32>,n:Ghost<Seq<Name>>)->(out:Vec<u32>)
    requires tab.tables(a),n@.len()==sel.len(),forall|i:int|0<=i<sel.len() ==> (#[trigger] sel@[i])<tab.ths.len()
    ensures (forall|i:int| 0<=i<out.len() ==> (#[trigger] out@[i])<a.mv@.len()),
        crate::io::axioms::walk::terms(a,out@)==root_terms(tab.st@,picked(tab,sel@,n@))
{
    let ghost s=tab.st@;
    let ghost named=picked(tab,sel@,n@);
    let ghost hs=named.map_values(|p:(Name,Thm)|parts(p.1));
    let mut out=vstd::slice::slice_to_vec(tab.ax.as_slice());
    assert(crate::io::axioms::walk::terms(a,out@) =~= s.axioms);
    let mut i=0;
    proof {assert(hs.take(0).len()==0);reveal(Seq::flatten);}
    while i<sel.len()
        invariant i<=sel.len(),tab.tables(a),n@.len()==sel.len(),s==tab.st@,named==picked(tab,sel@,n@),hs==named.map_values(|p:(Name,Thm)|parts(p.1)),
            (forall|j:int|0<=j<sel.len() ==> (#[trigger] sel@[j])<tab.ths.len()),
            (forall|j:int|0<=j<out.len() ==> (#[trigger] out@[j])<a.mv@.len()),
            crate::io::axioms::walk::terms(a,out@)==s.axioms+hs.take(i as int).flatten()
        decreases sel.len()-i
    {
        let ghost before=out@;
        let h=&tab.ths[sel[i] as usize];
        out.extend_from_slice(h.hyps.as_slice());out.push(h.c);
        proof {
            assert(h.v(a)==named[i as int].1);
            assert forall|j:int|0<=j<out.len() implies (#[trigger] out@[j])<a.mv@.len() by {
                if before.len()<=j<out.len()-1 {assert(out@[j]==h.hyps@[j-before.len()]);}
            }
            assert(crate::io::axioms::walk::terms(a,out@) =~= crate::io::axioms::walk::terms(a,before)+hs[i as int]) by {
                assert forall|j:int| 0<=j<out.len() implies #[trigger] crate::io::axioms::walk::terms(a,out@)[j]==(crate::io::axioms::walk::terms(a,before)+hs[i as int])[j] by {
                    if before.len()<=j<out.len()-1 {assert(out@[j]==h.hyps@[j-before.len()]);}
                }
            }
            assert(hs.take(i+1) =~= hs.take(i as int).push(hs[i as int]));
            hs.take(i as int).lemma_flatten_push(hs[i as int]);
        }
        i+=1;
    }
    assert(hs.take(i as int) =~= hs);
    out
}

spec fn consumed(s:St,a:&Arena,roots:Seq<u32>,end:int,x:Sym)->bool {
    exists|i:int| 0<=i<end && #[trigger] reachable(s,a.mv@[roots[i] as int],Vertex::Symbol(x))
}

pub(super) fn mark(tab:&Tab,a:&Arena,sel:&Vec<u32>,ns:Ghost<Seq<Name>>)->(k:Marks)
    requires a.wf(),tab.tables(a),ns@.len()==sel.len(),forall|i:int|0<=i<sel.len() ==> (#[trigger] sel@[i])<tab.ths.len()
    ensures k.ok(a), forall|x:Sym| #[trigger] k.v(a)(x)==selected_symbols(tab.st@,picked(tab,sel@,ns@))(x)
{
    let seeds=roots(a,tab,sel,ns);
    let ghost n=picked(tab,sel@,ns@);
    let ghost s=tab.st@;
    let mut marks=Marks{mc:Vec::new(),mt:Vec::new()};
    proof {reveal(Arena::wf_names);}
    marks.mc.resize(a.names.len(),false);marks.mt.resize(a.names.len(),false);
    let mut i=0;
    while i<seeds.len()
        invariant i<=seeds.len(),s==tab.st@,a.wf(),tab.tables(a),marks.ok(a),
            forall|j:int| 0<=j<seeds.len() ==> (#[trigger] seeds@[j])<a.mv@.len(),
            forall|x:Sym| #[trigger] marks.v(a)(x)==consumed(s,a,seeds@,i as int,x)
        decreases seeds.len()-i
    {
        let id=seeds[i];
        marks.include_root(a,tab,id);
        assert forall|x:Sym| #[trigger] consumed(s,a,seeds@,i+1,x)==(consumed(s,a,seeds@,i as int,x)||reachable(s,a.mv@[id as int],Vertex::Symbol(x))) by {
            if consumed(s,a,seeds@,i+1,x) {
                let j=choose|j:int|0<=j<i+1 && #[trigger] reachable(s,a.mv@[seeds@[j] as int],Vertex::Symbol(x));
                if j<i {assert(consumed(s,a,seeds@,i as int,x));}
            } else if consumed(s,a,seeds@,i as int,x) {
                let j=choose|j:int|0<=j<i && #[trigger] reachable(s,a.mv@[seeds@[j] as int],Vertex::Symbol(x));assert(j<i+1);
            }
        }
        i+=1;
    }
    assert forall|x:Sym| #[trigger] marks.v(a)(x)==selected_symbols(s,n)(x) by {
        if consumed(s,a,seeds@,i as int,x) {
            let j=choose|j:int|0<=j<i && #[trigger] reachable(s,a.mv@[seeds@[j] as int],Vertex::Symbol(x));
            let t=a.mv@[seeds@[j] as int];
            assert(root_terms(s,n)[j]==t);roots_exact(s,n,t);
        } else if selected_symbols(s,n)(x) {
            let t=choose|t:Tm|#[trigger] root_term(s,n,t) && #[trigger] reachable(s,t,Vertex::Symbol(x));
            roots_exact(s,n,t);
            let j=choose|j:int|0<=j<seeds.len() && #[trigger] root_terms(s,n)[j]==t;
            assert(a.mv@[seeds@[j] as int]==t);
        }
    }
    marks
}

}
