//! Worklist closure of the syntax and definition graph.
use super::graph::*;
use crate::kernel::{arena::*,replay::*};
use holtrace_spec::trace::{axioms::*,state::St,syntax::*};
use std::collections::HashSet;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn terms(a:&Arena,ids:Seq<u32>)->Seq<Tm> {
    ids.map_values(|id:u32| a.mv@[id as int])
}

spec fn safe(a:&Arena,s:St,root:Tm,ns:Seq<Node>)->bool {
    forall|i:int| 0<=i<ns.len() ==> (#[trigger] ns[i]).valid(a) && reachable(s,root,ns[i].value(a))
}

spec fn cursors(ns:Seq<Node>,seen:Set<u64>)->bool {
    forall|k:u64| #[trigger] seen.contains(k) <==> exists|i:int| 0<=i<ns.len() && #[trigger] ns[i].code()==k
}

spec fn expanded(a:&Arena,s:St,ns:Seq<Node>,upto:int)->bool {
    forall|i:int,v:Vertex| 0<=i<upto && #[trigger] edge(s,ns[i].value(a),v) ==> values(a,ns).contains(v)
}

spec fn conclusions(a:&Arena,ns:Seq<Node>,upto:int,ids:Seq<u32>,s:St)->bool {
    forall|t:Tm| #[trigger] terms(a,ids).contains(t) <==>
        exists|i:int| 0<=i<upto && ns[i].value(a) is Symbol && #[trigger] edge(s,ns[i].value(a),Vertex::Term(t))
}

proof fn preserved(a:&Arena,old:Seq<Node>,new:Seq<Node>)
    requires old.is_prefix_of(new)
    ensures forall|v:Vertex| #[trigger] values(a,old).contains(v) ==> values(a,new).contains(v)
{
    assert forall|v:Vertex| values(a,old).contains(v) implies #[trigger] values(a,new).contains(v) by {
        let i=choose|i:int|0<=i<old.len() && #[trigger] values(a,old)[i]==v;
        assert(old[i]==new[i] && values(a,new)[i]==v);
    }
}

fn visit(a:&Arena,tab:&Tab,seed:u32,list:&mut Vec<Node>,seen:&mut HashSet<u64>,node:Node)
    requires seed<a.mv@.len(),safe(a,tab.st@,a.mv@[seed as int],old(list)@),cursors(old(list)@,old(seen)@),
        vstd::std_specs::hash::hash_set_wf(old(seen)),node.valid(a),a.wf(),
        reachable(tab.st@,a.mv@[seed as int],node.value(a))
    ensures old(list)@.is_prefix_of(final(list)@),safe(a,tab.st@,a.mv@[seed as int],final(list)@),
        cursors(final(list)@,final(seen)@),vstd::std_specs::hash::hash_set_wf(final(seen)),
        values(a,final(list)@).contains(node.value(a))
{
    broadcast use vstd::std_specs::hash::group_hash_axioms;
    if seen.insert(node.key()) {
        list.push(node);
        assert forall|k:u64| seen@.contains(k) <==> exists|i:int| 0<=i<list.len() && #[trigger] list@[i].code()==k by {
            if k==node.code(){assert(list@[list.len()-1]==node);}
            else if old(seen)@.contains(k) {
                let h=choose|h:int|0<=h<old(list).len() && #[trigger] old(list)@[h].code()==k;
                assert(list@[h]==old(list)@[h]);
            } else if exists|h:int|0<=h<list.len() && #[trigger] list@[h].code()==k {
                let h=choose|h:int|0<=h<list.len() && #[trigger] list@[h].code()==k;
                assert(h<old(list).len() && list@[h]==old(list)@[h]);
            }
        }
        assert(values(a,list@)[list.len()-1]==node.value(a));
    } else {
        let ghost i=choose|i:int|0<=i<list.len() && #[trigger] list@[i].code()==node.code();
        proof {node.same(list@[i],a);}
        assert(values(a,list@)[i]==node.value(a));
    }
}

pub(crate) fn closure(a:&Arena,tab:&Tab,seed:u32)->(result:(Vec<u32>,Vec<Node>))
    requires a.wf(),tab.tables(a),seed<a.mv@.len()
    ensures (forall|i:int|0<=i<result.1.len() ==> (#[trigger] result.1@[i]).valid(a)),
        (forall|v:Vertex| #[trigger] values(a,result.1@).contains(v)==reachable(tab.st@,a.mv@[seed as int],v)),
        (forall|i:int| 0<=i<result.0.len() ==> (#[trigger] result.0@[i])<a.mv@.len()),
        (forall|t:Tm| #[trigger] terms(a,result.0@).contains(t) <==> uses_definition(tab.st@,a.mv@[seed as int],t))
{
    broadcast use vstd::std_specs::hash::group_hash_axioms;
    let mut ids=Vec::new();
    let mut seen=HashSet::<u64>::new();
    let mut list=Vec::new();
    let ghost s=tab.st@;
    let ghost root=a.mv@[seed as int];
    proof {source(s,root);}
    visit(a,tab,seed,&mut list,&mut seen,Node::Term(seed));
    let mut i=0usize;
    while i<list.len()
        invariant
            i<=list.len(),a.wf(),tab.tables(a),root==a.mv@[seed as int],s==tab.st@,seed<a.mv@.len(),
            vstd::std_specs::hash::hash_set_wf(&seen),safe(a,s,root,list@),cursors(list@,seen@),
            expanded(a,s,list@,i as int),values(a,list@).contains(Vertex::Term(root)),
            conclusions(a,list@,i as int,ids@,s), forall|n:int| 0<=n<ids.len() ==> (#[trigger] ids@[n])<a.mv@.len()
        decreases usize::MAX-i
    {
        let node=list[i];
        let ghost initial=list@;
        let ghost prior=ids@;
        let children=children(a,tab,node);
        let mut j=0usize;
        while j<children.len()
            invariant
                i<initial.len(),j<=children.len(),initial.is_prefix_of(list@),a.wf(),tab.tables(a),
                root==a.mv@[seed as int],s==tab.st@,seed<a.mv@.len(),node==initial[i as int],
                safe(a,s,root,initial),expanded(a,s,initial,i as int),conclusions(a,initial,i as int,prior,s),
                values(a,initial).contains(Vertex::Term(root)),
                vstd::std_specs::hash::hash_set_wf(&seen),safe(a,s,root,list@),cursors(list@,seen@),
                forall|z:int|0<=z<children.len() ==> (#[trigger] children@[z]).valid(a),
                forall|v:Vertex| #[trigger] values(a,children@).contains(v) == edge(s,node.value(a),v),
                node.value(a) is Symbol ==> forall|z:int|0<=z<children.len() ==> (#[trigger] children@[z]) is Term,
                forall|z:int|0<=z<j ==> values(a,list@).contains(#[trigger] children@[z].value(a)),
                forall|t:Tm| #[trigger] terms(a,ids@).contains(t) <==>
                    terms(a,prior).contains(t) || (node.value(a) is Symbol &&
                        exists|z:int|0<=z<j && #[trigger] children@[z].value(a)==Vertex::Term(t)),
                forall|z:int|0<=z<ids.len() ==> (#[trigger] ids@[z])<a.mv@.len()
            decreases children.len()-j
        {
            let next=children[j];
            assert(values(a,children@)[j as int]==next.value(a));
            assert(initial[i as int].value(a)==node.value(a));
            assert(reachable(s,root,node.value(a)));
            assert(values(a,children@).contains(next.value(a)));
            proof {followed(s,root,node.value(a),next.value(a));}
            let ghost prev=list@;
            visit(a,tab,seed,&mut list,&mut seen,next);
            proof {preserved(a,prev,list@);assert(initial.is_prefix_of(list@));}
            let ghost prev_ids=ids@;
            if node.symbol() {
                if let Node::Term(id)=next {
                    let ghost earlier=terms(a,ids@);
                    ids.push(id);
                    assert(terms(a,ids@) =~= earlier.push(a.mv@[id as int]));
                }
            }
            assert forall|t:Tm| #[trigger] terms(a,ids@).contains(t) <==>
                terms(a,prior).contains(t) || (node.value(a) is Symbol &&
                        exists|z:int|0<=z<=j && #[trigger] children@[z].value(a)==Vertex::Term(t)) by {
                let test=|z:int| children@[z].value(a)==Vertex::Term(t);
                assert((exists|z:int|0<=z<=j && #[trigger] test(z)) == ((exists|z:int|0<=z<j && #[trigger] test(z)) || test(j as int))) by {
                    if exists|z:int|0<=z<=j && #[trigger] test(z) {let z=choose|z:int|0<=z<=j && #[trigger] test(z);if z<j {assert(test(z));}}
                }
                if node.value(a) is Symbol {
                    let id=next->Term_0;
                    assert(next is Term && next.value(a)==Vertex::Term(a.mv@[id as int]));
                    assert(terms(a,ids@)==terms(a,prev_ids).push(a.mv@[id as int]));
                    member_push(terms(a,prev_ids),a.mv@[id as int],t);
                }
                assert(terms(a,prev_ids).contains(t) == (terms(a,prior).contains(t) || (node.value(a) is Symbol && exists|z:int|0<=z<j && #[trigger] children@[z].value(a)==Vertex::Term(t))));
            }
            j+=1;
        }
        proof {
            preserved(a,initial,list@);
            assert forall|h:int,v:Vertex| 0<=h<=i && #[trigger] edge(s,list@[h].value(a),v) implies values(a,list@).contains(v) by {
                assert(list@[h]==initial[h]);
                if h<i {assert(values(a,initial).contains(v));}
                else {
                    assert(edge(s,node.value(a),v) && values(a,children@).contains(v));
                    let z=choose|z:int|0<=z<children.len() && #[trigger] values(a,children@)[z]==v;
                    assert(children@[z].value(a)==v);
                }
            }
            assert forall|t:Tm| #[trigger] terms(a,ids@).contains(t) <==>
                exists|h:int|0<=h<=i && list@[h].value(a) is Symbol && #[trigger] edge(s,list@[h].value(a),Vertex::Term(t)) by {
                if node.value(a) is Symbol && edge(s,node.value(a),Vertex::Term(t)) {
                    assert(values(a,children@).contains(Vertex::Term(t)));
                    let z=choose|z:int|0<=z<children.len() && #[trigger] values(a,children@)[z]==Vertex::Term(t);
                    assert(children@[z].value(a)==Vertex::Term(t));
                }
                assert forall|h:int|0<=h<=i implies list@[h]==initial[h] by {}
                if terms(a,ids@).contains(t) {
                    if terms(a,prior).contains(t) {
                        let h=choose|h:int|0<=h<i && initial[h].value(a) is Symbol && #[trigger] edge(s,initial[h].value(a),Vertex::Term(t));
                        assert(list@[h]==initial[h]);
                    } else {
                        let z=choose|z:int|0<=z<children.len() && #[trigger] children@[z].value(a)==Vertex::Term(t);
                        assert(values(a,children@)[z]==Vertex::Term(t));assert(values(a,children@).contains(Vertex::Term(t)));
                        assert(edge(s,node.value(a),Vertex::Term(t)));
                    }
                } else if exists|h:int|0<=h<=i && list@[h].value(a) is Symbol && #[trigger] edge(s,list@[h].value(a),Vertex::Term(t)){
                    let h=choose|h:int|0<=h<=i && list@[h].value(a) is Symbol && #[trigger] edge(s,list@[h].value(a),Vertex::Term(t));
                    if h<i {
                        assert(initial[h].value(a) is Symbol && edge(s,initial[h].value(a),Vertex::Term(t)));
                        assert(exists|z:int|0<=z<i && initial[z].value(a) is Symbol && #[trigger] edge(s,initial[z].value(a),Vertex::Term(t)));
                        assert(terms(a,prior).contains(t));
                    }
                }
            }
        }
        i+=1;
    }
    let ghost inside=|v:Vertex|values(a,list@).contains(v);
    assert(holtrace_spec::trace::axioms::closed(s,inside)) by {
        assert forall|v:Vertex,w:Vertex| inside(v) && #[trigger] edge(s,v,w) implies inside(w) by {
            let j=choose|j:int|0<=j<list.len() && #[trigger] values(a,list@)[j]==v;
            assert(list@[j].value(a)==v);
        }
    }
    assert forall|t:Tm| #[trigger] terms(a,ids@).contains(t) <==> uses_definition(s,root,t) by {
        if uses_definition(s,root,t) {
            let x=choose|x:holtrace_spec::trace::Sym| #[trigger] reachable(s,root,Vertex::Symbol(x)) && declares(s,x,t);
            assert(inside(Vertex::Symbol(x)));
            let j=choose|j:int|0<=j<list.len() && #[trigger] values(a,list@)[j]==Vertex::Symbol(x);
            assert(list@[j].value(a)==Vertex::Symbol(x));
            assert(edge(s,list@[j].value(a),Vertex::Term(t)));
            assert(terms(a,ids@).contains(t));
        } else if terms(a,ids@).contains(t) {
            let j=choose|j:int|0<=j<list.len() && list@[j].value(a) is Symbol && #[trigger] edge(s,list@[j].value(a),Vertex::Term(t));
            let x=list@[j].value(a)->Symbol_0;
            assert(reachable(s,root,Vertex::Symbol(x)) && declares(s,x,t));
            assert(uses_definition(s,root,t));
        }
    }
    assert forall|v:Vertex| #[trigger] values(a,list@).contains(v)==reachable(s,root,v) by {
        if inside(v) {
            let i=choose|i:int|0<=i<list.len() && #[trigger] values(a,list@)[i]==v;
            assert(list@[i].value(a)==v);
        } else if reachable(s,root,v) {assert(inside(Vertex::Term(root)));assert(inside(v));}
    }
    (ids,list)
}

pub(super) fn ground(a:&Arena,tab:&Tab,seed:u32)->(ids:Vec<u32>)
    requires a.wf(),tab.tables(a),seed<a.mv@.len()
    ensures forall|i:int| 0<=i<ids.len() ==> (#[trigger] ids@[i])<a.mv@.len(),
        forall|t:Tm| #[trigger] terms(a,ids@).contains(t) <==> uses_definition(tab.st@,a.mv@[seed as int],t)
{closure(a,tab,seed).0}

}
