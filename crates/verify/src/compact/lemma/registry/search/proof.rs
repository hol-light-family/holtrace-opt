//! Proofs for the search frontier and its traversal order.
use super::*;

verus! {

pub(super) open spec fn eligible(a:&Arena, r:Registered, prefix:Seq<Key>, work:Seq<Term>) -> bool {
    prefix.is_prefix_of(r.key()) && prefix.len()>0
        && semantics::matches_path(tokens(a,r.path).skip((prefix.len()-1) as int),work)
}

proof fn take_edge(a:&Arena,r:Registered,prefix:Seq<Key>,work:Seq<Term>,token:Token)
    requires a.wf(),r.valid(a),eligible(a,r,prefix,work),
        work.len()>0,token.valid(a),token.value(a)==semantics::token(work[0])
    ensures eligible(a,r,prefix.push(0),work.skip(1))
        || (token.code()!=0 && eligible(a,r,prefix.push(token.code()),
            semantics::pending_after(work[0],work.skip(1),token.value(a))))
{
    let index=(prefix.len()-1) as int;
    let tail=tokens(a,r.path).skip(index);
    assert(tail.len()>0);
    let edge=r.path[index];
    assert(edge.valid(a) && edge.value(a)==tail[0]);
    assert(r.key()[prefix.len() as int]==edge.code());
    assert(prefix.push(edge.code()).is_prefix_of(r.key()));
    assert(tokens(a,r.path).skip(index+1) =~= tail.skip(1));
    if edge is Var {
        assert(edge.code()==0);
    } else {
        assert(edge.value(a)==token.value(a));
        code_value(a,edge,token);
        assert(edge.code()==token.code() && token.code()!=0);
    }
}

pub(super) open spec fn earlier(p:Seq<Key>,q:Seq<Key>) -> bool
    decreases p.len()
{
    if p.len()==0 || q.len()==0 { false }
    else if p[0]==q[0] { earlier(p.skip(1),q.skip(1)) }
    else { q[0]==0 && p[0]!=0 }
}

proof fn earlier_prefix(p:Seq<Key>,q:Seq<Key>,p2:Seq<Key>,q2:Seq<Key>)
    requires earlier(p,q),p.is_prefix_of(p2),q.is_prefix_of(q2)
    ensures earlier(p2,q2)
    decreases p.len()
{
    if p[0]==q[0] {
        assert(p.skip(1).is_prefix_of(p2.skip(1)));
        assert(q.skip(1).is_prefix_of(q2.skip(1)));
        earlier_prefix(p.skip(1),q.skip(1),p2.skip(1),q2.skip(1));
    }
}

proof fn sibling_order(p:Seq<Key>,literal:Key)
    requires literal!=0
    ensures earlier(p.push(literal),p.push(0))
    decreases p.len()
{
    if p.len()>0 {
        assert(p.push(literal).skip(1) =~= p.skip(1).push(literal));
        assert(p.push(0).skip(1) =~= p.skip(1).push(0));
        sibling_order(p.skip(1),literal);
    }
}

proof fn semantic_order(a:&Arena,p:Seq<Token>,q:Seq<Token>)
    requires a.wf(),valid_tokens(a,p),valid_tokens(a,q)
    ensures earlier(codes(p),codes(q))==net::more_specific(tokens(a,p),tokens(a,q))
    decreases p.len()
{
    if p.len()>0 && q.len()>0 {
        code_value(a,p[0],q[0]);
        assert(p[0].code()==0 <==> (p[0].value(a) is Var));
        assert(q[0].code()==0 <==> (q[0].value(a) is Var));
        if p[0].code()==q[0].code() {
            let p1=p.skip(1); let q1=q.skip(1);
            assert forall|i:int| 0<=i<p1.len() implies #[trigger] p1[i].valid(a) by {assert(p1[i]==p[i+1]);}
            assert forall|i:int| 0<=i<q1.len() implies #[trigger] q1[i].valid(a) by {assert(q1[i]==q[i+1]);}
            assert(codes(p).skip(1) =~= codes(p1));
            assert(codes(q).skip(1) =~= codes(q1));
            assert(tokens(a,p).skip(1) =~= tokens(a,p1));
            assert(tokens(a,q).skip(1) =~= tokens(a,q1));
            semantic_order(a,p1,q1);
        }
    }
}

pub(super) open spec fn ordered(index:&Trie<Leaf>,todo:Seq<Task>) -> bool {
    forall|i:int,j:int| 0<=i<j<todo.len() ==>
        earlier(index.route((#[trigger] todo[j]).node),index.route((#[trigger] todo[i]).node))
}

pub(super) open spec fn push_task(todo:Seq<Task>,task:Option<Task>) -> Seq<Task> {
    match task { Some(t)=>todo.push(t),None=>todo }
}

pub(super) proof fn ordered_children(index:&Trie<Leaf>, before:Seq<Task>, from:Task,
    wildcard:Option<Task>, concrete:Option<Task>, code:Key)
    requires ordered(index,before), before.len()>0, before.last()==from, code!=0 || concrete is None,
        wildcard matches Some(w) ==> index.route(w.node)==index.route(from.node).push(0),
        concrete matches Some(c) ==> index.route(c.node)==index.route(from.node).push(code)
    ensures ordered(index,push_task(push_task(before.drop_last(),wildcard),concrete))
{
    let shorter=before.drop_last();
    let next=push_task(push_task(shorter,wildcard),concrete);
    let parent=index.route(from.node);
    assert(from==before[before.len()-1]);
    assert forall|i:int,j:int| 0<=i<j<next.len() implies
        earlier(index.route((#[trigger] next[j]).node),index.route((#[trigger] next[i]).node)) by {
        if j<shorter.len() {
            assert(next[i]==before[i] && next[j]==before[j]);
        } else if i<shorter.len() {
            let path=index.route(next[j].node);
            assert(next[i]==before[i]);
            assert(parent.is_prefix_of(path));
            assert(earlier(parent,index.route(before[i].node)));
            earlier_prefix(parent,index.route(before[i].node),path,index.route(before[i].node));
        } else {
            assert(next[i]==wildcard->Some_0 && next[j]==concrete->Some_0);
            sibling_order(parent,code);
        }
    }
}

pub(super) open spec fn weight(n:nat) -> nat
    decreases n
{
    if n==0 { 1 } else { 3*weight((n-1) as nat) }
}

proof fn weight_increasing(n:nat,m:nat)
    requires n<=m
    ensures 0<weight(n)<=weight(m)
    decreases m
{
    if m>0 {
        if n<m {
            weight_increasing(n,(m-1) as nat);
        } else {
            weight_increasing((m-1) as nat,(m-1) as nat);
        }
    }
}

pub(super) open spec fn remaining(todo:Seq<Task>,size:nat) -> nat
    decreases todo.len()
{
    if todo.len()==0 { 0 } else {
        remaining(todo.drop_last(),size) + weight((size-todo.last().node) as nat)
    }
}

proof fn account_task(todo:Seq<Task>,size:nat,task:Option<Task>)
    ensures remaining(push_task(todo,task),size)==remaining(todo,size)
        + if let Some(x)=task { weight((size-x.node) as nat) } else { 0nat }
{
    if let Some(x)=task {
        assert(todo.push(x).drop_last() =~= todo);
    }
}

pub(super) proof fn less_work(before:Seq<Task>, size:nat, from:Task, wildcard:Option<Task>, concrete:Option<Task>)
    requires before.len()>0,before.last()==from,from.node<=size,
        wildcard matches Some(w) ==> from.node<w.node<=size,
        concrete matches Some(c) ==> from.node<c.node<=size
    ensures remaining(push_task(push_task(before.drop_last(),wildcard),concrete),size)<remaining(before,size)
{
    let rest=before.drop_last();
    account_task(rest,size,wildcard);
    account_task(push_task(rest,wildcard),size,concrete);
    let n=(size-from.node) as nat;
    if n==0 {
        assert(wildcard is None && concrete is None);
    } else {
        weight_increasing((n-1) as nat,(n-1) as nat);
        if let Some(w)=wildcard {weight_increasing((size-w.node) as nat,(n-1) as nat);}
        if let Some(c)=concrete {weight_increasing((size-c.node) as nat,(n-1) as nat);}
    }
}


pub(super) open spec fn eligible_for(a:&Arena,r:Registered,index:&Trie<Leaf>,task:Task) -> bool {
    eligible(a,r,index.route(task.node),task.pending@)
}

pub(super) open spec fn covers(a:&Arena,r:Registered,index:&Trie<Leaf>,todo:Seq<Task>) -> bool {
    exists|i:int| 0<=i<todo.len() && eligible_for(a,r,index,#[trigger] todo[i])
}

pub(super) proof fn completed(a:&Arena,r:Registered,root:Seq<Key>)
    requires eligible(a,r,root,seq![])
    ensures r.key()==root
{
    assert(tokens(a,r.path).skip((root.len()-1) as int).len()==0);
    assert(root =~= r.key());
}

impl Rules {
    pub(super) proof fn record_at(&self,a:&Arena,key:Seq<Key>,leaf:Leaf) -> (i:int)
        requires self.valid(a),self.trie.values(key)==Some(leaf)
        ensures 0<=i<self.records@.len(),self.records@[i].key()==key,self.records@[i].leaf==leaf,
            self.records@[i].valid(a)
    {
        let i=choose|i:int| 0<=i<self.records@.len()
            && self.records@[i].key()==key && self.records@[i].leaf==leaf;
        assert(self.records@[i].valid(a));
        i
    }

    pub(super) proof fn branch_coverage(&self,a:&Arena,r:Registered,before:Seq<Task>,from:Task, token:Token,
        wildcard:Option<Task>,concrete:Option<Task>)
        requires a.wf(),self.valid(a),r.valid(a),self.trie.values(r.key())==Some(r.leaf),
            before.len()>0,before.last()==from,covers(a,r,&self.trie,before),from.pending@.len()>0,
            token.valid(a),token.value(a)==semantics::token(from.pending@[0]),
            match wildcard {
                Some(w)=>self.trie.route(w.node)==self.trie.route(from.node).push(0)
                    && w.pending@==from.pending@.skip(1),
                None=>!self.trie.positions().contains_key(self.trie.route(from.node).push(0)),
            },
            match concrete {
                Some(c)=>self.trie.route(c.node)==self.trie.route(from.node).push(token.code())
                    && c.pending@==semantics::pending_after(from.pending@[0],from.pending@.skip(1),token.value(a)),
                None=>token.code()==0 || !self.trie.positions().contains_key(self.trie.route(from.node).push(token.code())),
            }
        ensures covers(a,r,&self.trie,push_task(push_task(before.drop_last(),wildcard),concrete))
    {
        let j=choose|j:int| 0<=j<before.len() && eligible_for(a,r,&self.trie,before[j]);
        let rest=before.drop_last();
        let with_wild=push_task(rest,wildcard);
        let after=push_task(with_wild,concrete);
        if j<rest.len() {
            assert(after[j]==before[j]);
        } else {
            let prefix=self.trie.route(from.node);
            assert(before[j]==from);
            assert(eligible_for(a,r,&self.trie,from));
            take_edge(a,r,prefix,from.pending@,token);
            self.trie.has_value(r.key());
            if eligible(a,r,prefix.push(0),from.pending@.skip(1)) {
                self.trie.has_prefix(r.key(),prefix.push(0));
                assert(wildcard is Some);
                assert(after[rest.len() as int]==wildcard->Some_0);
                assert(eligible_for(a,r,&self.trie,after[rest.len() as int]));
            } else {
                self.trie.has_prefix(r.key(),prefix.push(token.code()));
                assert(concrete is Some);
                assert(after[with_wild.len() as int]==concrete->Some_0);
                assert(eligible_for(a,r,&self.trie,after[with_wild.len() as int]));
            }
        }
    }

    /// The first fitting leaf dominates every rule still on the stack.
    pub(super) proof fn finish_search(&self,a:&Arena,t:u32,side:Side,from:Task,before:Seq<Task>,i:int)
        requires a.wf(),self.valid(a),t<a.mv@.len(),
            before.len()>0, before.last()==from, from.pending@.len()==0,
            ordered(&self.trie,before),
            0<=i<self.records@.len(),self.records@[i].key()==self.trie.route(from.node),
            semantics::applies(self.records@[i].value(a),side.value(),a.mv@[t as int]),
            forall|j:int| 0<=j<self.records@.len()
                && semantics::applies((#[trigger] self.records@[j]).value(a),side.value(),a.mv@[t as int])
                ==> covers(a,self.records@[j],&self.trie,before)
        ensures net::select(self.view(a),side.value(),a.mv@[t as int])==Some(self.records@[i].value(a))
    {
        let best=self.records@[i];
        let entry=best.value(a);
        let view=self.view(a);
        let target=a.mv@[t as int];
        assert(view[i]==entry && view.contains(entry));
        assert forall|j:int| 0<=j<view.len() && semantics::applies(#[trigger] view[j],side.value(),target)
            implies semantics::pattern(view[j])==semantics::pattern(entry)
                || net::more_specific(semantics::pattern(entry),semantics::pattern(view[j])) by {
            let r=self.records@[j];
            assert(r.value(a)==view[j]);
            assert(covers(a,r,&self.trie,before));
            let k=choose|k:int| 0<=k<before.len() && eligible_for(a,r,&self.trie,before[k]);
            let prefix=self.trie.route(before[k].node);
            if k==before.len()-1 {
                completed(a,r,prefix);
                assert(prefix==best.key() && r.key()==best.key());
                same_key(a,r,best);
            } else {
                assert(earlier(best.key(),prefix)) by { assert(from==before[before.len()-1]); }
                earlier_prefix(best.key(),prefix,best.key(),r.key());
                assert(best.key()[0]==r.key()[0]);
                assert(best.key().skip(1) =~= codes(best.path));
                assert(r.key().skip(1) =~= codes(r.path));
                semantic_order(a,best.path,r.path);
            }
        }
        semantics::greatest_fitting_key_is_selected(view,side.value(),target,entry);
    }

}

}
