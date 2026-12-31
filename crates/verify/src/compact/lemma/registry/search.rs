//! Depth-first traversal of the concrete edge and the wildcard edge.
use super::*;
use holtrace_spec::hol::Term;
use super::super::trie_cursor::Cursor;

mod proof;
use self::proof::*;
use super::super::trie_proof as semantics;

verus! {

#[derive(Clone,Copy)]
struct Task {
    node:usize,
    next:Option<usize>,
    pending:Ghost<Seq<Term>>,
}

impl Task {
    spec fn valid(self,index:&Trie<Leaf>,cursor:&Cursor,root:usize) -> bool {
        &&& index.node_exists(self.node) && self.node<index.size()
        &&& index.route(self.node).len()>0 && index.route(self.node)[0]==root as Key
        &&& cursor.exists(self.next) && self.pending@==cursor.terms(self.next)
    }
}

fn matches(a:&Arena,pattern:u32,target:u32) -> (r:bool)
    requires a.wf(),pattern<a.mv@.len(),target<a.mv@.len()
    ensures r==(net::fits(a.mv@[pattern as int],a.mv@[target as int],Set::empty(),Map::empty()) is Some)
{
    let mut vars=Values::new();
    let mut bound=Vec::new();
    proof {
        terms(a,bound@).to_set_ensures();
        assert(terms(a,bound@).to_set() =~= Set::<Tm>::empty());
        assert(vars.view(a) =~= Map::<Tm,Tm>::empty());
    }
    fits(a,pattern,target,&mut bound,&mut vars)
}

impl Rules {
    #[verifier::spinoff_prover]
    #[verifier::rlimit(45)]
    pub(super) fn find(&self,a:&Arena,side:Side,t:u32) -> (out:Option<Leaf>)
        requires a.wf(),self.valid(a),t<a.mv@.len()
        ensures net::select(self.view(a),side.value(),a.mv@[t as int]) == match out {
            Some(o)=>Some(Entry {op:o.rule.op,count:o.rule.count as nat,lemma:o.rule.lemma as nat,
                side:side.value(),pattern:a.mv@[o.term as int]}),
            None=>None,
        }
    {
        let mut cursor=Cursor::new();
        let next=cursor.start(a,t);
        let root=root_id(side);
        let at=self.trie.root(root);
        let ghost opening=seq![nameless(a.mv@[t as int])];
        let start=Task {node:at,next:Some(next),pending:Ghost(opening)};
        assert(start.valid(&self.trie,&cursor,root));
        let mut todo=Vec::new();
        todo.push(start);
        assert forall|i:int| 0<=i<self.records@.len()
            && semantics::applies((#[trigger] self.records@[i]).value(a),side.value(),a.mv@[t as int])
            implies covers(a,self.records@[i],&self.trie,todo@) by {
            let r=self.records@[i];
            assert(r.valid(a));
            assert(r.side.value()==side.value() && root_number(r.side)==root);
            semantics::fitting_pattern_is_a_matching_path(r.value(a).pattern,a.mv@[t as int]);
            assert(tokens(a,r.path).skip(0) =~= tokens(a,r.path));
            assert(eligible_for(a,r,&self.trie,todo@[0]));
        }
        while todo.len()>0
            invariant self.valid(a),a.wf(),t<a.mv@.len(),cursor.valid(a),
                root==root_number(side),root<3,
                forall|i:int| 0<=i<todo@.len() ==> (#[trigger] todo@[i]).valid(&self.trie,&cursor,root),
                ordered(&self.trie,todo@),
                forall|i:int| 0<=i<self.records@.len()
                    && semantics::applies((#[trigger] self.records@[i]).value(a),side.value(),a.mv@[t as int])
                    ==> covers(a,self.records@[i],&self.trie,todo@)
            decreases remaining(todo@,self.trie.size())
        {
            let ghost before=todo@;
            let from=todo.pop().unwrap();
            let ghost prefix=self.trie.route(from.node);
            assert(from==before.last());
            assert(from==before[before.len()-1] && from.valid(&self.trie,&cursor,root));
            if from.next.is_none() {
                proof {cursor.empty(); assert(from.pending@==Seq::<Term>::empty());}
                let leaf=self.trie.leaf(from.node);
                if let Some(found)=leaf {
                    let ghost i=self.record_at(a,prefix,found);
                    assert(found.term<a.mv@.len());
                    if matches(a,found.term,t) {
                        proof {
                            let r=self.records@[i];
                            assert(root_number(r.side)==root && r.side.value()==side.value());
                            assert(semantics::applies(r.value(a),side.value(),a.mv@[t as int]));
                            self.finish_search(a,t,side,from,before,i);
                        }
                        return Some(found);
                    }
                }
                proof {
                    assert forall|i:int| 0<=i<self.records@.len()
                        && semantics::applies((#[trigger] self.records@[i]).value(a),side.value(),a.mv@[t as int])
                        implies covers(a,self.records@[i],&self.trie,todo@) by {
                        let r=self.records@[i];
                        assert(covers(a,r,&self.trie,before));
                        let j=choose|j:int| 0<=j<before.len() && eligible_for(a,r,&self.trie,before[j]);
                        if j==todo@.len() {
                            completed(a,r,prefix);
                            assert(leaf==Some(r.leaf));
                            assert(false);
                        } else {
                            assert(todo@[j]==before[j]);
                        }
                    }
                    less_work(before,self.trie.size(),from,None,None);
                }
            } else {
                let at=from.next.unwrap();
                let token=cursor.token(a,at);
                let key=token.encode();
                let tail=cursor.tail(a,at);
                let ghost wt=from.pending@.skip(1);
                let ghost ct=semantics::pending_after(from.pending@[0],wt,token.value(a));
                let ghost previous=cursor;
                proof { cursor.nonempty(a,at); cursor.same(); }
                let wildcard=match self.trie.child(from.node,0) {
                    Some(node)=>{
                        let w=Task {node,next:tail,pending:Ghost(wt)};
                        todo.push(w);
                        Some(w)
                    },
                    None=>None,
                };
                let concrete=if key==0 {None} else {
                    match self.trie.child(from.node,key) {
                        Some(node)=>{
                            let next=cursor.descend(a,at);
                            let c=Task {node,next,pending:Ghost(ct)};
                            todo.push(c);
                            Some(c)
                        },
                        None=>None,
                    }
                };
                proof {
                    assert(todo@==push_task(push_task(before.drop_last(),wildcard),concrete));
                    assert(cursor.extends(&previous));
                    assert forall|i:int| 0<=i<todo@.len() implies (#[trigger] todo@[i]).valid(&self.trie,&cursor,root) by {
                        let task=todo@[i];
                        if i<before.len()-1 {
                            assert(task==before[i]);
                            assert(task.valid(&self.trie,&previous,root));
                            cursor.keeps(&previous,task.next);
                        } else if wildcard is Some && task==wildcard->Some_0 {
                            cursor.keeps(&previous,tail);
                        } else {
                            assert(concrete is Some && task==concrete->Some_0);
                        }
                    }
                    ordered_children(&self.trie,before,from,wildcard,concrete,key);
                    less_work(before,self.trie.size(),from,wildcard,concrete);
                    assert forall|i:int| 0<=i<self.records@.len()
                        && semantics::applies((#[trigger] self.records@[i]).value(a),side.value(),a.mv@[t as int])
                        implies covers(a,self.records@[i],&self.trie,todo@) by {
                        let r=self.records@[i];
                        assert(r.valid(a) && self.trie.values(r.key())==Some(r.leaf));
                        self.branch_coverage(a,r,before,from,token,wildcard,concrete);
                    }
                }
            }
        }
        proof {
            let result=net::select(self.view(a),side.value(),a.mv@[t as int]);
            semantics::select_is_most_specific(self.view(a),side.value(),a.mv@[t as int]);
            if let Some(e)=result {
                let i=choose|i:int| 0<=i<self.view(a).len() && self.view(a)[i]==e;
                assert(self.records@[i].value(a)==e);
                assert(covers(a,self.records@[i],&self.trie,todo@));
                assert(false);
            }
        }
        None
    }
}

}
