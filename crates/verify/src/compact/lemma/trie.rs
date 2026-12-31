//! A flat trie with one root for each side of a rule.
use std::collections::HashMap;
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

pub(super) type Key = u128;

struct Node<T> {
    children: HashMap<Key, usize>,
    leaf: Option<T>,
    path: Ghost<Seq<Key>>,
}

impl<T> Node<T> {
    fn new(Ghost(path): Ghost<Seq<Key>>) -> (node: Self)
        ensures node.children@ == Map::<Key,usize>::empty(),
            vstd::std_specs::hash::hash_map_wf(&node.children),
            node.leaf is None, node.path@ == path
    {
        Self { children: HashMap::new(), leaf: None, path: Ghost(path) }
    }
}

pub(super) struct Trie<T> {
    nodes: Vec<Node<T>>,
    positions: Ghost<Map<Seq<Key>,usize>>,
}

proof fn split_last(a: Seq<Key>, b: Seq<Key>, x: Key, y: Key)
    requires a.push(x) == b.push(y)
    ensures a == b, x == y
{
    assert(a.push(x).last() == x);
    assert(b.push(y).last() == y);
    assert(a.push(x).drop_last() =~= a);
    assert(b.push(y).drop_last() =~= b);
}

impl<T: Copy> Trie<T> {
    pub(super) closed spec fn route(&self, at: usize) -> Seq<Key> {
        self.nodes@[at as int].path@
    }

    pub(super) closed spec fn positions(&self) -> Map<Seq<Key>,usize> {
        self.positions@
    }

    pub(super) closed spec fn size(&self) -> nat { self.nodes@.len() }

    pub(super) closed spec fn node_exists(&self, at: usize) -> bool {
        at < self.nodes@.len()
    }

    pub(super) closed spec fn values(&self, path: Seq<Key>) -> Option<T> {
        if self.positions@.contains_key(path) {
            self.nodes@[self.positions@[path] as int].leaf
        } else {
            None
        }
    }

    spec fn node_ok(&self, at: usize) -> bool {
        let node = self.nodes@[at as int];
        &&& vstd::std_specs::hash::hash_map_wf(&node.children)
        &&& self.positions@.contains_key(node.path@)
        &&& self.positions@[node.path@] == at
        &&& forall|edge:Key| #[trigger] node.children@.contains_key(edge)
            == self.positions@.contains_key(node.path@.push(edge))
        &&& forall|edge:Key| node.children@.contains_key(edge) ==>
            #[trigger] node.children@[edge] == self.positions@[node.path@.push(edge)]
                && at < node.children@[edge]
    }

    pub(super) closed spec fn valid(&self) -> bool {
        &&& self.nodes@.len() >= 3
        &&& self.route(0) == seq![0u128] && self.route(1) == seq![1u128]
            && self.route(2) == seq![2u128]
        &&& forall|i:usize| self.node_exists(i) ==> #[trigger] self.node_ok(i)
        &&& forall|path:Seq<Key>| #[trigger] self.positions@.contains_key(path) ==> {
            let i = self.positions@[path];
            self.node_exists(i) && self.route(i) == path
                && (path.len()>1 ==> self.positions@.contains_key(path.drop_last()))
        }
    }

    pub(super) proof fn position(&self, at: usize)
        requires self.valid(), self.node_exists(at)
        ensures self.positions().contains_key(self.route(at)),
            self.positions()[self.route(at)] == at
    {
        assert(self.node_ok(at));
    }

    pub(super) proof fn has_prefix(&self, path:Seq<Key>, prefix:Seq<Key>)
        requires self.valid(), self.positions().contains_key(path),
            prefix.is_prefix_of(path), prefix.len()>0
        ensures self.positions().contains_key(prefix)
        decreases path.len()
    {
        if prefix.len()<path.len() {
            let parent=path.drop_last();
            assert(self.positions().contains_key(parent));
            assert(prefix.is_prefix_of(parent));
            self.has_prefix(parent,prefix);
        } else {
            assert(prefix =~= path);
        }
    }

    pub(super) proof fn has_value(&self, path:Seq<Key>)
        requires self.values(path) is Some
        ensures self.positions().contains_key(path)
    {}

    pub(super) fn new() -> (r: Self)
        ensures r.valid(), forall|path:Seq<Key>| #[trigger] r.values(path) is None
    {
        let ghost zero_path=seq![0u128];
        let ghost one_path=seq![1u128];
        let ghost two_path=seq![2u128];
        assert(zero_path[0]==0 && one_path[0]==1 && two_path[0]==2);
        assert(zero_path!=one_path && zero_path!=two_path && one_path!=two_path);
        let zero=Node::new(Ghost(zero_path));
        let one=Node::new(Ghost(one_path));
        let two=Node::new(Ghost(two_path));
        let ghost z=zero;
        let ghost u=one;
        let ghost v=two;
        let r = Trie {
            nodes: vec![zero,one,two],
            positions: Ghost(Map::empty().insert(zero_path,0usize).insert(one_path,1usize).insert(two_path,2usize)),
        };
        proof {
            assert forall|i:usize| r.node_exists(i) implies #[trigger] r.node_ok(i) by {
                let node=r.nodes@[i as int];
                assert(node == if i==0 { z } else if i==1 { u } else { v });
                let path=r.route(i);
                assert(path.len()==1);
                if i==0 {
                    assert(path==zero_path);
                } else if i==1 {
                    assert(path==one_path);
                } else {
                    assert(i==2 && path==two_path);
                }
                assert(r.positions@[path]==i && r.positions@.contains_key(path));
                assert(node.children@ == Map::<Key,usize>::empty());
                assert(vstd::std_specs::hash::hash_map_wf(&node.children));
                assert forall|edge:Key| !#[trigger] r.positions@.contains_key(path.push(edge)) by {
                    assert(path.push(edge).len()==2);
                }
            }
        }
        r
    }

    pub(super) fn root(&self, at: usize) -> (r: usize)
        requires self.valid(), at < 3
        ensures r == at, self.node_exists(r), r<self.size(), self.route(r) == seq![at as u128]
    { at }

    pub(super) fn child(&self, at: usize, key: Key) -> (r: Option<usize>)
        requires self.valid(), self.node_exists(at)
        ensures match r {
            Some(i) => self.node_exists(i) && at<i<self.size() && self.route(i) == self.route(at).push(key),
            None => !self.positions().contains_key(self.route(at).push(key)),
        }
    {
        let node = &self.nodes[at];
        assert(self.node_ok(at));
        self.nodes[at].children.get(&key).copied()
    }

    pub(super) fn leaf(&self, at: usize) -> (r: Option<T>)
        requires self.valid(), self.node_exists(at)
        ensures r == self.values(self.route(at))
    {
        proof { self.position(at); }
        self.nodes[at].leaf
    }

    fn add_child(&mut self, at: usize, key: Key) -> (r: usize)
        requires old(self).valid(), old(self).node_exists(at),
            !old(self).positions().contains_key(old(self).route(at).push(key))
        ensures final(self).valid(), final(self).node_exists(r), final(self).route(r)==old(self).route(at).push(key),
            forall|i:usize| old(self).node_exists(i) ==> final(self).node_exists(i)
                && #[trigger] final(self).route(i)==old(self).route(i),
            forall|p:Seq<Key>| #[trigger] final(self).values(p)==old(self).values(p)
    {
        let ghost before = *self;
        let ghost prefix = before.route(at);
        let ghost route = prefix.push(key);
        let r = self.nodes.len();
        assert(before.node_ok(at));
        {
            let node = &mut self.nodes[at];
            node.children.insert(key,r);
        }
        self.nodes.push(Node::new(Ghost(route)));
        self.positions = Ghost(before.positions@.insert(route,r));
        proof {
            assert forall|i:usize| before.node_exists(i) implies self.node_exists(i)
                && #[trigger] self.route(i)==before.route(i) by {
                if i != at { assert(self.nodes@[i as int] == before.nodes@[i as int]); }
            }
            assert forall|p:Seq<Key>| #[trigger] self.positions@.contains_key(p) implies {
                let i=self.positions@[p];
                self.node_exists(i) && self.route(i)==p
                    && (p.len()>1 ==> self.positions@.contains_key(p.drop_last()))
            } by {
                if p == route {
                    assert(p.drop_last() =~= prefix);
                    before.position(at);
                    assert(self.route(r)==route);
                } else {
                    let i=before.positions@[p];
                    assert(before.node_exists(i) && before.route(i)==p);
                    assert(self.route(i)==before.route(i));
                }
            }
            assert forall|i:usize| self.node_exists(i) implies #[trigger] self.node_ok(i) by {
                let node = self.nodes@[i as int];
                if i != r {
                    assert(before.node_ok(i));
                } else {
                    assert(node.path@==route);
                }
                assert forall|edge:Key| #[trigger] node.children@.contains_key(edge)
                    == self.positions@.contains_key(node.path@.push(edge)) by {
                    let next = node.path@.push(edge);
                    if next == route {
                        split_last(node.path@,prefix,edge,key);
                        if i != r { before.position(i); before.position(at); }
                        assert(i==at);
                    }
                    if i == r {
                        assert(next.len()==route.len()+1);
                        if before.positions@.contains_key(next) {
                            assert(next.drop_last() =~= route);
                            assert(before.positions@.contains_key(next.drop_last()));
                            assert(false);
                        }
                    }
                }
                assert forall|edge:Key| node.children@.contains_key(edge) implies
                    #[trigger] node.children@[edge]==self.positions@[node.path@.push(edge)] && i<node.children@[edge] by {
                    let next=node.path@.push(edge);
                    if next==route {
                        split_last(node.path@,prefix,edge,key);
                        if i != r { before.position(i); before.position(at); }
                        assert(i==at);
                    }
                }
            }
        }
        r
    }

    fn set_leaf(&mut self, at: usize, value: T)
        requires old(self).valid(), old(self).node_exists(at)
        ensures final(self).valid(),
            forall|p:Seq<Key>| #[trigger] final(self).values(p)==
                if p==old(self).route(at) {Some(value)} else {old(self).values(p)}
    {
        proof { self.position(at); }
        let ghost before=*self;
        self.nodes[at].leaf = Some(value);
        proof {
            assert forall|i:usize| self.node_exists(i) implies
                self.route(i)==before.route(i) && #[trigger] self.node_ok(i) by {
                assert(before.node_ok(i));
                if i!=at { assert(self.nodes@[i as int]==before.nodes@[i as int]); }
            }
            assert forall|p:Seq<Key>| #[trigger] self.positions@.contains_key(p) implies {
                let i=self.positions@[p];
                self.node_exists(i) && self.route(i)==p
                    && (p.len()>1 ==> self.positions@.contains_key(p.drop_last()))
            } by {
                assert(self.route(self.positions@[p])==before.route(before.positions@[p]));
            }
        }
    }

    /// Change the leaf at one complete path.
    pub(super) fn insert(&mut self, root: usize, codes: &Vec<Key>, value: T)
        requires old(self).valid(), root < 3
        ensures final(self).valid(),
            forall|p:Seq<Key>| #[trigger] final(self).values(p)==
                if p==seq![root as u128]+codes@ {Some(value)} else {old(self).values(p)}
    {
        let mut at=self.root(root);
        for j in 0..codes.len()
            invariant self.valid(), self.node_exists(at),
                self.route(at)==seq![root as u128]+codes@.take(j as int),
                forall|p:Seq<Key>| #[trigger] self.values(p)==old(self).values(p)
        {
            let key=codes[j];
            let ghost next=self.route(at).push(key);
            at=match self.child(at,key) {
                Some(child)=>child,
                None=>self.add_child(at,key),
            };
            assert(next =~= seq![root as u128]+codes@.take(j+1));
        }
        assert(codes@.take(codes.len() as int) =~= codes@);
        self.set_leaf(at,value);
    }
}

}
