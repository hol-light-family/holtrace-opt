//! Enter rule patterns and find the most specific fitting rule.
use super::*;
mod search;
use super::path::*;
use super::trie::{Key,Trie};
use super::trie_proof as proof;
use crate::compact::goals::{self, Goal, Side};
use crate::kernel::arena::*;
use holtrace_spec::compact::{goals as goal, lemma::{self,net}, machine::{Entry,State}};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub(crate) struct Rule { pub(crate) op:u8, pub(crate) count:u32, pub(crate) lemma:u32 }

#[derive(Clone,Copy)]
struct Leaf { rule:Rule, term:u32 }

ghost struct Registered { side:Side, path:Seq<Token>, leaf:Leaf }

impl Registered {
    spec fn key(self) -> Seq<Key> { seq![root_number(self.side) as Key]+codes(self.path) }

    spec fn value(self,a:&Arena) -> Entry {
        Entry { op:self.leaf.rule.op, count:self.leaf.rule.count as nat, lemma:self.leaf.rule.lemma as nat,
            side:self.side.value(), pattern:a.mv@[self.leaf.term as int] }
    }

    spec fn valid(self,a:&Arena) -> bool {
        &&& self.leaf.term < a.mv@.len()
        &&& valid_tokens(a,self.path)
        &&& tokens(a,self.path) == net::path(nameless(a.mv@[self.leaf.term as int]))
    }
}

pub(crate) struct Rules {
    trie:Trie<Leaf>,
    records:Ghost<Seq<Registered>>,
}

spec fn root_number(side:Side) -> usize {
    match side { Side::Left=>0, Side::Right=>1, Side::Statement=>2 }
}

fn root_id(side:Side) -> (r:usize)
    ensures r==root_number(side), r<3
{ match side { Side::Left=>0, Side::Right=>1, Side::Statement=>2 } }

proof fn same_key(a:&Arena,x:Registered,y:Registered)
    requires a.wf(),x.valid(a),y.valid(a)
    ensures (x.key()==y.key()) <==> !proof::different_keys(x.value(a),y.value(a))
{
    let xkey=x.key();
    let ykey=y.key();
    let px=tokens(a,x.path);
    let py=tokens(a,y.path);
    assert(px==proof::pattern(x.value(a)) && py==proof::pattern(y.value(a)));
    path_keys(a,x.path,y.path);
    if xkey==ykey {
        assert(xkey.skip(1) =~= codes(x.path));
        assert(ykey.skip(1) =~= codes(y.path));
        assert(px==py);
        assert(xkey[0]==root_number(x.side) as Key);
        assert(ykey[0]==root_number(y.side) as Key);
        assert(xkey[0]==ykey[0]);
        assert(root_number(x.side)==root_number(y.side));
        assert(x.side.value()==y.side.value());
    }
    if !proof::different_keys(x.value(a),y.value(a)) {
        assert(px==py && x.side.value()==y.side.value());
        assert(root_number(x.side)==root_number(y.side));
        assert(xkey==ykey);
    }
}

spec fn values(a:&Arena,rs:Seq<Registered>) -> Seq<Entry> {
    rs.map_values(|e:Registered|e.value(a))
}

proof fn registered_view(a:&Arena,rs:Seq<Registered>,e:Registered)
    requires a.wf(),e.valid(a),
        forall|i:int| 0<=i<rs.len() ==> (#[trigger] rs[i]).valid(a)
    ensures values(a,rs.filter(|r:Registered|r.key()!=e.key()).push(e))
        == net::register(values(a,rs),e.value(a))
    decreases rs.len()
{
    let keep=|r:Registered|r.key()!=e.key();
    let ev=e.value(a);
    let want=|r:Entry|r.side!=ev.side || net::path(nameless(r.pattern))!=net::path(nameless(ev.pattern));
    assert(values(a,rs.filter(keep).push(e)) =~= values(a,rs.filter(keep)).push(ev));
    if rs.len()>0 {
        let rest=rs.drop_last();
        let last=rs.last();
        assert(last==rs[rs.len()-1]);
        assert(last.valid(a));
        same_key(a,last,e);
        assert forall|i:int| 0<=i<rest.len() implies (#[trigger] rest[i]).valid(a) by {
            assert(rest[i]==rs[i]);
        }
        registered_view(a,rest,e);
        assert(values(a,rest.filter(keep).push(e)) =~= values(a,rest.filter(keep)).push(ev));
        assert(values(a,rest.filter(keep)) =~= values(a,rs.drop_last()).filter(want)) by {
            assert(values(a,rest.filter(keep)).push(ev).drop_last() =~= values(a,rest.filter(keep)));
            assert(values(a,rest).filter(want).push(ev).drop_last() =~= values(a,rest).filter(want));
        }
        assert(rs==rest.push(last));
        rest.lemma_filter_push(last,keep);
        assert(values(a,rs) =~= values(a,rest).push(last.value(a)));
        values(a,rest).lemma_filter_push(last.value(a),want);
        if keep(last) {
            assert(values(a,rs.filter(keep)) =~= values(a,rest.filter(keep)).push(last.value(a)));
        }
    } else {
        reveal(Seq::filter);
        assert(values(a,rs.filter(keep)) =~= Seq::<Entry>::empty());
    }
}
fn side(a:&Arena,c:u32,g:Goal)->(r:Option<(Side,u32)>)
    requires a.wf(),c<a.mv@.len(),g.valid(a)
    ensures match r {
        Some((s,t))=>t<a.mv@.len() && forall|st:State,op:u8,n:nat,h:nat|
            #[trigger] lemma::entry(st,op,n,h,a.mv@[c as int],g.value(a))==(State{
                rules:net::register(st.rules,Entry{op,count:n,lemma:h,side:s.value(),pattern:a.mv@[t as int]}),..st}),
        None=>forall|st:State,op:u8,n:nat,h:nat| #[trigger] lemma::entry(st,op,n,h,a.mv@[c as int],g.value(a))==st,
    }
{
    match (g,a.dest_eq(c)) {
        (Goal::Whole(_)|Goal::Left(_),Some((l,_,_)))=>Some((Side::Left,l)),
        (Goal::Right(_),Some((_,r,_)))=>Some((Side::Right,r)),
        (Goal::Whole(_),None)=>Some((Side::Statement,c)),
        _=>None,
    }
}

impl Rules {
    pub(crate) closed spec fn view(&self,a:&Arena) -> Seq<Entry> { values(a,self.records@) }

    pub(crate) closed spec fn valid(&self,a:&Arena) -> bool {
        &&& self.trie.valid()
        &&& proof::unique_keys(self.view(a))
        &&& forall|i:int| 0<=i<self.records@.len() ==> {
            let e=#[trigger] self.records@[i];
            e.valid(a) && self.trie.values(e.key())==Some(e.leaf)
        }
        &&& forall|key:Seq<Key>| {
            let found=#[trigger] self.trie.values(key);
            found is Some ==> exists|i:int| 0<=i<self.records@.len()
                && (#[trigger] self.records@[i]).key()==key && self.records@[i].leaf==found->Some_0
        }
    }

    pub(crate) fn new() -> (r:Self)
        ensures forall|a:&Arena| #[trigger] r.valid(a) && r.view(a)==seq![]
    {
        let r=Self {trie:Trie::new(),records:Ghost(Seq::empty())};
        assert forall|a:&Arena| #[trigger] r.valid(a) && r.view(a)==seq![] by {
            assert(r.view(a) =~= Seq::<Entry>::empty());
        }
        r
    }

    pub(crate) proof fn extend(&self,a:&Arena,b:&Arena)
        requires self.valid(a),b.ext(a)
        ensures self.valid(b),self.view(b)==self.view(a)
    {
        assert forall|i:int| 0<=i<self.records@.len() implies (#[trigger] self.records@[i]).valid(b) by {
            let e=self.records@[i];
            assert(e.valid(a));
            assert(tokens(a,e.path) =~= tokens(b,e.path)) by {
                assert forall|j:int| 0<=j<e.path.len() implies (#[trigger] e.path[j]).value(a)==e.path[j].value(b) by {
                    assert(e.path[j].valid(a));
                    match e.path[j] { _ => {} }
                }
            }
        }
        assert(self.view(b) =~= self.view(a));
    }

    pub(crate) fn enter(&mut self,a:&Arena,rule:Rule,c:u32,g:Goal)
        requires a.wf(),old(self).valid(a),c<a.mv@.len(),g.valid(a)
        ensures final(self).valid(a),forall|s:State| s.rules==old(self).view(a)
            ==> #[trigger] lemma::entry(s,rule.op,rule.count as nat,rule.lemma as nat,a.mv@[c as int],g.value(a))==(State{
                rules:final(self).view(a),..s})
    {
        let (side,t)=match side(a,c,g){Some(x)=>x,None=>return};
        let path=path(a,t);
        let keys=encode_path(&path);
        let root=root_id(side);
        let leaf=Leaf { term:t, rule };
        let ghost e=Registered { side, path:path@, leaf };
        let ghost before=self.records@;
        assert(e.valid(a));
        self.trie.insert(root,&keys,leaf);
        let ghost keep=|r:Registered| r.key()!=e.key();
        let ghost kept=before.filter(keep);
        self.records=Ghost(kept.push(e));
        proof {
            registered_view(a,before,e);
            assert(self.view(a)==net::register(old(self).view(a),e.value(a)));
            proof::register_keeps_unique_keys(old(self).view(a),e.value(a));
            assert forall|i:int| 0<=i<self.records@.len() implies {
                let r=#[trigger] self.records@[i];
                r.valid(a) && self.trie.values(r.key())==Some(r.leaf)
            } by {
                if i<kept.len() {
                    let r=kept[i];
                    assert(kept.contains(r));
                    before.lemma_filter_contains_rev(keep,r);
                    let j=choose|j:int| 0<=j<before.len() && before[j]==r;
                    assert(before[j].valid(a));
                    assert(old(self).trie.values(before[j].key())==Some(r.leaf));
                }
            }
            assert forall|key:Seq<Key>| (#[trigger] self.trie.values(key)) is Some implies
                exists|i:int| 0<=i<self.records@.len()
                    && (#[trigger] self.records@[i]).key()==key && self.records@[i].leaf==self.trie.values(key)->Some_0 by {
                let got=self.trie.values(key)->Some_0;
                if key == e.key() {
                    assert(self.records@[kept.len() as int]==e);
                } else {
                    assert(old(self).trie.values(key)==Some(got));
                    let j=choose|j:int| 0<=j<before.len() && before[j].key()==key && before[j].leaf==got;
                    before.lemma_filter_contains(keep,j);
                    let i=choose|i:int| 0<=i<kept.len() && kept[i]==before[j];
                    assert(self.records@[i]==before[j]);
                }
            }
        }
    }

    pub(crate) fn select(&self,a:&Arena,g:Goal)->(r:Option<Rule>)
        requires a.wf(),self.valid(a),g.valid(a)
        ensures ({
            let key=goal::key(goal::exact(g.value(a)));
            let found=match key{Some((s,t,_))=>net::select(self.view(a),s,t),None=>None};
            match (r,found) {(Some(x),Some(e))=>x.op==e.op && x.count==e.count && x.lemma==e.lemma,
                (None,None)=>true,_=>false}
        })
    {
        let exact=g.exact(a);
        match goals::key(a,exact) {
            Some((side,term,_)) => {
                let out=self.find(a,side,term);
                match out { Some(entry)=>Some(entry.rule), None=>None }
            },
            None=>None,
        }
    }
}

}
