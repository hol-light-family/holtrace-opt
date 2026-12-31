mod emit;
mod relocate;
pub use write::{Error as WriteError,Rows};
pub(crate) use emit::*;
mod syntax;
mod write;
use crate::kernel::arena::*;
use crate::kernel::replay::*;
use holtrace_spec::hol::*;
use holtrace_spec::trace::{self, refine::*, sound::*, state::*, syntax::*};
use vstd::prelude::*;
verus! {

// save_term and save_type put an interned value straight into an operand row.
// A primitive instruction refers to those rows. Expansion supplies their syntax.
pub(crate) enum Event { Type(u32), Term(u32), Instruction(LineX) }
pub(crate) struct Journal { pub events: Vec<Event>, states: Ghost<Seq<St>>, theories: Ghost<Seq<Seq<Decl>>> }

impl Event {
    pub(super) open spec fn valid(&self, a: &Arena, s: St, t: St, ds: Seq<Decl>) -> bool {
        match *self {
            Self::Type(id) => id < a.tv@.len() && t == add_ty(s,a.tv@[id as int]) &&
                is_type(theory_of(ds),a.tv@[id as int]),
            Self::Term(id) => id < a.mv@.len() && t == add_tm(s,a.mv@[id as int]) &&
                fine(theory_of(ds),a.mv@[id as int]),
            Self::Instruction(l) => holtrace_spec::v1::write::writable(l.v()) && !(l is Claim) && trace::step(s,l.v()) == Some(t),
        }
    }
}

pub(crate) open spec fn syntax_in(x:St,s:St)->bool {
    &&& forall|i:int|0<=i<x.tys.len() ==> s.tys.contains(#[trigger] x.tys[i])
    &&& forall|i:int|0<=i<x.tms.len() ==> s.tms.contains(#[trigger] x.tms[i])
}

pub(crate) proof fn syntax_kept(x:St,s:St,t:St)
    requires syntax_in(x,s), s.tys.is_prefix_of(t.tys),s.tms.is_prefix_of(t.tms)
    ensures syntax_in(x,t)
{
    assert forall|i:int|0<=i<x.tys.len() implies t.tys.contains(#[trigger] x.tys[i]) by {
        let j=choose|j:int|0<=j<s.tys.len() && s.tys[j]==x.tys[i];assert(t.tys[j]==x.tys[i]);
    }
    assert forall|i:int|0<=i<x.tms.len() implies t.tms.contains(#[trigger] x.tms[i]) by {
        let j=choose|j:int|0<=j<s.tms.len() && s.tms[j]==x.tms[i];assert(t.tms[j]==x.tms[i]);
    }
}

pub(crate) proof fn state_prefix(s:St,l:trace::Line)
    requires trace::step(s,l) is Some
    ensures s.tys.is_prefix_of(trace::step(s,l)->Some_0.tys),s.tms.is_prefix_of(trace::step(s,l)->Some_0.tms),
        s.ths.is_prefix_of(trace::step(s,l)->Some_0.ths)
{
    assert(s.tys.is_prefix_of(s.tys));assert(s.tms.is_prefix_of(s.tms));
    match l {_=>{}}
}

impl Journal {
    pub(crate) closed spec fn ok(&self,a:&Arena,s:St,ds:Seq<Decl>)->bool {
        &&& self.states@.len() == self.events.len()+1 && self.states@[0] == init()
        &&& self.theories@.len() == self.states@.len() && self.theories@[0] == Seq::<Decl>::empty()
        &&& self.states@.last() == s && self.theories@.last() == ds
        &&& forall|i:int| 0<=i<self.states@.len() ==> (#[trigger] self.states@[i]).ths.is_prefix_of(s.ths)
        &&& forall|i:int| 0<=i<self.states@.len() ==> self.states@[i].tys.is_prefix_of(s.tys) && self.states@[i].tms.is_prefix_of(s.tms)
        &&& forall|i:int| 0<=i<self.events.len() ==> (#[trigger] self.events@[i]).valid(a,
            self.states@[i],self.states@[i+1],self.theories@[i])
        &&& forall|i:int| 0<=i<self.states@.len() ==> good(#[trigger] self.states@[i],self.theories@[i])
    }
    pub(super) fn new()->(r:Self) ensures forall|a:&Arena| #[trigger] r.ok(a,init(),seq![])
    {
        proof { initial_sound(); }
        let ghost states=seq![init()];
        let ghost theories=seq![Seq::<Decl>::empty()];
        Journal { events:Vec::new(), states:Ghost(states), theories:Ghost(theories) }
    }
    pub(super) proof fn extend(&self,b:&Arena,a:&Arena,s:St,ds:Seq<Decl>)
        requires self.ok(b,s,ds),a.ext(b)
        ensures self.ok(a,s,ds)
    {
        assert forall|i:int| 0<=i<self.events.len() implies (#[trigger] self.events@[i]).valid(a,
            self.states@[i],self.states@[i+1],self.theories@[i]) by {
            assert(self.events@[i].valid(b,self.states@[i],self.states@[i+1],self.theories@[i]));
            match self.events@[i] { _=>{} }
        }
    }
}

pub(crate) open spec fn recorded(j:Option<Journal>,a:&Arena,s:St,ds:Seq<Decl>)->bool {
    j matches Some(j) ==> j.ok(a,s,ds)
}
pub(super) broadcast proof fn extend(j:Option<Journal>,a:&Arena,b:&Arena,s:St,ds:Seq<Decl>)
    requires #[trigger] recorded(j,b,s,ds), #[trigger] a.ext(b)
    ensures recorded(j,a,s,ds)
{
    if let Some(j)=j { j.extend(b,a,s,ds); }
}

pub(super) fn append(j:&mut Option<Journal>, e:Event, Ghost(a):Ghost<Arena>,
    Ghost(s):Ghost<St>,Ghost(t):Ghost<St>,Ghost(ds):Ghost<Seq<Decl>>,Ghost(es):Ghost<Seq<Decl>>)
    requires recorded(*old(j),&a,s,ds), e.valid(&a,s,t,ds),good(t,es),s.ths.is_prefix_of(t.ths),s.tys.is_prefix_of(t.tys),s.tms.is_prefix_of(t.tms)
    ensures recorded(*final(j),&a,t,es),(*final(j) is Some) == (*old(j) is Some)
{
    if let Some(j)=j {
        let ghost old_j=*j;
        j.events.push(e);
        j.states=Ghost(j.states@.push(t)); j.theories=Ghost(j.theories@.push(es));
        assert forall|i:int| 0<=i<j.events.len() implies (#[trigger] j.events@[i]).valid(&a,
            j.states@[i],j.states@[i+1],j.theories@[i]) by {
            if i<old_j.events.len() { assert(old_j.events@[i].valid(&a,old_j.states@[i],old_j.states@[i+1],old_j.theories@[i])); }
        }
        assert forall|i:int| 0<=i<j.states@.len() implies (#[trigger] j.states@[i]).tys.is_prefix_of(t.tys) && j.states@[i].tms.is_prefix_of(t.tms) by {
            let u=j.states@[i];if i<old_j.states@.len() {
                assert(u.tys.is_prefix_of(s.tys) && u.tms.is_prefix_of(s.tms));
                assert(u.tys =~= t.tys.take(u.tys.len() as int));assert(u.tms =~= t.tms.take(u.tms.len() as int));
            }
        }
        assert forall|i:int| 0<=i<j.states@.len() implies (#[trigger] j.states@[i]).ths.is_prefix_of(t.ths) by {
            if i<old_j.states@.len() {
                let h=old_j.states@[i].ths;assert(h.is_prefix_of(s.ths));
                assert(h =~= t.ths.take(h.len() as int));
            }
        }
        assert forall|i:int| 0<=i<j.states@.len() implies good(#[trigger] j.states@[i],j.theories@[i])
            by { if i<old_j.states@.len() { assert(good(old_j.states@[i],old_j.theories@[i])); } }
    }
}



}
