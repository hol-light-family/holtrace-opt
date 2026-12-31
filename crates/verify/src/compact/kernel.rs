//! Relate compact primitive history to the ordinary kernel tables. An
//! abstract operand may add many syntax rows. One concrete row suffices
//! to pass its interned value to the ordinary inference implementation.
use crate::kernel::replay::*;
use crate::kernel::arena::Arena;
use super::goals;
use super::history::{self, History};
use super::expand::{self,Event,Journal};
use crate::kernel::rules::*;
use holtrace_spec::compact::{self, machine::*};
use holtrace_spec::conversion::encode::*;
use holtrace_spec::hol::*;
use holtrace_spec::trace::{self, completeness::*, refine::*, sound::*, state::*, syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) struct Kernel {
    pub(crate) e: Eng,
    pub(crate) tab: Tab,
    pub(crate) model: Ghost<State>,
    pub(crate) journal: Option<Journal>,
    pub(crate) recent: History,
    pub(crate) numbered: History,
}

/// An operand has the same term in the executable and specification tables.
#[derive(Clone, Copy)]
pub(crate) struct Saved { pub row: u32, pub compact: Ghost<nat> }

impl Saved {
    pub(crate) open spec fn in_states(self, concrete: St, abstract_st: St) -> bool {
        &&& self.row < concrete.tms.len()
        &&& self.compact@ < abstract_st.tms.len()
        &&& concrete.tms[self.row as int] == abstract_st.tms[self.compact@ as int]
    }
}

/// An operand has the same type in the executable and specification tables.
#[derive(Clone, Copy)]
pub(crate) struct SavedType { pub row: u32, pub compact: Ghost<nat> }

impl SavedType {
    pub(crate) open spec fn in_states(self, concrete: St, abstract_st: St) -> bool {
        &&& self.row < concrete.tys.len()
        &&& self.compact@ < abstract_st.tys.len()
        &&& concrete.tys[self.row as int] == abstract_st.tys[self.compact@ as int]
    }
}

pub(crate) open spec fn same_declarations(a: St, b: St) -> bool {
    a == (St { tys: a.tys, tms: a.tms, ..b })
}

pub(crate) enum Inference {
    Refl(Saved), Assume(Saved), Beta(Saved), Abs(Saved, u32),
    MkComb(u32, u32), Trans(u32, u32), EqMp(u32, u32), Deduct(u32, u32),
    Inst(u32, Vec<(Saved, Saved)>), InstType(u32, Vec<(SavedType, SavedType)>),
}

impl Inference {
    pub(crate) open spec fn operands(&self, concrete: St, source: St) -> bool {
        match self {
            Self::Refl(t) | Self::Assume(t) | Self::Beta(t) | Self::Abs(t, _) => t.in_states(concrete, source),
            Self::Inst(_, pairs) => forall|i: int| 0 <= i < pairs.len() ==> {
                let p = #[trigger] pairs@[i];
                p.0.in_states(concrete, source) && p.1.in_states(concrete, source)
            },
            Self::InstType(_, pairs) => forall|i: int| 0 <= i < pairs.len() ==> {
                let p = #[trigger] pairs@[i];
                p.0.in_states(concrete, source) && p.1.in_states(concrete, source)
            },
            _ => true,
        }
    }

    pub(crate) open spec fn operation(&self) -> compact::Proof {
        match self {
            Self::Refl(t) => compact::Proof::Refl(t.compact@),
            Self::Assume(t) => compact::Proof::Assume(t.compact@),
            Self::Beta(t) => compact::Proof::Beta(t.compact@),
            Self::MkComb(a, b) => compact::Proof::MkComb(*a as nat, *b as nat),
            Self::Trans(a, b) => compact::Proof::Trans(*a as nat, *b as nat),
            Self::EqMp(a, b) => compact::Proof::EqMp(*a as nat, *b as nat),
            Self::Deduct(a, b) => compact::Proof::Deduct(*a as nat, *b as nat),
            Self::Abs(t, h) => compact::Proof::Abs(t.compact@, *h as nat),
            Self::Inst(h, pairs) => compact::Proof::Inst(*h as nat,
                pairs@.map_values(|p:(Saved,Saved)| (p.0.compact@, p.1.compact@))),
            Self::InstType(h, pairs) => compact::Proof::InstType(*h as nat,
                pairs@.map_values(|p:(SavedType,SavedType)| (p.0.compact@, p.1.compact@))),
        }
    }

    spec fn ordinary(&self) -> trace::Line {
        match self {
            Self::Refl(t) => trace::Line::Refl(t.row as nat),
            Self::Assume(t) => trace::Line::Assume(t.row as nat),
            Self::Beta(t) => trace::Line::Beta(t.row as nat),
            Self::MkComb(a, b) => trace::Line::MkComb(*a as nat, *b as nat),
            Self::Trans(a, b) => trace::Line::Trans(*a as nat, *b as nat),
            Self::EqMp(a, b) => trace::Line::EqMp(*a as nat, *b as nat),
            Self::Deduct(a, b) => trace::Line::Deduct(*a as nat, *b as nat),
            Self::Abs(t, h) => trace::Line::AbsR(t.row as nat, *h as nat),
            Self::Inst(h, pairs) => trace::Line::Inst(*h as nat,
                pairs@.map_values(|p:(Saved,Saved)| (p.0.row as nat, p.1.row as nat))),
            Self::InstType(h, pairs) => trace::Line::InstType(*h as nat,
                pairs@.map_values(|p:(SavedType,SavedType)| (p.0.row as nat, p.1.row as nat))),
        }
    }

    fn instruction(&self) -> (l: LineX)
        ensures l.v() == self.ordinary(), !(l is Axiom || l is Def || l is TyDef)
    {
        match self {
            Self::Refl(t) => LineX::Refl(t.row),
            Self::Assume(t) => LineX::Assume(t.row),
            Self::Beta(t) => LineX::Beta(t.row),
            Self::MkComb(a, b) => LineX::MkComb(*a, *b),
            Self::Trans(a, b) => LineX::Trans(*a, *b),
            Self::EqMp(a, b) => LineX::EqMp(*a, *b),
            Self::Deduct(a, b) => LineX::Deduct(*a, *b),
            Self::Abs(t, h) => LineX::AbsR(t.row, *h),
            Self::Inst(h, pairs) => {
                let mut rows = Vec::new();
                for i in 0..pairs.len()
                    invariant rows@ == pairs@.take(i as int).map_values(|p:(Saved,Saved)| (p.0.row, p.1.row))
                {
                    rows.push((pairs[i].0.row, pairs[i].1.row));
                    assert(rows@ =~= pairs@.take(i as int+1).map_values(|p:(Saved,Saved)| (p.0.row, p.1.row)));
                }
                assert(pairs@.take(pairs.len() as int) =~= pairs@);
                assert(nat2(rows@) =~= pairs@.map_values(|p:(Saved,Saved)| (p.0.row as nat, p.1.row as nat)));
                LineX::Inst(*h, rows)
            },
            Self::InstType(h, pairs) => {
                let mut rows = Vec::new();
                for i in 0..pairs.len()
                    invariant rows@ == pairs@.take(i as int).map_values(|p:(SavedType,SavedType)| (p.0.row, p.1.row))
                {
                    rows.push((pairs[i].0.row, pairs[i].1.row));
                    assert(rows@ =~= pairs@.take(i as int+1).map_values(|p:(SavedType,SavedType)| (p.0.row, p.1.row)));
                }
                assert(pairs@.take(pairs.len() as int) =~= pairs@);
                assert(nat2(rows@) =~= pairs@.map_values(|p:(SavedType,SavedType)| (p.0.row as nat, p.1.row as nat)));
                LineX::InstType(*h, rows)
            },
        }
    }

    proof fn result(&self, concrete: St, source: St, r: Thm)
        requires self.operands(concrete, source), same_declarations(concrete, source)
        ensures trace::inference_result(concrete, self.ordinary(), r)
            == trace::inference_result(source, compact::rule(self.operation()), r)
    {
        if let Self::Inst(_, pairs) = self {
            let cs = self.ordinary()->Inst_1;
            let ss = compact::rule(self.operation())->Inst_1;
            assert forall|i: int| 0 <= i < ss.len() implies
                (#[trigger] ss[i]).0 < source.tms.len() && ss[i].1 < source.tms.len() by {
                let p = pairs@[i];
            }
            assert forall|i: int| 0 <= i < cs.len() implies
                (#[trigger] cs[i]).0 < concrete.tms.len() && cs[i].1 < concrete.tms.len() by {
                let p = pairs@[i];
            }
            assert(cs.map_values(|p:(nat,nat)| (concrete.tms[p.1 as int],concrete.tms[p.0 as int]))
                =~= ss.map_values(|p:(nat,nat)| (source.tms[p.1 as int],source.tms[p.0 as int]))) by {
                assert forall|i: int| 0 <= i < cs.len() implies
                    (concrete.tms[cs[i].1 as int],concrete.tms[cs[i].0 as int])
                    == (source.tms[ss[i].1 as int],source.tms[ss[i].0 as int]) by {
                    let p = pairs@[i];
                }
            }
        }
        if let Self::InstType(_, pairs) = self {
            let cs = self.ordinary()->InstType_1;
            let ss = compact::rule(self.operation())->InstType_1;
            assert forall|i: int| 0 <= i < ss.len() implies
                (#[trigger] ss[i]).0 < source.tys.len() && ss[i].1 < source.tys.len() &&
                (source.tys[ss[i].0 as int] is Var) == (concrete.tys[cs[i].0 as int] is Var) by {
                let p = pairs@[i];
            }
            assert forall|i: int| 0 <= i < cs.len() implies
                (#[trigger] cs[i]).0 < concrete.tys.len() && cs[i].1 < concrete.tys.len() &&
                (concrete.tys[cs[i].0 as int] is Var) == (source.tys[ss[i].0 as int] is Var) by {
                let p = pairs@[i];
            }
            assert(cs.map_values(|p:(nat,nat)| (concrete.tys[p.1 as int],concrete.tys[p.0 as int]->Var_0))
                =~= ss.map_values(|p:(nat,nat)| (source.tys[p.1 as int],source.tys[p.0 as int]->Var_0))) by {
                assert forall|i: int| 0 <= i < cs.len() implies
                    (concrete.tys[cs[i].1 as int],concrete.tys[cs[i].0 as int]->Var_0)
                    == (source.tys[ss[i].1 as int],source.tys[ss[i].0 as int]->Var_0) by {
                    let p = pairs@[i];
                }
            }
        }
    }
}

impl Kernel {
    pub(crate) open spec fn recording(&self) -> bool { self.journal is Some }
    pub(crate) open spec fn state(&self) -> State { self.model@ }
    /// A kernel arena, memoization counter, or ordinary row index is full.
    pub(crate) open spec fn limited(&self) -> bool {
        self.e.exhausted() || self.tab.ths.len() > u32::MAX
            || self.tab.tys.len() > u32::MAX || self.tab.tms.len() > u32::MAX
    }

    pub(crate) fn capacity(&self)->(r:Option<crate::Capacity>)
        requires self.e.wf()
        ensures r is Some <==> self.limited(), r matches Some(c) ==> c.reached()
    {
        use crate::{Capacity::CompactReferences, CapacityTable::*};
        if let Some(c)=self.e.capacity() {return Some(c);}
        let cap=u32::MAX as usize;
        if self.tab.ths.len()>cap {Some(CompactReferences(Inferences,self.tab.ths.len()))}
        else if self.tab.tys.len()>cap {Some(CompactReferences(Types,self.tab.tys.len()))}
        else if self.tab.tms.len()>cap {Some(CompactReferences(Terms,self.tab.tms.len()))}
        else {None}
    }

    pub(crate) open spec fn histories(&self, a: &Arena, ths: Seq<Thm>) -> bool {
        &&& self.recent.width() matches Some(w) && w == self.state().size
        &&& self.numbered.width() is None
        &&& self.recent.entries().len() <= self.state().size
        &&& self.recent.represents(a, ths, self.state().recent)
        &&& self.numbered.represents(a, ths, self.state().thms)
    }

    pub(crate) proof fn extend_histories(&self, a: &Arena, ths: Seq<Thm>)
        requires self.histories(a, ths), self.e.ar.ext(a), ths.is_prefix_of(self.tab.st@.ths)
        ensures self.histories(&self.e.ar, self.tab.st@.ths)
    {
        assert(a.mv@.is_prefix_of(self.e.ar.mv@));
        history::proof::extend(self.recent.entries(),a.mv@,self.e.ar.mv@,ths,self.tab.st@.ths);
        history::proof::extend(self.numbered.entries(),a.mv@,self.e.ar.mv@,ths,self.tab.st@.ths);
    }

    pub(super) proof fn theorem_statements(&self)
        requires self.tab.tables(&self.e.ar)
        ensures goals::statements(&self.e.ar,&self.tab.ths)==self.tab.st@.ths, goals::valid_thms(&self.e.ar,&self.tab.ths)
    {
        assert(goals::statements(&self.e.ar,&self.tab.ths) =~= self.tab.st@.ths);
    }

    pub(crate) fn number(&mut self, h: u32)
        requires old(self).wf(), h < old(self).tab.ths.len()
        ensures final(self).wf(), final(self).e == old(self).e, final(self).tab == old(self).tab,
            final(self).recording() == old(self).recording(),
            final(self).state() == number_thm(old(self).state(),h as nat)
    {
        proof { self.theorem_statements(); }
        self.numbered.record(&self.e.ar,&self.tab.ths,h);
        self.model = Ghost(number_thm(self.state(),h as nat));
    }

    pub(crate) fn note(&mut self, h: u32)
        requires old(self).wf(), h < old(self).tab.ths.len()
        ensures final(self).wf(), final(self).e == old(self).e, final(self).tab == old(self).tab,
            final(self).recording() == old(self).recording(),
            final(self).state() == note(old(self).state(),h as nat)
    {
        proof { self.theorem_statements(); }
        self.recent.record(&self.e.ar,&self.tab.ths,h);
        self.model = Ghost(note(self.state(),h as nat));
    }

    pub(crate) open spec fn wf(&self) -> bool {
        &&& (self.recording() ==> expand::syntax_in(self.tab.st@,kernel(self.state())))
        &&& self.e.ar.wire@
        &&& self.e.ar.shapes_view() is Some
        &&& self.e.wf()
        &&& self.tab.tables(&self.e.ar)
        &&& self.tab.sound()
        &&& expand::recorded(self.journal,&self.e.ar,self.tab.st@,self.tab.decls@)
        &&& same_declarations(kernel(self.state()), self.tab.st@)
        &&& self.histories(&self.e.ar,self.tab.st@.ths)
    }

    pub(crate) proof fn tables_ext(&self,b:&Arena)
        requires self.e.ar.ext(b),self.tab.tables(b),expand::recorded(self.journal,b,self.tab.st@,self.tab.decls@),
            self.histories(b,self.tab.st@.ths)
        ensures self.tab.tables(&self.e.ar),expand::recorded(self.journal,&self.e.ar,self.tab.st@,self.tab.decls@),
            self.histories(&self.e.ar,self.tab.st@.ths)
    {
        self.tab.tables_ext(&self.e.ar,b);
        self.extend_histories(b,self.tab.st@.ths);
        expand::extend(self.journal,&self.e.ar,b,self.tab.st@,self.tab.decls@);
    }

    pub(crate) fn new(size: u32) -> (r: Option<Self>)
        ensures r matches Some(k) && k.wf() && k.state() == initial(size as nat) && k.tab.st@ == init() && k.tab.decls@ == seq![] && !k.recording()
    {
        let mut e = Eng::with_names(Ghost(true))?;
        e.ar.enable_form_hashes();
        let tab = Tab::new(&mut e)?;
        let out = Kernel {
            e, tab, model: Ghost(initial(size as nat)), journal:None,
            recent:History::new(Some(size)), numbered:History::new(None),
        };
        assert(out.recent.theorems() =~= seq![]);
        assert(out.numbered.theorems() =~= seq![]);
        Some(out)
    }

    proof fn saved_syntax(&self,o:&Kernel,term:Tm,ty:Option<Ty>)
        requires o.wf(), self.recording()==o.recording(),saved(o.state(),self.state()),
            match ty {
                Some(y)=>self.tab.st@==add_ty(o.tab.st@,y) && kernel(self.state()).tys.contains(y),
                None=>self.tab.st@==add_tm(o.tab.st@,term) && kernel(self.state()).tms.contains(term),
            }
        ensures self.recording() ==> expand::syntax_in(self.tab.st@,kernel(self.state()))
    {
        if self.recording() {
            expand::syntax_kept(o.tab.st@,kernel(o.state()),kernel(self.state()));
            let t=self.tab.st@;let u=kernel(self.state());
            assert forall|i:int|0<=i<t.tys.len() implies u.tys.contains(#[trigger] t.tys[i]) by {
                if i<o.tab.st@.tys.len(){assert(t.tys[i]==o.tab.st@.tys[i]);}
            }
            assert forall|i:int|0<=i<t.tms.len() implies u.tms.contains(#[trigger] t.tms[i]) by {
                if i<o.tab.st@.tms.len(){assert(t.tms[i]==o.tab.st@.tms[i]);}
            }
        }
    }

    pub(crate) fn save_term(&mut self, id: u32) -> (r: Option<Saved>)
        requires old(self).wf(), id < old(self).e.ar.mv@.len(),
            fine(theory_of(old(self).tab.decls@), old(self).e.ar.mv@[id as int]),
        ensures final(self).recording() == old(self).recording(),
            final(self).wf(), final(self).e == old(self).e,
            final(self).tab.decls@ == old(self).tab.decls@,
            r is None ==> final(self).limited(),
            r matches Some(o) ==> {
                &&& final(self).tab.st@.tys == old(self).tab.st@.tys
                &&& save_term(old(self).state(), old(self).e.ar.mv@[id as int]) == Some((final(self).state(), o.compact@))
                &&& saved(old(self).state(), final(self).state())
                &&& final(self).tab.ths.len() == old(self).tab.ths.len()
                &&& o.in_states(final(self).tab.st@, kernel(final(self).state()))
                &&& final(self).tab.st@.tms[o.row as int] == final(self).e.ar.mv@[id as int]
                &&& old(self).tab.st@.tms.is_prefix_of(final(self).tab.st@.tms)
            },
    {
        let index = self.tab.tms.len();
        if index > u32::MAX as usize { return None; }
        let ghost value = self.e.ar.mv@[id as int];
        let ghost before = self.tab.st@;
        proof {
            save_term_total(self.state(), value, theory_of(self.tab.decls@));
            good_tm(before, self.tab.decls@, value);
        }
        let ghost (next, pos) = save_term(self.state(), value)->Some_0;
        self.tab.tms.push(id);
        self.tab.st = Ghost(add_tm(before, value));
        self.model = Ghost(next);
        proof {
            assert(is_tms(self.tab.tms@, &self.e.ar, self.tab.st@.tms)) by {
                assert forall|i:int| 0 <= i < self.tab.tms@.len() implies
                    (#[trigger] self.tab.tms@[i]) < self.e.ar.mv@.len() &&
                        self.e.ar.mv@[self.tab.tms@[i] as int] == self.tab.st@.tms[i] by {
                    if i < index { assert(self.tab.tms@[i] == old(self).tab.tms@[i]); }
                }
            }
            assert(before.tms =~= self.tab.st@.tms.take(index as int));
        }
        proof {self.saved_syntax(old(self),value,None);}
        expand::append(&mut self.journal,Event::Term(id),Ghost(self.e.ar),Ghost(before),self.tab.st,self.tab.decls,self.tab.decls);
        Some(Saved { row: index as u32, compact: Ghost(pos) })
    }
    pub(crate) fn save_type(&mut self, id: u32) -> (r: Option<SavedType>)
        requires old(self).wf(), id < old(self).e.ar.tv@.len(),
            is_type(theory_of(old(self).tab.decls@), old(self).e.ar.tv@[id as int]),
        ensures final(self).recording() == old(self).recording(),
            final(self).wf(), final(self).e == old(self).e,
            final(self).tab.decls@ == old(self).tab.decls@,
            r is None ==> final(self).limited(),
            r matches Some(o) ==> {
                &&& save_type(old(self).state(), old(self).e.ar.tv@[id as int]) == Some((final(self).state(), o.compact@))
                &&& saved(old(self).state(), final(self).state())
                &&& final(self).tab.ths.len() == old(self).tab.ths.len()
                &&& o.in_states(final(self).tab.st@, kernel(final(self).state()))
                &&& final(self).tab.st@.tys[o.row as int] == final(self).e.ar.tv@[id as int]
                &&& old(self).tab.st@.tys.is_prefix_of(final(self).tab.st@.tys)
            },
    {
        let index = self.tab.tys.len();
        if index > u32::MAX as usize { return None; }
        let ghost value = self.e.ar.tv@[id as int];
        let ghost before = self.tab.st@;
        proof {
            save_type_total(self.state(), value, theory_of(self.tab.decls@));
            good_ty(before, self.tab.decls@, value);
        }
        let ghost (next, pos) = save_type(self.state(), value)->Some_0;
        self.tab.tys.push(id);
        self.tab.st = Ghost(add_ty(before, value));
        self.model = Ghost(next);
        proof {
            assert(is_tys(self.tab.tys@, &self.e.ar, self.tab.st@.tys)) by {
                assert forall|i:int| 0 <= i < self.tab.tys@.len() implies
                    (#[trigger] self.tab.tys@[i]) < self.e.ar.tv@.len() &&
                        self.e.ar.tv@[self.tab.tys@[i] as int] == self.tab.st@.tys[i] by {
                    if i < index { assert(self.tab.tys@[i] == old(self).tab.tys@[i]); }
                }
            }
            assert(before.tys =~= self.tab.st@.tys.take(index as int));
        }
        proof {self.saved_syntax(old(self),arbitrary(),Some(value));}
        expand::append(&mut self.journal,Event::Type(id),Ghost(self.e.ar),Ghost(before),self.tab.st,self.tab.decls,self.tab.decls);
        Some(SavedType { row: index as u32, compact: Ghost(pos) })
    }
    pub(crate) fn infer(&mut self, rule: Inference) -> (r: Option<u32>)
        requires old(self).wf(), rule.operands(old(self).tab.st@, kernel(old(self).state())),
        ensures final(self).recording() == old(self).recording(),
            final(self).wf(), final(self).e.ar.ext(&old(self).e.ar),
            final(self).tab.decls@ == old(self).tab.decls@,
            r is None ==> final(self).limited() || infer(old(self).state(), rule.operation()) is None,
            r matches Some(i) ==> {
                &&& infer(old(self).state(), rule.operation()) == Some((final(self).state(), i as nat))
                &&& i < final(self).tab.ths.len()
                &&& final(self).tab.ths.len() == old(self).tab.ths.len()+1
                &&& final(self).state() == (State { history: final(self).state().history, ..old(self).state() })
            },
    {
        let n = self.tab.ths.len();
        if n > u32::MAX as usize { return None; }
        let ghost before = self.tab.st@;
        let src = rule.instruction();
        let accepted = self.tab.step(&mut self.e, &src);
        proof { expand::extend(self.journal,&self.e.ar,&old(self).e.ar,before,old(self).tab.decls@); }
        proof {
            if accepted { expand::state_prefix(before,src.v()); }
            self.extend_histories(&old(self).e.ar,before.ths);
        }
        if !accepted {
            proof {
                let source = kernel(self.state());
                if !self.limited() && infer(self.state(), rule.operation()) is Some {
                    let result = compact::step(source, compact::Record::Prove(rule.operation()))->Some_0.ths.last();
                    assert(trace::inference_result(source, compact::rule(rule.operation()), result)) by {
                        match rule { _ => {} }
                    }
                    rule.result(before, source, result);
                    assert(exists|t: Thm| #[trigger] trace::inference_result(before, src.v(), t));
                    assert(trace::step(before, src.v()) is Some) by { match rule { _ => {} } }
                }
            }
            return None;
        }
        let ghost th = self.tab.st@.ths.last();
        proof {
            assert(trace::inference_result(before, rule.ordinary(), th)) by { match rule { _ => {} } }
            rule.result(before, kernel(self.state()), th);
            infer_result(self.state(), rule.operation(), th);
        }
        self.model = Ghost(infer(self.state(), rule.operation())->Some_0.0);
        proof { expand::state_prefix(before,src.v()); assert(holtrace_spec::v1::write::writable(src.v())) by {match rule {_=>{}}} }
        expand::append(&mut self.journal,Event::Instruction(src),Ghost(self.e.ar),Ghost(before),self.tab.st,Ghost(old(self).tab.decls@),self.tab.decls);
        Some(n as u32)
    }

}
}
