//! Preservation of the syntax and theorem tables by compact declarations.
use crate::compact::declaration::Declaration;
use crate::compact::expand::*;
use crate::compact::kernel::*;
use holtrace_spec::compact;
use holtrace_spec::trace::{self, state::St};
use vstd::prelude::*;

verus! {
impl Declaration {
    pub(crate) proof fn agrees(&self, concrete:St, source:St, result:St)
        requires same_declarations(concrete,source), self.valid(concrete,source),
        ensures (trace::step(concrete,self.target()) is Some) == (compact::step(source,self.source()) is Some),
            trace::step(concrete,self.target()) == Some(result) ==> (compact::step(source,self.source()) matches Some(k) && same_declarations(result,k)
            && result.ths.len() == concrete.ths.len() + (if self is Axiom || self is Def || self is TyDef || self is TyDef2 {1int} else {0int})
            && ((self is TyVar || self is TyApp) ==> k.tys.last() == result.tys.last() && k.tys.len()==source.tys.len()+1)
            && ((self is Var || self is Const) ==> k.tms.last() == result.tms.last() && k.tms.len()==source.tms.len()+1))
    {
        match self {
            Self::TyApp(n,xs) => {
                let a=xs@.map_values(|x:SavedType|x.row as nat);
                let b=xs@.map_values(|x:SavedType|x.compact@);
                assert forall|i:int| 0<=i<b.len() implies #[trigger] b[i] < source.tys.len() by {
                    let t=xs@[i];
                }
                assert forall|i: int| 0<=i<a.len() implies #[trigger] a[i] < concrete.tys.len() by {
                    let t=xs@[i];
                }
                assert(a.map_values(|i:nat|concrete.tys[i as int]) =~= b.map_values(|i:nat|source.tys[i as int])) by {
                    assert forall|i:int| 0<=i<a.len() implies concrete.tys[a[i] as int] == source.tys[b[i] as int] by { let t=xs@[i]; }
                }
            },
            _ => {},
        }
    }

    pub(crate) proof fn extend_tables(&self, old: St, new: St,
        source: St, target: St, recording: bool)
        requires same_declarations(old, source), self.valid(old, source),
            trace::step(old, self.target()) == Some(new),
            compact::step(source, self.source()) == Some(target),
            recording ==> syntax_in(old, source),
        ensures old.ths.is_prefix_of(new.ths),
            old.tys.is_prefix_of(new.tys), old.tms.is_prefix_of(new.tms),
            recording ==> syntax_in(new, target),
    {
        self.agrees(old, source, new);
        state_prefix(old, self.target());
        assert(old.ths.is_prefix_of(new.ths)) by { match self { _ => {} } }
        if recording {
            assert(source.tys.is_prefix_of(target.tys) && source.tms.is_prefix_of(target.tms))
                by { match self { _ => {} } }
            syntax_kept(old, source, target);
            assert forall|i:int| 0<=i<new.tys.len() implies target.tys.contains(#[trigger] new.tys[i]) by {
                if i < old.tys.len() { assert(old.tys[i] == new.tys[i]); }
                else { match self { _ => {} } assert(target.tys.last() == new.tys[i]); }
            }
            assert forall|i:int| 0<=i<new.tms.len() implies target.tms.contains(#[trigger] new.tms[i]) by {
                if i < old.tms.len() { assert(old.tms[i] == new.tms[i]); }
                else { match self { _ => {} } assert(target.tms.last() == new.tms[i]); }
            }
        }
    }
}
}
