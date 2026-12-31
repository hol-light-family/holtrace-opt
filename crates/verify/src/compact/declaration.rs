//! Primitive records for compact declarations use ordinary inference tables.
//! Saved operands pair a concrete syntax row with the corresponding compact
//! history entry. The theorem and definition numbers agree in both runs.
use super::kernel::*;
use crate::kernel::replay::*;
use holtrace_spec::compact::{self, machine::*, Record};
use holtrace_spec::trace::{self, state::*, syntax::*, hol_facts::*, sound::*};
use vstd::prelude::*;

verus! {

pub(crate) enum Declaration {
    TyVar(Vec<u8>), TyApp(Vec<u8>, Vec<SavedType>),
    Const(Vec<u8>, SavedType), Var(Vec<u8>, SavedType),
    Axiom(Saved), Def(Vec<u8>, Saved),
    TyDef(SavedType, Saved, u32, Vec<u8>, Vec<u8>, Vec<u8>, Vec<Vec<u8>>),
    TyDef2(u32), Name(Vec<u8>, u32),
}

impl Declaration {
    pub(crate) open spec fn valid(&self, target: St, source: St) -> bool {
        match self {
            Self::TyApp(_, xs) => forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs@[i]).in_states(target, source),
            Self::Const(_, y) | Self::Var(_, y) => y.in_states(target, source),
            Self::Axiom(t) | Self::Def(_, t) => t.in_states(target, source),
            Self::TyDef(y, t, ..) => y.in_states(target, source) && t.in_states(target, source),
            Self::Name(n, _) => n.len() > 0,
            _ => true,
        }
    }

    pub(crate) open spec fn source(&self) -> Record {
        match self {
            Self::TyVar(n) => Record::TyVar(n@),
            Self::TyApp(n, xs) => Record::TyApp(n@, xs@.map_values(|y:SavedType| y.compact@)),
            Self::Const(n, y) => Record::Const(n@, y.compact@),
            Self::Var(n, y) => Record::Var(n@, y.compact@),
            Self::Axiom(t) => Record::Axiom(t.compact@),
            Self::Def(n,t) => Record::Def(n@,t.compact@),
            Self::TyDef(y,t,h,n,a,b,vs) => Record::TyDef(y.compact@,t.compact@,*h as nat,n@,a@,b@,names_of(vs@)),
            Self::TyDef2(h) => Record::TyDef2(*h as nat),
            Self::Name(n,h) => Record::Name(n@,*h as nat),
        }
    }

    pub(crate) open spec fn target(&self) -> trace::Line {
        match self {
            Self::TyVar(n) => trace::Line::TyVar(n@),
            Self::TyApp(n, xs) => trace::Line::TyApp(n@, xs@.map_values(|y:SavedType| y.row as nat)),
            Self::Const(n, y) => trace::Line::Const(n@, y.row as nat),
            Self::Var(n, y) => trace::Line::Var(n@, y.row as nat),
            Self::Axiom(t) => trace::Line::Axiom(t.row as nat),
            Self::Def(n,t) => trace::Line::Def(n@,t.row as nat),
            Self::TyDef(y,t,h,n,a,b,vs) => trace::Line::TyDef(y.row as nat,t.row as nat,*h as nat,n@,a@,b@,names_of(vs@)),
            Self::TyDef2(h) => trace::Line::TyDef2(*h as nat),
            Self::Name(n,h) => trace::Line::Name(n@,*h as nat),
        }
    }

    fn instruction(self) -> (r: LineX)
        ensures r.v() == self.target(), !(r is Claim)
    {
        match self {
            Self::TyVar(n) => LineX::TyVar(n),
            Self::TyApp(n,xs) => {
                let mut out = Vec::new();
                for i in 0..xs.len()
                    invariant out@ == xs@.take(i as int).map_values(|x:SavedType| x.row)
                {
                    out.push(xs[i].row);
                    assert(out@ =~= xs@.take(i as int+1).map_values(|x:SavedType| x.row));
                }
                assert(xs@.take(xs.len() as int) =~= xs@);
                assert(nats(out@) =~= xs@.map_values(|x:SavedType| x.row as nat));
                LineX::TyApp(n,out)
            },
            Self::Var(n,y) => LineX::Var(n,y.row),
            Self::Const(n,y) => LineX::Const(n,y.row),
            Self::Axiom(t) => LineX::Axiom(t.row),
            Self::Def(n,t) => LineX::Def(n,t.row),
            Self::TyDef(y,t,h,n,a,b,vs) => LineX::TyDef(y.row,t.row,h,n,a,b,vs),
            Self::TyDef2(h) => LineX::TyDef2(h),
            Self::Name(n,h) => LineX::Name(n,h),
        }
    }


}

impl Kernel {
    pub(crate) fn declare(&mut self, d: Declaration) -> (ok: bool)
        requires old(self).wf(), d.valid(old(self).tab.st@, kernel(old(self).state())), printable_fields(d.target()), holtrace_spec::v1::write::writable(d.target()),
        ensures final(self).recording() == old(self).recording(),
            final(self).wf(), final(self).e.ar.ext(&old(self).e.ar),
            grows(theory_of(old(self).tab.decls@),theory_of(final(self).tab.decls@)),
            !ok ==> final(self).limited() || append(old(self).state(), d.source()) is None,
            ok ==> {
                &&& append(old(self).state(),d.source()) == Some(final(self).state())
                &&& final(self).state() == (State { history: final(self).state().history, ..old(self).state() })
                &&& final(self).tab.ths.len() == old(self).tab.ths.len() + (if d is Axiom || d is Def || d is TyDef || d is TyDef2 {1int} else {0int})
                &&& (d is TyVar || d is TyApp) ==> final(self).tab.st@.tys.last() == kernel(final(self).state()).tys.last() && final(self).tab.tys.len()>0 && kernel(final(self).state()).tys.len()==kernel(old(self).state()).tys.len()+1
                &&& (d is Const || d is Var) ==> final(self).tab.st@.tms.last() == kernel(final(self).state()).tms.last() && final(self).tab.tms.len()>0 && kernel(final(self).state()).tms.len()==kernel(old(self).state()).tms.len()+1
            },
    {
        let ghost start=self.state();
        let l=d.instruction();
        let accepted=self.tab.step(&mut self.e,&l);
        proof { super::expand::extend(self.journal,&self.e.ar,&old(self).e.ar,old(self).tab.st@,old(self).tab.decls@); }
        proof {
            if accepted { super::expand::state_prefix(old(self).tab.st@,l.v()); }
            self.extend_histories(&old(self).e.ar,old(self).tab.st@.ths);
        }
        if !accepted {
            proof { d.agrees(old(self).tab.st@,kernel(start),old(self).tab.st@); }
            return false;
        }
        proof {
            let ds = old(self).tab.decls@;
            let es = self.tab.decls@;
            if ds != es {
                assert(es.drop_last() =~= ds);
                legal_sane(ds);
                extend_ok(theory_of(ds),es.last());
            }
            d.agrees(old(self).tab.st@,kernel(start),self.tab.st@);
            append_replays(start,d.source());
        }
        self.model=Ghost(append(start,d.source())->Some_0);
        proof {
            d.extend_tables(old(self).tab.st@, self.tab.st@, kernel(start),
                kernel(self.state()), self.recording());
        }
        super::expand::append(&mut self.journal,super::expand::Event::Instruction(l),Ghost(self.e.ar),Ghost(old(self).tab.st@),self.tab.st,Ghost(old(self).tab.decls@),self.tab.decls);
        true
    }
}
}
