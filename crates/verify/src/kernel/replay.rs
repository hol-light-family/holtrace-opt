//! Replay tables and their ghost HOL declarations. Each accepted line preserves
//! provability and records the state specified for that line.
use crate::kernel::arena::*;
use crate::kernel::defs::*;
use crate::kernel::inst::*;
use crate::kernel::memo::*;
use crate::kernel::ops::*;
use crate::kernel::rules::*;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::refine::*;
use holtrace_spec::trace::hol_facts::*;
use holtrace_spec::trace::sound::*;
use holtrace_spec::trace::state::*;
use holtrace_spec::trace::*;
use crate::kernel::subst::clone_bytes;
use vstd::prelude::*;
verus! {

/// A line of a trace, as the program stores it.
pub enum LineX {
    TyVar(Vec<u8>), TyApp(Vec<u8>, Vec<u32>), Const(Vec<u8>, u32), Var(Vec<u8>, u32), Comb(u32, u32, u32), Abs(u32, u32, u32),
    Refl(u32), Assume(u32), Beta(u32), Axiom(u32), MkComb(u32, u32), Trans(u32, u32), EqMp(u32, u32), Deduct(u32, u32), AbsR(u32, u32),
    Inst(u32, Vec<(u32, u32)>), InstType(u32, Vec<(u32, u32)>), Def(Vec<u8>, u32),
    TyDef(u32, u32, u32, Vec<u8>, Vec<u8>, Vec<u8>, Vec<Vec<u8>>), TyDef2(u32), Name(Vec<u8>, u32), Claim(Vec<u32>),
}
pub open spec fn nats(s: Seq<u32>) -> Seq<nat> { s.map_values(|i: u32| i as nat) }
pub open spec fn names_of(s: Seq<Vec<u8>>) -> Seq<Name> { s.map_values(|n: Vec<u8>| n@) }
pub open spec fn nat2(s: Seq<(u32, u32)>) -> Seq<(nat, nat)> { s.map_values(|p: (u32, u32)| (p.0 as nat, p.1 as nat)) }
pub open spec fn printable_fields(l:Line)->bool {
    match l {
        Line::TyVar(n)|Line::TyApp(n,_)|Line::Var(n,_)|Line::Const(n,_)|Line::Def(n,_)|Line::Name(n,_)=>holtrace_spec::spelling::printable_name(n),
        Line::TyDef(_,_,_,n,a,r,vs)=>holtrace_spec::spelling::printable_name(n)
            && holtrace_spec::spelling::printable_name(a) && holtrace_spec::spelling::printable_name(r)
            && forall|i:int| 0<=i<vs.len() ==> holtrace_spec::spelling::printable_name(#[trigger] vs[i]),
        _=>true,
    }
}
impl LineX {
    pub open spec fn v(&self) -> Line {
        match *self {
            LineX::TyVar(n) => Line::TyVar(n@), LineX::TyApp(n, a) => Line::TyApp(n@, nats(a@)), LineX::Const(n, y) => Line::Const(n@, y as nat), LineX::Var(n, y) => Line::Var(n@, y as nat),
            LineX::Comb(y, a, b) => Line::Comb(y as nat, a as nat, b as nat), LineX::Abs(y, a, b) => Line::Abs(y as nat, a as nat, b as nat),
            LineX::Refl(t) => Line::Refl(t as nat), LineX::Assume(t) => Line::Assume(t as nat), LineX::Beta(t) => Line::Beta(t as nat), LineX::Axiom(t) => Line::Axiom(t as nat),
            LineX::MkComb(a, b) => Line::MkComb(a as nat, b as nat), LineX::Trans(a, b) => Line::Trans(a as nat, b as nat), LineX::EqMp(a, b) => Line::EqMp(a as nat, b as nat), LineX::Deduct(a, b) => Line::Deduct(a as nat, b as nat),
            LineX::AbsR(v, a) => Line::AbsR(v as nat, a as nat), LineX::Inst(a, p) => Line::Inst(a as nat, nat2(p@)), LineX::InstType(a, p) => Line::InstType(a as nat, nat2(p@)),
            LineX::Def(n, t) => Line::Def(n@, t as nat), LineX::TyDef(w, p, a, x, y, z, v) => Line::TyDef(w as nat, p as nat, a as nat, x@, y@, z@, names_of(v@)), LineX::TyDef2(i) => Line::TyDef2(i as nat), LineX::Name(n, a) => Line::Name(n@, a as nat), LineX::Claim(l) => Line::Claim(nats(l@)),
        }
    }
}
pub open spec fn lines(s: Seq<LineX>) -> Trace { s.map_values(|l: LineX| l.v()) }

pub struct XTyd { pub ty: u32, pub an: u32, pub rn: u32, pub ath: XThm, pub rth: XThm }
impl XTyd {
    pub open spec fn is(&self, a: &Arena, d: TyDefn) -> bool {
        self.ty < a.nv@.len() && self.an < a.nv@.len() && self.rn < a.nv@.len() && self.ath.ok(a) && self.rth.ok(a)
        && d == TyDefn { ty: a.nv@[self.ty as int], abs: a.nv@[self.an as int], rep: a.nv@[self.rn as int], ath: self.ath.v(a), rth: self.rth.v(a) }
    }
}
/// The tables of one trace. `st` is the state of the specification.
pub struct Tab {
    pub tys: Vec<u32>, pub tms: Vec<u32>, pub ths: Vec<XThm>,
    pub tycons: Vec<(u32, u32)>, pub consts: Vec<(u32, u32)>,       // name; arity, or generic type
    pub ax: Vec<u32>, pub defs: Vec<(u32, u32)>, pub tydefs: Vec<XTyd>,
    pub names: Vec<(u32, u32)>, pub st: Ghost<St>,
    pub decls: Ghost<Seq<Decl>>,
}
pub open spec fn is_tys(v: Seq<u32>, a: &Arena, s: Seq<Ty>) -> bool { v.len() == s.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]) < a.tv@.len() && a.tv@[v[i] as int] == s[i] }
pub open spec fn is_tms(v: Seq<u32>, a: &Arena, s: Seq<Tm>) -> bool { v.len() == s.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]) < a.mv@.len() && a.mv@[v[i] as int] == s[i] }
pub open spec fn is_ths(v: Seq<XThm>, a: &Arena, s: Seq<Thm>) -> bool { v.len() == s.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).ok(a) && v[i].v(a) == s[i] }
pub open spec fn is_tycons(v: Seq<(u32, u32)>, a: &Arena, s: Map<Name, nat>) -> bool {
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 < a.nv@.len() && s.dom().contains(a.nv@[v[i].0 as int]) && s[a.nv@[v[i].0 as int]] == v[i].1
    &&& forall|n: Name| #[trigger] s.dom().contains(n) ==> exists|i: int| 0 <= i < v.len() && a.nv@[(#[trigger] v[i]).0 as int] == n
}
pub open spec fn is_consts(v: Seq<(u32, u32)>, a: &Arena, s: Map<Name, Ty>) -> bool {
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 < a.nv@.len() && v[i].1 < a.tv@.len() && s.dom().contains(a.nv@[v[i].0 as int]) && s[a.nv@[v[i].0 as int]] == a.tv@[v[i].1 as int]
    &&& forall|n: Name| #[trigger] s.dom().contains(n) ==> exists|i: int| 0 <= i < v.len() && a.nv@[(#[trigger] v[i]).0 as int] == n
}
pub open spec fn is_defs(v: Seq<(u32, u32)>, a: &Arena, s: Seq<(Name, Tm)>) -> bool {
    v.len() == s.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 < a.nv@.len() && v[i].1 < a.mv@.len() && s[i] == (a.nv@[v[i].0 as int], a.mv@[v[i].1 as int])
}
pub open spec fn is_tydefs(v: Seq<XTyd>, a: &Arena, s: Seq<TyDefn>) -> bool { v.len() == s.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).is(a, s[i]) }
pub open spec fn is_names(v: Seq<(u32, u32)>, a: &Arena, ths: Seq<Thm>, s: Seq<(Name, Thm)>) -> bool {
    v.len() == s.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 < a.nv@.len() && v[i].1 < ths.len() && s[i] == (a.nv@[v[i].0 as int], ths[v[i].1 as int])
}
impl Tab {
    pub open spec fn sound(&self) -> bool { good(self.st@, self.decls@) && uniq(self.st@) }

    /// THE INVARIANT
    pub open spec fn tables(&self, a: &Arena) -> bool {
        let s = self.st@;
        is_tys(self.tys@, a, s.tys) && is_tms(self.tms@, a, s.tms) && is_ths(self.ths@, a, s.ths) && is_tycons(self.tycons@, a, s.tycons) && is_consts(self.consts@, a, s.consts)
        && is_tms(self.ax@, a, s.axioms) && is_defs(self.defs@, a, s.defs) && is_tydefs(self.tydefs@, a, s.tydefs) && is_names(self.names@, a, s.ths, s.names)
    }
    /// nothing visible changed
    pub open spec fn same(&self, o: &Tab) -> bool { self.st@ == o.st@ && self.ths@ == o.ths@ && self.decls@ == o.decls@ }

    pub proof fn tables_ext(&self, a: &Arena, o: &Arena)
        requires self.tables(o), a.ext(o)
        ensures self.tables(a)
    {
        broadcast use ext_th;
        let s = self.st@;
        assert(is_ths(self.ths@, a, s.ths));
        assert forall|i: int| 0 <= i < self.tydefs.len() implies (#[trigger] self.tydefs@[i]).is(a, s.tydefs[i]) by { assert(self.tydefs@[i].is(o, s.tydefs[i])); let d = self.tydefs@[i]; ext_th(a, o, &d.ath); ext_th(a, o, &d.rth); }
        assert forall|n: Name| #[trigger] s.tycons.dom().contains(n) implies exists|i: int| 0 <= i < self.tycons.len() && a.nv@[(#[trigger] self.tycons@[i]).0 as int] == n by {
            let i = choose|i: int| 0 <= i < self.tycons.len() && o.nv@[(#[trigger] self.tycons@[i]).0 as int] == n; assert(a.nv@[self.tycons@[i].0 as int] == n); }
        assert forall|n: Name| #[trigger] s.consts.dom().contains(n) implies exists|i: int| 0 <= i < self.consts.len() && a.nv@[(#[trigger] self.consts@[i]).0 as int] == n by {
            let i = choose|i: int| 0 <= i < self.consts.len() && o.nv@[(#[trigger] self.consts@[i]).0 as int] == n; assert(a.nv@[self.consts@[i].0 as int] == n); }
    }
}
/// Every primitive inference has at most one exact result, including binder
/// names and hypothesis order. Use the sequent returned by the Rust rule.
proof fn inference_step(s: St, l: Line, r: Thm)
    requires inference_result(s, l, r)
    ensures step(s, l) == Some(St { ths: s.ths.push(r), ..s })
{
    let other = choose|th: Thm| #[trigger] inference_result(s, l, th);
    assert(inference_result(s, l, other));
    assert(other == r) by { match l {
        Line::Refl(_) => {}, Line::Assume(_) => {}, Line::Beta(_) => {},
        Line::MkComb(..) => {}, Line::Trans(..) => {}, Line::EqMp(..) => {},
        Line::Deduct(..) => {}, Line::AbsR(..) => {}, Line::Inst(..) => {},
        Line::InstType(..) => {}, _ => {},
    } }
}

/// One more line.
pub proof fn log_push(log: Seq<LineX>, l: LineX, s: St, s2: St)
    requires replay(lines(log)) == Some(s), step(s, l.v()) == Some(s2)
    ensures replay(lines(log.push(l))) == Some(s2)
{
    let t = lines(log.push(l));
    assert(t.drop_last() =~= lines(log)); assert(t.last() == l.v());
}
pub fn find2(v: &Vec<(u32, u32)>, n: u32) -> (r: Option<u32>)
    ensures match r { Some(y) => exists|i: int| 0 <= i < v.len() && #[trigger] v@[i] == (n, y), None => forall|i: int| 0 <= i < v.len() ==> (#[trigger] v@[i]).0 != n }
{
    let mut i = 0usize;
    while i < v.len() invariant i <= v.len(), forall|k: int| 0 <= k < i ==> (#[trigger] v@[k]).0 != n decreases v.len() - i
    { if v[i].0 == n { proof { assert(v@[i as int] == (n, v@[i as int].1)); } return Some(v[i].1); } i += 1; }
    None
}

impl Tab {
    pub fn new(e: &mut Eng) -> (r: Option<Tab>)
        requires old(e).wf()
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar), r matches Some(t) ==> t.tables(&final(e).ar) && t.st@ == init() && t.decls@ == seq![] && t.sound(),
            r is None ==> final(e).ar.full(), final(e).ar.nv@.len() <= old(e).ar.nv@.len()+6,
            final(e).ar.tv@.len() <= old(e).ar.tv@.len()+4, final(e).ar.mv == old(e).ar.mv
    {
        broadcast use ext_tr;
        let ghost o = e.ar;
        let sb = vec![98u8, 111, 111, 108]; let sf = vec![102u8, 117, 110]; let si = vec![105u8, 110, 100]; let se = vec![61u8]; let ss = vec![64u8]; let sa = vec![65u8];
        proof { holtrace_spec::trace::syntax_facts::names(); assert(sb@ =~= n_bool()); assert(sf@ =~= n_fun()); assert(si@ =~= n_ind()); assert(se@ =~= n_eq()); assert(ss@ =~= n_select()); assert(sa@ =~= n_A()); }
        proof {
            assert forall|i:int|0<=i<sb.len() implies 32<=#[trigger] sb@[i]<=126 by {if i==0{}else if i==1{}else if i==2{}}
            assert forall|i:int|0<=i<sf.len() implies 32<=#[trigger] sf@[i]<=126 by {if i==0{}else if i==1{}}
            assert forall|i:int|0<=i<si.len() implies 32<=#[trigger] si@[i]<=126 by {if i==0{}else if i==1{}}
        }
        let b = match e.ar.name(sb) { Some(x) => x, None => return None }; let ghost e1 = e.ar;
        let f = match e.ar.name(sf) { Some(x) => x, None => return None }; let ghost e2 = e.ar;
        let i = match e.ar.name(si) { Some(x) => x, None => return None }; let ghost e3 = e.ar;
        let q = match e.ar.name(se) { Some(x) => x, None => return None }; let ghost e4 = e.ar;
        let s = match e.ar.name(ss) { Some(x) => x, None => return None }; let ghost e5 = e.ar;
        let a = match e.ar.name(sa) { Some(x) => x, None => return None }; let ghost e6 = e.ar;
        proof { assert(e2.ext(&o)); assert(e4.ext(&o) && e4.ext(&e2)); assert(e6.ext(&o) && e6.ext(&e4) && e6.ext(&e2)); }
        let ta = match e.ar.mk_ty(TyNode::Var(a)) { Some(x) => x, None => return None }; let ghost e7 = e.ar;
        let bt = e.ar.bool_id;
        proof { reveal(Arena::wf_base); assert(e7.ext(&o)); }
        let ab = match e.ar.mk_fun(ta, bt) { Some(x) => x, None => return None }; let ghost e8 = e.ar;
        proof { assert(e8.ext(&o)); }
        let aab = match e.ar.mk_fun(ta, ab) { Some(x) => x, None => return None }; let ghost e9 = e.ar;
        proof { assert(e9.ext(&o) && e9.ext(&e7)); }
        let aba = match e.ar.mk_fun(ab, ta) { Some(x) => x, None => return None };
        proof { assert(e.ar.ext(&o) && e.ar.ext(&e6) && e.ar.ext(&e7) && e.ar.ext(&e8)); }
        let mut tycons = Vec::new(); tycons.push((b, 0u32)); tycons.push((f, 2u32)); tycons.push((i, 0u32));
        let mut consts = Vec::new(); consts.push((q, aab)); consts.push((s, aba));
        let t = Tab { tys: Vec::new(), tms: Vec::new(), ths: Vec::new(), tycons, consts, ax: Vec::new(), defs: Vec::new(), tydefs: Vec::new(), names: Vec::new(), st: Ghost(init()), decls: Ghost(Seq::empty()) };
        proof {
            initial_sound();
            let st = init(); let ar = e.ar;
            assert(ar.nv@[b as int] == n_bool()); assert(ar.nv@[f as int] == n_fun()); assert(ar.nv@[i as int] == n_ind()); assert(ar.nv@[q as int] == n_eq()); assert(ar.nv@[s as int] == n_select());
            assert(n_fun()[0] != n_bool()[0]); assert(n_ind()[0] != n_bool()[0]); assert(n_ind()[0] != n_fun()[0]); assert(n_eq()[0] != n_select()[0]);
            assert forall|n: Name| #[trigger] st.tycons.dom().contains(n) implies exists|i: int| 0 <= i < tycons.len() && ar.nv@[(#[trigger] tycons@[i]).0 as int] == n by {
                if n == n_bool() { assert(ar.nv@[tycons@[0].0 as int] == n); } else if n == n_fun() { assert(ar.nv@[tycons@[1].0 as int] == n); } else { assert(ar.nv@[tycons@[2].0 as int] == n); } }
            assert forall|n: Name| #[trigger] st.consts.dom().contains(n) implies exists|i: int| 0 <= i < consts.len() && ar.nv@[(#[trigger] consts@[i]).0 as int] == n by {
                if n == n_eq() { assert(ar.nv@[consts@[0].0 as int] == n); } else { assert(ar.nv@[consts@[1].0 as int] == n); } }
        }
        Some(t)
    }

    proof fn declared_tycon(&self, ar:&Arena, n:Name, x:Option<u32>)
        requires self.tables(ar), ar.wf(), self.st@.tycons.dom().contains(n),
            x matches Some(k) ==> k<ar.nv@.len() && ar.nv@[k as int]==n
        ensures ar.nv@.contains(n), x matches Some(k) ==>
            exists|i:int| 0<=i<self.tycons.len() && (#[trigger] self.tycons@[i]).0==k
    {
        let i=choose|i:int| 0<=i<self.tycons.len() && ar.nv@[(#[trigger] self.tycons@[i]).0 as int]==n;
        let id=self.tycons@[i].0;
        assert(id<ar.nv@.len()); assert(ar.nv@[id as int]==n);
        if let Some(k)=x { ar.inj_name(id as int,k as int); }
    }

    proof fn declared_constant(&self, ar:&Arena, n:Name, x:Option<u32>)
        requires self.tables(ar), ar.wf(), self.st@.consts.dom().contains(n),
            x matches Some(k) ==> k<ar.nv@.len() && ar.nv@[k as int]==n
        ensures ar.nv@.contains(n), x matches Some(k) ==>
            exists|i:int| 0<=i<self.consts.len() && (#[trigger] self.consts@[i]).0==k
    {
        let i=choose|i:int| 0<=i<self.consts.len() && ar.nv@[(#[trigger] self.consts@[i]).0 as int]==n;
        let id=self.consts@[i].0;
        assert(id<ar.nv@.len()); assert(ar.nv@[id as int]==n);
        if let Some(k)=x { ar.inj_name(id as int,k as int); }
    }

    // One function per kind of line. `Some` = the new object; the tables
    // are not touched when the line is refused.
    #[verifier::loop_isolation(false)]
    fn line_ty(&self, e: &mut Eng, l: &LineX) -> (r: Option<u32>)
        requires self.sound(), old(e).wf(), self.tables(&old(e).ar), l is TyVar || l is TyApp,
            old(e).ar.wire@ ==> printable_fields(l.v())
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar), r is None ==> final(e).ar.full() || step(self.st@,l.v()) is None,
            r matches Some(y) ==> y < final(e).ar.tv@.len() && is_type(theory_of(self.decls@), final(e).ar.tv@[y as int])
            && step(self.st@, l.v()) == Some(St { tys: self.st@.tys.push(final(e).ar.tv@[y as int]), ..self.st@ })
    {
        broadcast use ext_tr;
        let ghost o = e.ar;
        let ghost T = theory_of(self.decls@);
        proof { legal_sane(self.decls@); }
        match l {
            LineX::TyVar(n) => { let x = match e.ar.name(clone_bytes(n)) { Some(x) => x, None => return None }; let ghost o1 = e.ar; let r = e.ar.mk_ty(TyNode::Var(x)); proof { assert(e.ar.ext(&o)); } r }
            LineX::TyApp(n, a) => {
                let x = match e.ar.find_name(n) { Some(x) => x, None => {
                    proof { if self.st@.tycons.dom().contains(n@) { self.declared_tycon(&o,n@,None); } } return None
                } };
                proof { if self.st@.tycons.dom().contains(n@) { self.declared_tycon(&o,n@,Some(x)); } }
                match find2(&self.tycons, x) { Some(k) => if k as usize != a.len() { return None; }, None => return None }
                let mut b: Vec<u32> = Vec::with_capacity(a.len());
                let mut i = 0usize;
                while i < a.len()
                    invariant i <= a.len(), b.len() == i, e.ar == o, o == old(e).ar, e.wf(), self.tables(&o), forall|k: int| 0 <= k < i ==> (#[trigger] a@[k]) < self.tys.len() && b@[k] == self.tys@[a@[k] as int]
                    decreases a.len() - i
                { if a[i] as usize >= self.tys.len() {
                    proof {
                        let args=nats(a@);
                        assert(args[i as int]==a@[i as int] as nat);
                        assert(args[i as int]>=self.st@.tys.len());
                        assert(!(forall|k:int| 0<=k<args.len() ==> #[trigger] args[k]<self.st@.tys.len()));
                    } return None;
                } b.push(self.tys[a[i] as usize]); i += 1; }
                proof {
                    let A = nats(a@);
                    assert forall|k: int| 0 <= k < b.len() implies (#[trigger] b@[k]) < o.tv@.len() by { assert(a@[k] < self.tys.len()); }
                    assert forall|i: int| 0 <= i < A.len() implies #[trigger] A[i] < self.st@.tys.len() by { assert(a@[i] < self.tys.len()); }
                    assert(b@.map_values(|k: u32| o.tv@[k as int]) =~= A.map_values(|i: nat| self.st@.tys[i as int])) by { assert forall|k: int| 0 <= k < b.len() implies o.tv@[#[trigger] b@[k] as int] == self.st@.tys[a@[k] as int] by { assert(a@[k] < self.tys.len()); } }
                }
                proof {
                    let args = b@.map_values(|k: u32| o.tv@[k as int]);
                    assert forall|k: int| 0 <= k < args.len() implies is_type(T, #[trigger] args[k]) by {
                        assert(a@[k] < self.tys.len()); assert(b@[k] == self.tys@[a@[k] as int]);
                    }
                }
                e.ar.mk_ty(TyNode::App(x, b))
            }
            _ => None,
        }
    }
    /// The new term t, if it has the type y that its line states.
    fn typed(&self, e: &Eng, t: u32, y: u32, o: Ghost<Arena>) -> (r: Option<u32>)
        requires e.wf(), e.ar.ext(&o@), t < e.ar.mv@.len(), y < o@.tv@.len()
        ensures r matches Some(x) ==> x == t && type_of(e.ar.mv@[t as int]) == o@.tv@[y as int],
            r is None ==> type_of(e.ar.mv@[t as int]) != o@.tv@[y as int]
    {
        let z = e.ar.ty_of(t);
        proof { e.ar.inj_ty(y as int,z as int); assert(e.ar.tv@[y as int] == o@.tv@[y as int]); }
        if z == y { Some(t) } else { None }
    }
    fn line_tm(&self, e: &mut Eng, l: &LineX) -> (r: Option<u32>)
        requires self.sound(), old(e).wf(), self.tables(&old(e).ar), l is Const || l is Var || l is Comb || l is Abs,
            old(e).ar.wire@ ==> printable_fields(l.v())
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar),
            r is None ==> final(e).ar.full() || step(self.st@,l.v()) is None,
            r matches Some(t) ==> t < final(e).ar.mv@.len() && fine(theory_of(self.decls@), final(e).ar.mv@[t as int])
            && step(self.st@, l.v()) == Some(St { tms: self.st@.tms.push(final(e).ar.mv@[t as int]), ..self.st@ })
    {
        broadcast use ext_tr;
        let ghost o = e.ar;
        let ghost T = theory_of(self.decls@);
        proof { legal_sane(self.decls@); }
        match l {
            LineX::Const(n, y) => {
                if *y as usize >= self.tys.len() { return None; }
                let y = self.tys[*y as usize];
                let x = match e.ar.find_name(n) { Some(x) => x, None => {
                    proof { if self.st@.consts.dom().contains(n@) { self.declared_constant(&o,n@,None); } } return None
                } };
                proof { if self.st@.consts.dom().contains(n@) { self.declared_constant(&o,n@,Some(x)); } }
                let g = match find2(&self.consts, x) { Some(g) => g, None => return None };
                if !e.ar.is_inst(g, y) { return None; }
                let ghost o1 = e.ar;
                proof {
                    let (generic, ty) = (o.tv@[g as int], o.tv@[y as int]);
                    let sub = choose|sub: TySubst| ty == #[trigger] type_subst(sub, generic);
                    type_subst_same(sub, generic);
                }
                let r = e.ar.mk_tm(TmNode::Const(x, y), y);
                proof { assert(e.ar.ext(&o)); }
                r
            }
            LineX::Var(n, y) => {
                if *y as usize >= self.tys.len() { return None; }
                let y = self.tys[*y as usize];
                let x = match e.ar.name(clone_bytes(n)) { Some(x) => x, None => return None };
                let ghost o1 = e.ar;
                let r = e.ar.mk_tm(TmNode::Var(x, y), y);
                proof { assert(e.ar.ext(&o)); }
                r
            }
            LineX::Comb(y, f, x) => {
                if *f as usize >= self.tms.len() || *x as usize >= self.tms.len() || *y as usize >= self.tys.len() { return None; }
                let y = self.tys[*y as usize];
                let (f, x) = (self.tms[*f as usize], self.tms[*x as usize]);
                let (fy, xy) = (e.ar.ty_of(f), e.ar.ty_of(x));
                match e.ar.dest_fun(fy) { Some((d, _)) => { proof { e.ar.inj_ty(d as int, xy as int); } if d != xy { return None; } } None => return None }
                proof {
                    let (f, x) = (o.mv@[f as int], o.mv@[x as int]);
                    type_same(T, f); type_same(T, x);
                    let ty = type_of(f);
                    assert(ty->App_1 =~= seq![type_of(x), cod(ty)]);
                    app_typing(T, nameless(f), nameless(x), type_of(x), cod(ty));
                }
                let t = match e.ar.mk_comb(f, x) { Some(t) => t, None => return None };
                self.typed(e, t, y, Ghost(o))
            }
            LineX::Abs(y, v, b) => {
                if *v as usize >= self.tms.len() || *b as usize >= self.tms.len() || *y as usize >= self.tys.len() { return None; }
                let y = self.tys[*y as usize];
                let (v, b) = (self.tms[*v as usize], self.tms[*b as usize]);
                match e.ar.node(v) { TmNode::Var(..) => {} _ => return None }
                proof { let var = o.mv@[v as int]; abs_fine(T, var->Var_0, var->Var_1, o.mv@[b as int]); }
                let t = match e.ar.mk_abs(v, b) { Some(t) => t, None => return None };
                self.typed(e, t, y, Ghost(o))
            }
            _ => None,
        }
    }
    fn pairs(&self, e: &Eng, p: &Vec<(u32, u32)>) -> (r: Option<Vec<(u32, u32)>>)
        requires e.wf(), self.tables(&e.ar)
        ensures r is None ==> exists|i:int| 0<=i<p.len() && ((#[trigger] nat2(p@)[i]).0 >= self.st@.tms.len() || nat2(p@)[i].1 >= self.st@.tms.len()),
            r matches Some(q) ==> ids_ok(q@, e.ar.mv@.len() as int) && (forall|i: int| 0 <= i < p.len() ==> (#[trigger] nat2(p@)[i]).0 < self.st@.tms.len() && nat2(p@)[i].1 < self.st@.tms.len())
            && sv(e.ar.mv@, q@) == nat2(p@).map_values(|q: (nat, nat)| (self.st@.tms[q.1 as int], self.st@.tms[q.0 as int]))
    {
        let mut b: Vec<(u32, u32)> = Vec::with_capacity(p.len());
        let mut i = 0usize;
        while i < p.len()
            invariant i <= p.len(), b.len() == i, self.tables(&e.ar), ids_ok(b@, e.ar.mv@.len() as int), forall|k: int| 0 <= k < i ==> (#[trigger] p@[k]).0 < self.tms.len() && p@[k].1 < self.tms.len() && b@[k] == (self.tms@[p@[k].1 as int], self.tms@[p@[k].0 as int])
            decreases p.len() - i
        { let (x, y) = p[i]; if x as usize >= self.tms.len() || y as usize >= self.tms.len() { proof { assert(nat2(p@)[i as int]==(x as nat,y as nat)); } return None; } b.push((self.tms[y as usize], self.tms[x as usize])); i += 1; }
        proof {
            let L = sv(e.ar.mv@, b@); let R = nat2(p@).map_values(|q: (nat, nat)| (self.st@.tms[q.1 as int], self.st@.tms[q.0 as int]));
            assert forall|k: int| 0 <= k < p.len() implies L[k] == R[k] by { assert(p@[k].0 < self.tms.len()); }
            assert(L =~= R);
            assert forall|i: int| 0 <= i < p.len() implies (#[trigger] nat2(p@)[i]).0 < self.st@.tms.len() && nat2(p@)[i].1 < self.st@.tms.len() by { assert(p@[i].0 < self.tms.len()); }
        }
        Some(b)
    }
    fn typairs(&self, e: &Eng, p: &Vec<(u32, u32)>) -> (r: Option<Vec<(u32, u32)>>)
        requires e.wf(), self.tables(&e.ar)
        ensures r is None ==> exists|i:int| 0<=i<p.len() && ((#[trigger] nat2(p@)[i]).0 >= self.st@.tys.len() || nat2(p@)[i].1 >= self.st@.tys.len() || !(self.st@.tys[nat2(p@)[i].0 as int] is Var)),
            r matches Some(q) ==> tids_ok(q@, e.ar.tv@.len() as int, e.ar.nv@.len() as int) && (forall|i: int| 0 <= i < p.len() ==> (#[trigger] nat2(p@)[i]).0 < self.st@.tys.len() && nat2(p@)[i].1 < self.st@.tys.len() && self.st@.tys[nat2(p@)[i].0 as int] is Var)
            && tsv(e.ar.tv@, e.ar.nv@, q@) == nat2(p@).map_values(|q: (nat, nat)| (self.st@.tys[q.1 as int], self.st@.tys[q.0 as int]->Var_0))
    {
        let mut b: Vec<(u32, u32)> = Vec::with_capacity(p.len());
        let mut i = 0usize;
        while i < p.len()
            invariant i <= p.len(), b.len() == i, e.wf(), self.tables(&e.ar), tids_ok(b@, e.ar.tv@.len() as int, e.ar.nv@.len() as int),
                forall|k: int| 0 <= k < i ==> (#[trigger] p@[k]).0 < self.tys.len() && p@[k].1 < self.tys.len() && b@[k].0 == self.tys@[p@[k].1 as int] && self.st@.tys[p@[k].0 as int] == Ty::Var(e.ar.nv@[b@[k].1 as int])
            decreases p.len() - i
        {
            let (x, y) = p[i];
            proof { assert(nat2(p@)[i as int]==(x as nat,y as nat)); }
            if x as usize >= self.tys.len() || y as usize >= self.tys.len() { return None; }
            match e.ar.dest_tyvar(self.tys[x as usize]) { Some(n) => b.push((self.tys[y as usize], n)), None => return None }
            i += 1;
        }
        proof {
            let L = tsv(e.ar.tv@, e.ar.nv@, b@); let R = nat2(p@).map_values(|q: (nat, nat)| (self.st@.tys[q.1 as int], self.st@.tys[q.0 as int]->Var_0));
            assert forall|k: int| 0 <= k < p.len() implies L[k] == R[k] by { assert(p@[k].0 < self.tys.len()); }
            assert(L =~= R);
            assert forall|i: int| 0 <= i < p.len() implies (#[trigger] nat2(p@)[i]).0 < self.st@.tys.len() && nat2(p@)[i].1 < self.st@.tys.len() && self.st@.tys[nat2(p@)[i].0 as int] is Var by { assert(p@[i].0 < self.tys.len()); }
        }
        Some(b)
    }
    fn line_th(&self, e: &mut Eng, l: &LineX) -> (r: Option<XThm>)
        requires self.sound(), old(e).wf(), self.tables(&old(e).ar), l is Refl || l is Assume || l is Beta || l is MkComb || l is Trans || l is EqMp || l is Deduct || l is AbsR || l is Inst || l is InstType || l is TyDef2
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar), r is None ==> final(e).exhausted() || step(self.st@,l.v()) is None,
            r matches Some(x) ==> x.ok(&final(e).ar) && proved(theory_of(self.decls@), x.v(&final(e).ar)) && step(self.st@, l.v()) == Some(St { ths: self.st@.ths.push(x.v(&final(e).ar)), ..self.st@ })
    {
        let ghost T = theory_of(self.decls@);
        proof { legal_sane(self.decls@); }
        let (nm, nt) = (self.tms.len(), self.ths.len());
        let ghost candidate = choose|x:Thm| #[trigger] inference_result(self.st@,l.v(),x);
        proof {
            if step(self.st@,l.v()) is Some && !(l is TyDef2) {
                assert(inference_result(self.st@,l.v(),candidate)) by { match l { _ => {} } }
            }
        }
        let result = match l {
            LineX::Refl(t) => if (*t as usize) < nm { e.refl(Ghost(T), self.tms[*t as usize]) } else { None },
            LineX::Assume(t) => if (*t as usize) < nm { e.assume(Ghost(T), self.tms[*t as usize]) } else { None },
            LineX::Beta(t) => if (*t as usize) < nm { e.beta(Ghost(T), self.tms[*t as usize]) } else { None },
            LineX::MkComb(a, b) => if (*a as usize) < nt && (*b as usize) < nt { e.mk_comb(Ghost(T), &self.ths[*a as usize], &self.ths[*b as usize]) } else { None },
            LineX::Trans(a, b) => if (*a as usize) < nt && (*b as usize) < nt { e.trans(Ghost(T), &self.ths[*a as usize], &self.ths[*b as usize]) } else { None },
            LineX::EqMp(a, b) => if (*a as usize) < nt && (*b as usize) < nt { e.eq_mp(Ghost(T), &self.ths[*a as usize], &self.ths[*b as usize]) } else { None },
            LineX::Deduct(a, b) => if (*a as usize) < nt && (*b as usize) < nt { e.deduct(Ghost(T), &self.ths[*a as usize], &self.ths[*b as usize]) } else { None },
            LineX::AbsR(v, a) => if (*v as usize) < nm && (*a as usize) < nt { e.abs(Ghost(T), self.tms[*v as usize], &self.ths[*a as usize]) } else { None },
            LineX::Inst(a, p) => {
                if (*a as usize) >= nt { return None; }
                let q = match self.pairs(e, p) { Some(q) => q, None => return None };
                proof {
                    let sub = sv(e.ar.mv@, q@);
                    assert forall|i: int| 0 <= i < sub.len() implies fine(T, (#[trigger] sub[i]).0) by {
                        assert(i < p.len());
                        assert(nat2(p@)[i].1 < self.st@.tms.len());
                    }
                }
                e.inst(Ghost(T), &q, &self.ths[*a as usize])
            }
            LineX::InstType(a, p) => {
                if (*a as usize) >= nt { return None; }
                let q = match self.typairs(e, p) { Some(q) => q, None => return None };
                proof {
                    let sub = tsv(e.ar.tv@, e.ar.nv@, q@);
                    assert forall|i: int| 0 <= i < sub.len() implies is_type(T, (#[trigger] sub[i]).0) by {
                        assert(i < p.len());
                        assert(nat2(p@)[i].1 < self.st@.tys.len());
                    }
                }
                e.inst_type(Ghost(T), &q, &self.ths[*a as usize])
            }
            LineX::TyDef2(i) => if (*i as usize) < self.tydefs.len() { proof { assert(self.tydefs@[*i as int].is(&e.ar, self.st@.tydefs[*i as int])); } Some(self.tydefs[*i as usize].rth.copy(&e.ar)) } else { None },
            _ => None,
        };
        proof {
            if let Some(x) = &result {
                if !(l is TyDef2) {
                    inference_step(self.st@, l.v(), x.v(&e.ar));
                }
            }
        }
        result
    }
    #[verifier::loop_isolation(false)]
    fn line_def(&self, e: &mut Eng, n: &Vec<u8>, t: u32) -> (r: Option<(u32, u32, u32)>)   // name, type, equation
        requires self.sound(), old(e).wf(), self.tables(&old(e).ar)
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar), r is None ==> final(e).exhausted() || step(self.st@, Line::Def(n@,t as nat)) is None,
            r matches Some(p) ==> ({ let a = final(e).ar; let s = self.st@; let c = a.mv@[p.2 as int];
            p.0 < a.nv@.len() && p.1 < a.tv@.len() && p.2 < a.mv@.len() && a.nv@[p.0 as int] == n@
            && ({ let next = St { consts: s.consts.insert(n@, a.tv@[p.1 as int]), defs: s.defs.push((n@, c)), ths: s.ths.push(Thm { hyps: seq![], c }), ..s };
                good(next, self.decls@.push(def_decl((n@, c)))) && step(s, Line::Def(n@, t as nat)) == Some(next) }) })
    {
        broadcast use ext_tr;
        let ghost o=e.ar; let ghost line=Line::Def(n@,t as nat); let ghost tm=self.st@.tms[t as int];
        if t as usize >= self.tms.len() { return None; }
        let t = self.tms[t as usize];
        let (l, r, _) = match e.ar.dest_eq(t) { Some(p) => p, None => return None };
        let (x, y) = match e.ar.node(l) { TmNode::Var(x, y) => (x, y), _ => return None };
        let x2 = match e.ar.find_name(n) { Some(x) => x, None => return None };
        proof { e.ar.inj_name(x as int, x2 as int); }
        if x != x2 { return None; }
        if find2(&self.consts, x).is_some() { return None; }
        if !e.ar.is_closed(&mut e.fm, &mut e.m, r) { return None; }
        let (vs, _) = match e.ar.tyvars(&mut e.m, r) { Some(v) => v, None => return None };
        proof {
            assert(eq_r(tm)==o.mv@[r as int] && eq_l(tm)==Tm::Var(n@,o.tv@[y as int]));
            assert(step(self.st@,line) is Some ==> forall|a:Name| #[trigger] tm_has_tyvar(a,eq_r(tm)) ==> ty_has_var(a,o.tv@[y as int]));
        }
        let mut i = 0usize;
        while i < vs.len()
            invariant i <= vs.len(), e.wf(), e.ar == o, y < o.tv@.len(), hok2(vs@, o.nv@.len() as int), forall|k: int| 0 <= k < i ==> ty_has_var(#[trigger] nmv(o.nv@, vs@)[k], o.tv@[y as int])
            decreases vs.len() - i
        { if !e.ar.ty_has(vs[i], y) {
            proof { let a=o.nv@[vs@[i as int] as int]; let names=nmv(o.nv@,vs@);
                assert(names[i as int]==a); assert(names.contains(a));
                assert(tm_has_tyvar(a,eq_r(tm))); assert(!ty_has_var(a,o.tv@[y as int]));
                assert(step(self.st@,line) is None); }
            return None;
        } i += 1; }
        proof {
            let (R, N) = (o.mv@[r as int], nmv(o.nv@, vs@));
            assert forall|a: Name| #[trigger] tm_has_tyvar(a, R) implies ty_has_var(a, o.tv@[y as int]) by { assert(N.contains(a)); let k = choose|k: int| 0 <= k < N.len() && N[k] == a; assert(ty_has_var(N[k], o.tv@[y as int])); }
            if self.st@.consts.dom().contains(n@) { let i = choose|i: int| 0 <= i < self.consts.len() && o.nv@[(#[trigger] self.consts@[i]).0 as int] == n@; e.ar.inj_name(self.consts@[i].0 as int, x as int); }
        }
        let c = match e.ar.mk_tm(TmNode::Const(x, y), y) { Some(c) => c, None => return None };
        let ghost o1 = e.ar;
        let q = match e.ar.mk_eq(c, r) { Some(c) => c, None => { proof { assert(e.ar.ext(&o)); } return None } };
        proof { assert(e.ar.ext(&o)); }
        proof { record_definition(self.st@, self.decls@, n@, o.mv@[t as int]); }
        Some((x, y, q))
    }
}
/// What a type definition adds.
pub struct NewTyd { pub d: XTyd, pub k: u32, pub at: u32, pub rt: u32 }
impl Tab {
    #[verifier::loop_isolation(false)]
    fn line_tydef(&self, e: &mut Eng, y: u32, p: u32, a: u32, ty: &Vec<u8>, an: &Vec<u8>, rn: &Vec<u8>, tv: &Vec<Vec<u8>>) -> (r: Option<NewTyd>)
        requires self.sound(), old(e).wf(), self.tables(&old(e).ar),
            old(e).ar.wire@ ==> printable_fields(Line::TyDef(y as nat,p as nat,a as nat,ty@,an@,rn@,names_of(tv@)))
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar),
            r is None ==> final(e).exhausted() || step(self.st@,Line::TyDef(y as nat,p as nat,a as nat,ty@,an@,rn@,names_of(tv@))) is None,
            r matches Some(x) ==> ({ let ar = final(e).ar; let s = self.st@;
            x.at < ar.tv@.len() && x.rt < ar.tv@.len() && exists|d: TyDefn| #[trigger] x.d.is(&ar, d) && d.ty == ty@ && d.abs == an@ && d.rep == rn@
            && ({ let next = St { tycons: s.tycons.insert(ty@, x.k as nat), consts: s.consts.insert(an@, ar.tv@[x.at as int]).insert(rn@, ar.tv@[x.rt as int]), tydefs: s.tydefs.push(d), ths: s.ths.push(d.ath), ..s };
                good(next, self.decls@.push(td_decl(d))) && step(s, Line::TyDef(y as nat, p as nat, a as nat, ty@, an@, rn@, names_of(tv@))) == Some(next) }) })
    {
        broadcast use ext_tr;
        let ghost o = e.ar;
        let ghost s = self.st@;
        if p as usize >= self.tms.len() || a as usize >= self.ths.len() || y as usize >= self.tys.len() { return None; }
        let ghost (y0, p0, a0) = (y, p, a);
        let y = self.tys[y as usize];
        proof { assert(o.tv@[y as int] == s.tys[y0 as int]); }
        let p = self.tms[p as usize];
        if self.ths[a as usize].hyps.len() != 0 { return None; }
        let c = self.ths[a as usize].c;
        proof { assert(self.ths@[a as int].ok(&o)); assert(self.ths@[a as int].v(&o) == s.ths[a as int]); }
        let (q, w) = match e.ar.node(c) { TmNode::Comb(q, w) => (q, w), _ => return None };
        proof { e.ar.inj(q as int, p as int); }
        if q != p { return None; }
        if !e.ar.is_closed(&mut e.fm, &mut e.m, p) { return None; }
        let (vs, vt) = match e.ar.tyvars(&mut e.m, p) { Some(v) => v, None => return None };
        let ghost N = nmv(o.nv@, vs@);
        let ghost L=Line::TyDef(y0 as nat,p0 as nat,a0 as nat,ty@,an@,rn@,names_of(tv@));
        proof {
            if step(s,L) is Some {
                let P=o.mv@[p as int];
                let ns=names_of(tv@);
                assert(sorted_tyvars(P,ns));
                assert forall|x:Name| N.contains(x) == ns.contains(x) by { let b=tm_has_tyvar(x,P); }
                same_sorted(N,ns);
            }
        }
        if vs.len() > u32::MAX as usize || vs.len() != tv.len() { return None; }
        // the line states the type of the witness and the type variables
        let yw = e.ar.ty_of(w);
        proof { e.ar.inj_ty(y as int,yw as int); }
        if yw != y { return None; }
        let mut i = 0usize;
        while i < vs.len()
            invariant i <= vs.len(), vs.len() == tv.len(), e.wf(), e.ar == o, hok2(vs@, o.nv@.len() as int),
                N==nmv(o.nv@,vs@), step(s,L) is Some ==> names_of(tv@)==N,
                forall|k: int| 0 <= k < i ==> o.nv@[vs@[k] as int] == (#[trigger] tv@[k])@
            decreases vs.len() - i
        {
            proof { assert(N[i as int]==o.nv@[vs@[i as int] as int]); assert(names_of(tv@)[i as int]==tv@[i as int]@); }
            match e.ar.find_name(&tv[i]) {
                Some(x) => { proof { e.ar.inj_name(x as int,vs@[i as int] as int); } if x!=vs[i] { return None; } }
                None => { proof { assert(o.nv@.contains(N[i as int])); } return None; }
            }
            i += 1;
        }
        proof { assert(names_of(tv@) =~= N) by { assert forall|k: int| 0 <= k < vs.len() implies #[trigger] names_of(tv@)[k] == N[k] by { assert(o.nv@[vs@[k] as int] == (tv@[k])@); } } }
        let xt = match e.ar.name(clone_bytes(ty)) { Some(x) => x, None => return None }; let ghost e1 = e.ar;
        let xa = match e.ar.name(clone_bytes(an)) { Some(x) => x, None => return None }; let ghost e2 = e.ar;
        let xr = match e.ar.name(clone_bytes(rn)) { Some(x) => x, None => return None }; let ghost e3 = e.ar;
        proof { assert(e2.ext(&o)); assert(e3.ext(&o) && e3.ext(&e1)); self.tables_ext(&e3, &o); e3.inj_name(xa as int, xr as int); }
        if xa == xr || find2(&self.consts, xa).is_some() || find2(&self.consts, xr).is_some() || find2(&self.tycons, xt).is_some() { return None; }
        proof {
            if s.consts.dom().contains(an@) { let i = choose|i: int| 0 <= i < self.consts.len() && e3.nv@[(#[trigger] self.consts@[i]).0 as int] == an@; e3.inj_name(self.consts@[i].0 as int, xa as int); }
            if s.consts.dom().contains(rn@) { let i = choose|i: int| 0 <= i < self.consts.len() && e3.nv@[(#[trigger] self.consts@[i]).0 as int] == rn@; e3.inj_name(self.consts@[i].0 as int, xr as int); }
            if s.tycons.dom().contains(ty@) { let i = choose|i: int| 0 <= i < self.tycons.len() && e3.nv@[(#[trigger] self.tycons@[i]).0 as int] == ty@; e3.inj_name(self.tycons@[i].0 as int, xt as int); }
        }
        let k = vs.len() as u32;
        let ghost aty = Ty::App(ty@, N.map_values(|a: Name| Ty::Var(a)));
        proof {
            assert forall|k: int| 0 <= k < vt.len() implies e3.tv@[#[trigger] vt@[k] as int] == Ty::Var(N[k]) by { assert(o.tv@[vt@[k] as int] == Ty::Var(o.nv@[vs@[k] as int])); }
            assert(vt@.map_values(|k: u32| e3.tv@[k as int]) =~= N.map_values(|a: Name| Ty::Var(a)));
        }
        let ya = match e.ar.mk_ty(TyNode::App(xt, vt)) { Some(x) => x, None => return None }; let ghost e4 = e.ar;
        let yr = e.ar.ty_of(w);
        let ghost rty = type_of(o.mv@[w as int]);
        proof { assert(e4.ext(&o)); assert(e4.tv@[ya as int] == aty); assert(e4.tv@[yr as int] == rty); }
        let at = match e.ar.mk_fun(yr, ya) { Some(x) => x, None => return None }; let ghost e5 = e.ar;
        proof { assert(e5.ext(&o)); }
        let rt = match e.ar.mk_fun(ya, yr) { Some(x) => x, None => return None }; let ghost e6 = e.ar;
        proof { assert(e6.ext(&o) && e6.ext(&e4) && e6.ext(&e3)); }
        let ab = match e.ar.mk_tm(TmNode::Const(xa, at), at) { Some(x) => x, None => return None }; let ghost e7 = e.ar;
        proof { assert(e7.ext(&o) && e7.ext(&e3)); }
        let re = match e.ar.mk_tm(TmNode::Const(xr, rt), rt) { Some(x) => x, None => return None }; let ghost e8 = e.ar;
        proof { assert(e8.ext(&o) && e8.ext(&e6) && e8.ext(&e4) && e8.ext(&e3)); }
        let na = vec![97u8]; let nr = vec![114u8];
        proof { holtrace_spec::trace::syntax_facts::names(); assert(na@ =~= n_a()); assert(nr@ =~= n_r()); }
        let na = match e.ar.name(na) { Some(x) => x, None => return None }; let ghost e9 = e.ar;
        let nr = match e.ar.name(nr) { Some(x) => x, None => return None }; let ghost e10 = e.ar;
        proof { assert(e10.ext(&e8)); assert(e10.ext(&o) && e10.ext(&e4) && e10.ext(&e7) && e10.ext(&e3)); }
        let va = match e.ar.mk_tm(TmNode::Var(na, ya), ya) { Some(x) => x, None => return None }; let ghost e11 = e.ar;
        proof { assert(e11.ext(&o)); }
        let vr = match e.ar.mk_tm(TmNode::Var(nr, yr), yr) { Some(x) => x, None => return None }; let ghost e12 = e.ar;
        proof { assert(e12.ext(&e10)); assert(e12.ext(&o) && e12.ext(&e8) && e12.ext(&e7) && e12.ext(&e3)); }
        let ghost (ABS, REP, A, R, P) = (Tm::Const(an@, fun_ty(rty, aty)), Tm::Const(rn@, fun_ty(aty, rty)), Tm::Var(n_a(), aty), Tm::Var(n_r(), rty), o.mv@[p as int]);
        proof { assert(e12.mv@[ab as int] == ABS); assert(e12.mv@[re as int] == REP); assert(e12.mv@[va as int] == A); assert(e12.mv@[vr as int] == R); assert(e12.mv@[p as int] == P); }
        let t1 = match e.ar.mk_comb(re, va) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f1 = e.ar;
        proof { assert(f1.ext(&o)); }
        let t2 = match e.ar.mk_comb(ab, t1) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f2 = e.ar;
        proof { assert(f2.ext(&o) && f2.ext(&e12)); }
        let c1 = match e.ar.mk_eq(t2, va) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f3 = e.ar;
        proof { assert(f3.ext(&o) && f3.ext(&e12)); }
        let u1 = match e.ar.mk_comb(p, vr) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f4 = e.ar;
        proof { assert(f4.ext(&o) && f4.ext(&e12)); }
        let u2 = match e.ar.mk_comb(ab, vr) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f5 = e.ar;
        proof { assert(f5.ext(&o) && f5.ext(&e12)); }
        let u3 = match e.ar.mk_comb(re, u2) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f6 = e.ar;
        proof { assert(f6.ext(&o) && f6.ext(&e12)); }
        let u4 = match e.ar.mk_eq(u3, vr) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } }; let ghost f7 = e.ar;
        proof { assert(f7.ext(&f5)); assert(f7.ext(&o) && f7.ext(&f4)); }
        let c2 = match e.ar.mk_eq(u1, u4) { Some(x) => x, None => { proof { assert(e.ar.ext(&o)); } return None } };
        let d = XTyd { ty: xt, an: xa, rn: xr, ath: XThm { hyps: Vec::new(), c: c1 }, rth: XThm { hyps: Vec::new(), c: c2 } };
        proof {
            let ar = e.ar;
            assert(ar.ext(&o) && ar.ext(&e12)); assert(ar.ext(&f3)); assert(ar.ext(&e3) && ar.ext(&e6));
            let D = tydef_thms(ty@, an@, rn@, P, rty, N);
            assert(d.ath.v(&ar).hyps =~= seq![]); assert(d.rth.v(&ar).hyps =~= seq![]);
            assert(d.is(&ar, D));
            assert(sorted_tyvars(P, N));
            assert(s.tms[p0 as int] == P);
            assert(s.ths[a0 as int].c == o.mv@[c as int]);
            assert(s.ths[a0 as int].hyps.len() == 0);
            assert(names_of(tv@) == N);
            assert(type_of(*s.ths[a0 as int].c->Comb_1) == rty);
            assert(*s.ths[a0 as int].c->Comb_0 == P);
            assert(closed(P)); assert(an@ != rn@);
            assert(!s.consts.dom().contains(an@) && !s.consts.dom().contains(rn@) && !s.tycons.dom().contains(ty@));
            let L = Line::TyDef(y0 as nat, p0 as nat, a0 as nat, ty@, an@, rn@, names_of(tv@));
            assert(p0 < s.tms.len() && a0 < s.ths.len());
            assert(step(s, L) is Some);
            assert(ar.tv@[at as int] == fun_ty(rty, aty)); assert(ar.tv@[rt as int] == fun_ty(aty, rty));
            let s2 = St { tycons: s.tycons.insert(ty@, k as nat), consts: s.consts.insert(an@, ar.tv@[at as int]).insert(rn@, ar.tv@[rt as int]), tydefs: s.tydefs.push(D), ths: s.ths.push(D.ath), ..s };
            record_type_definition(s, self.decls@, P, s.ths[a0 as int], ty@, an@, rn@, N);
            assert(good(s2, self.decls@.push(td_decl(D))));
            assert(step(s, L) == Some(s2));
        }
        let x = NewTyd { d, k, at, rt };
        proof {
            let ar = e.ar;
            let D = tydef_thms(ty@, an@, rn@, P, rty, N);
            assert(x.d.is(&ar, D));
            assert(D.ty == ty@ && D.abs == an@ && D.rep == rn@);
            assert(x.at < ar.tv@.len() && x.rt < ar.tv@.len());
            assert(step(s, Line::TyDef(y0 as nat, p0 as nat, a0 as nat, ty@, an@, rn@, names_of(tv@))) == Some(St { tycons: s.tycons.insert(ty@, x.k as nat), consts: s.consts.insert(an@, ar.tv@[x.at as int]).insert(rn@, ar.tv@[x.rt as int]), tydefs: s.tydefs.push(D), ths: s.ths.push(D.ath), ..s }));
        }
        Some(x)
    }

    proof fn valid_claim(s:St, refs:Seq<nat>)
        requires step(s,Line::Claim(refs)) is Some
        ensures s.ths.len()>0, refs.len()>0, s.ths.last().hyps.len()+1==refs.len(),
            forall|i:int| 0<=i<refs.len() ==> (#[trigger] refs[i])<s.tms.len() &&
                s.tms[refs[i] as int]==(if i<refs.len()-1 { s.ths.last().hyps[i] } else { s.ths.last().c })
    {
        let h=refs.drop_last().map_values(|j:nat| s.tms[j as int]);
        assert(s.ths.last().hyps==h);
        assert forall|i:int| 0<=i<refs.len() implies (#[trigger] refs[i])<s.tms.len() &&
            s.tms[refs[i] as int]==(if i<refs.len()-1 { s.ths.last().hyps[i] } else { s.ths.last().c }) by {
            if i<refs.len()-1 { assert(refs.drop_last()[i]==refs[i]); assert(h[i]==s.tms[refs[i] as int]); }
        }
    }

    /// Does the last theorem have these hypotheses, and then this conclusion?
    fn claimed(&self, e: &Eng, l: &Vec<u32>) -> (r: bool)
        requires e.wf(), self.tables(&e.ar)
        ensures r <==> step(self.st@, Line::Claim(nats(l@))) == Some(self.st@), !r ==> step(self.st@,Line::Claim(nats(l@))) is None
    {
        let (n, k) = (l.len(), self.ths.len());
        let ghost s=self.st@; let ghost refs=nats(l@);
        proof { if step(s,Line::Claim(refs)) is Some { Self::valid_claim(s,refs); } }
        if n == 0 || k == 0 { return false; }
        let t = &self.ths[k - 1];
        proof { assert(self.ths@[k - 1].v(&e.ar) == s.ths[k - 1]); }
        if t.hyps.len() != n - 1 { return false; }
        let mut i = 0usize;
        while i < n
            invariant e.wf(), self.tables(&e.ar), refs==nats(l@), s==self.st@, k==self.ths.len(), k>0,
                t==&self.ths@[k-1], t.ok(&e.ar), t.v(&e.ar)==s.ths.last(),
                i <= n, n == l.len(), t.hyps.len() == n - 1, forall|j: int| 0 <= j < i ==> (#[trigger] l@[j]) < self.tms.len() && self.tms@[l@[j] as int] == (if j < n - 1 { t.hyps@[j] } else { t.c })
            decreases n - i
        {
            proof { if step(s,Line::Claim(refs)) is Some { Self::valid_claim(s,refs); }
                assert(refs[i as int] == l@[i as int] as nat); }
            if l[i] as usize >= self.tms.len() { return false; }
            let h = if i < n - 1 { t.hyps[i] } else { t.c };
            if self.tms[l[i] as usize] != h {
                proof {
                    let j=i as int; let x=self.tms@[l@[j] as int];
                    e.ar.inj(x as int,h as int);
                    if j<n-1 {
                        assert(refs.drop_last()[j]==refs[j]);
                        assert(refs.drop_last().map_values(|a:nat| s.tms[a as int])[j]==s.tms[refs[j] as int]);
                    }
                }
                return false;
            }
            i += 1;
        }
        proof {
            let (s, L) = (self.st@, nats(l@));
            assert(self.ths@[k - 1].v(&e.ar) == s.ths[k - 1]);
            assert forall|j: int| 0 <= j < L.len() implies #[trigger] L[j] < s.tms.len() by { assert(l@[j] < self.tms.len()); }
            let H = L.drop_last().map_values(|i: nat| s.tms[i as int]);
            assert(H =~= s.ths.last().hyps) by { assert forall|j: int| 0 <= j < n - 1 implies #[trigger] H[j] == s.ths.last().hyps[j] by { assert(l@[j] < self.tms.len()); assert(self.tms@[l@[j] as int] == t.hyps@[j]); } }
            assert(l@[n - 1] < self.tms.len());
        }
        true
    }

    /// Replays one line. A refusal preserves the trace state and its declarations.
    pub fn step(&mut self, e: &mut Eng, l: &LineX) -> (r: bool)
        requires old(e).wf(), old(self).tables(&old(e).ar), old(self).sound(),
            old(e).ar.wire@ ==> printable_fields(l.v())
        ensures final(e).wf(), final(e).ar.ext(&old(e).ar), final(self).tables(&final(e).ar), final(self).sound(),
            final(self).decls@ == old(self).decls@ || final(self).decls@ == old(self).decls@.push(final(self).decls@.last()),
            !(l is Axiom || l is Def || l is TyDef) ==> final(self).decls == old(self).decls,
            r ==> step(old(self).st@, l.v()) == Some(final(self).st@), !r ==> final(self).same(old(self)) && (final(e).exhausted() || step(old(self).st@,l.v()) is None)
    {
        broadcast use ext_th;
        let ghost (o, s, a0) = (*self, self.st@, e.ar);
        match l {
            LineX::TyVar(..) | LineX::TyApp(..) => {
                let r = self.line_ty(e, l);
                proof { self.tables_ext(&e.ar, &a0); }
                match r { None => return false, Some(y) => { self.tys.push(y); self.st = Ghost(St { tys: s.tys.push(e.ar.tv@[y as int]), ..s }); } }
                proof { good_ty(s, o.decls@, self.st@.tys.last()); }
            }
            LineX::Const(..) | LineX::Var(..) | LineX::Comb(..) | LineX::Abs(..) => {
                let r = self.line_tm(e, l);
                proof { self.tables_ext(&e.ar, &a0); }
                match r { None => return false, Some(y) => { self.tms.push(y); self.st = Ghost(St { tms: s.tms.push(e.ar.mv@[y as int]), ..s }); } }
                proof { good_tm(s, o.decls@, self.st@.tms.last()); }
            }
            LineX::Axiom(t) => {
                if *t as usize >= self.tms.len() { return false; }
                let t = self.tms[*t as usize];
                let y = e.ar.ty_of(t);
                proof { reveal(Arena::wf_base); e.ar.inj_ty(y as int, e.ar.bool_id as int); }
                if y != e.ar.bool_id { return false; }
                let x = XThm { hyps: Vec::new(), c: t };
                let old_ax = has_u32(&self.ax, t);
                let ghost T = e.ar.mv@[t as int];
                proof {
                    assert(x.v(&e.ar).hyps =~= seq![]);
                    if old_ax { let i = choose|i: int| 0 <= i < self.ax.len() && self.ax@[i] == t; assert(s.axioms[i] == T); }
                    else if s.axioms.contains(T) { let i = choose|i: int| 0 <= i < s.axioms.len() && s.axioms[i] == T; assert(e.ar.mv@[self.ax@[i] as int] == T); e.ar.inj(self.ax@[i] as int, t as int); assert(self.ax@[i] == t); }
                }
                if !old_ax { self.ax.push(t); }
                self.ths.push(x);
                self.st = Ghost(St { axioms: if s.axioms.contains(T) { s.axioms } else { s.axioms.push(T) }, ths: s.ths.push(Thm { hyps: seq![], c: T }), ..s });
                proof { record_axiom(s, o.decls@, T); self.decls = Ghost(o.decls@.push(ax_decl(T))); }
            }
            LineX::Def(n, t) => {
                let r = self.line_def(e, n, *t);
                proof { self.tables_ext(&e.ar, &a0); }
                match r { None => return false, Some((x, y, c)) => {
                    let ghost C = e.ar.mv@[c as int];
                    let th = XThm { hyps: Vec::new(), c };
                    proof { assert(th.v(&e.ar).hyps =~= seq![]); }
                    let ghost (o1, nn, ty) = (*self, n@, e.ar.tv@[y as int]);
                    self.consts.push((x, y));
                    self.defs.push((x, c));
                    self.ths.push(th);
                    self.st = Ghost(St { consts: s.consts.insert(nn, ty), defs: s.defs.push((nn, C)), ths: s.ths.push(Thm { hyps: seq![], c: C }), ..s });
                    proof { push_consts(o1.consts@, &e.ar, s.consts, x, y); }
                } }
                self.decls = Ghost(o.decls@.push(def_decl(self.st@.defs.last())));
            }
            LineX::Claim(c) => { if !self.claimed(e, c) { return false; } }
            LineX::TyDef(y, p, a, ty, an, rn, tv) => {
                let r = self.line_tydef(e, *y, *p, *a, ty, an, rn, tv);
                proof { self.tables_ext(&e.ar, &a0); }
                match r { None => return false, Some(x) => {
                    let ghost D = choose|d: TyDefn| #[trigger] x.d.is(&e.ar, d) && d.ty == ty@ && d.abs == an@ && d.rep == rn@
                        && ({ let next = St { tycons: s.tycons.insert(ty@, x.k as nat), consts: s.consts.insert(an@, e.ar.tv@[x.at as int]).insert(rn@, e.ar.tv@[x.rt as int]), tydefs: s.tydefs.push(d), ths: s.ths.push(d.ath), ..s }; good(next, o.decls@.push(td_decl(d))) && step(s, l.v()) == Some(next) });
                    let ghost o1 = *self;
                    let ghost (tn, rnn, ann) = (ty@, rn@, an@);
                    let ath = x.d.ath.copy(&e.ar);
                    self.tycons.push((x.d.ty, x.k));
                    self.consts.push((x.d.an, x.at));
                    let ghost c1 = self.consts@;
                    self.consts.push((x.d.rn, x.rt));
                    self.ths.push(ath);
                    self.st = Ghost(St { tycons: s.tycons.insert(tn, x.k as nat), consts: s.consts.insert(ann, e.ar.tv@[x.at as int]).insert(rnn, e.ar.tv@[x.rt as int]), tydefs: s.tydefs.push(D), ths: s.ths.push(D.ath), ..s });
                    proof {
                        push_tycons(o1.tycons@, &e.ar, s.tycons, x.d.ty, x.k);
                        push_consts(o1.consts@, &e.ar, s.consts, x.d.an, x.at);
                        push_consts(c1, &e.ar, s.consts.insert(ann, e.ar.tv@[x.at as int]), x.d.rn, x.rt);
                    }
                    self.tydefs.push(x.d);
                } }
                self.decls = Ghost(o.decls@.push(td_decl(self.st@.tydefs.last())));
            }
            LineX::Name(n, a) => {
                if *a as usize >= self.ths.len() { return false; }
                let x = match e.ar.name(clone_bytes(n)) { Some(x) => Some(x), None => None };
                proof { self.tables_ext(&e.ar, &a0); }
                let x = match x { Some(x) => x, None => return false };
                if find2(&self.names,x).is_some() {
                    proof {
                        let j=choose|j:int| 0<=j<self.names.len() && (#[trigger] self.names@[j]).0==x;
                        assert(s.names[j].0==n@);
                    } return false;
                }
                proof { if has_name(s, n@) { let i = choose|i: int| 0 <= i < s.names.len() && (#[trigger] s.names[i]).0 == n@; assert(self.names@[i].0 < e.ar.nv@.len()); e.ar.inj_name(self.names@[i].0 as int, x as int); } }
                let ghost nn = n@;
                self.names.push((x, *a));
                self.st = Ghost(St { names: s.names.push((nn, s.ths[*a as int])), ..s });
                proof { keep(s, o.decls@, self.st@); }
            }
            _ => {
                let r = self.line_th(e, l);
                proof { self.tables_ext(&e.ar, &a0); }
                let x = match r { Some(x) => x, None => return false };
                let ghost th = x.v(&e.ar);
                proof { good_th(s, self.decls@, th); }
                self.ths.push(x);
                self.st = Ghost(add_th(s, th));
            }
        }
        true
    }
}
proof fn push_consts(v: Seq<(u32, u32)>, a: &Arena, s: Map<Name, Ty>, x: u32, y: u32)
    requires is_consts(v, a, s), x < a.nv@.len(), y < a.tv@.len(), !s.dom().contains(a.nv@[x as int])
    ensures is_consts(v.push((x, y)), a, s.insert(a.nv@[x as int], a.tv@[y as int]))
{
    let w = v.push((x, y)); let s2 = s.insert(a.nv@[x as int], a.tv@[y as int]);
    assert forall|n: Name| #[trigger] s2.dom().contains(n) implies exists|i: int| 0 <= i < w.len() && a.nv@[(#[trigger] w[i]).0 as int] == n by {
        if n == a.nv@[x as int] { assert(w[v.len() as int] == (x, y)); } else { assert(s.dom().contains(n)); let i = choose|i: int| 0 <= i < v.len() && a.nv@[(#[trigger] v[i]).0 as int] == n; assert(w[i] == v[i]); } }
    assert forall|i: int| 0 <= i < w.len() implies (#[trigger] w[i]).0 < a.nv@.len() && w[i].1 < a.tv@.len() && s2.dom().contains(a.nv@[w[i].0 as int]) && s2[a.nv@[w[i].0 as int]] == a.tv@[w[i].1 as int] by { if i < v.len() { assert(w[i] == v[i]); } }
}
proof fn push_tycons(v: Seq<(u32, u32)>, a: &Arena, s: Map<Name, nat>, x: u32, y: u32)
    requires is_tycons(v, a, s), x < a.nv@.len(), !s.dom().contains(a.nv@[x as int])
    ensures is_tycons(v.push((x, y)), a, s.insert(a.nv@[x as int], y as nat))
{
    let w = v.push((x, y)); let s2 = s.insert(a.nv@[x as int], y as nat);
    assert forall|n: Name| #[trigger] s2.dom().contains(n) implies exists|i: int| 0 <= i < w.len() && a.nv@[(#[trigger] w[i]).0 as int] == n by {
        if n == a.nv@[x as int] { assert(w[v.len() as int] == (x, y)); } else { assert(s.dom().contains(n)); let i = choose|i: int| 0 <= i < v.len() && a.nv@[(#[trigger] v[i]).0 as int] == n; assert(w[i] == v[i]); } }
    assert forall|i: int| 0 <= i < w.len() implies (#[trigger] w[i]).0 < a.nv@.len() && s2.dom().contains(a.nv@[w[i].0 as int]) && s2[a.nv@[w[i].0 as int]] == w[i].1 by { if i < v.len() { assert(w[i] == v[i]); } }
}
impl XThm {
    pub fn copy(&self, a: &Arena) -> (r: XThm) requires self.ok(a) ensures r.ok(a), r.v(a) == self.v(a) { XThm { hyps: clone_u32s(&self.hyps), c: self.c } }
}
impl Arena {
    pub fn dest_tyvar(&self, y: u32) -> (r: Option<u32>)
        requires self.wf(), y < self.tv@.len()
        ensures r is None ==> !(self.tv@[y as int] is Var), r matches Some(n) ==> n < self.nv@.len() && self.tv@[y as int] == Ty::Var(self.nv@[n as int])
    { proof { reveal(Arena::wf_tys); assert(ty_ok(self.nv@, self.tv@, self.tys@[y as int], y as int)); } match &self.tys[y as usize] { TyNode::Var(n) => Some(*n), _ => None } }
}
}
