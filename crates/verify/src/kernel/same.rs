//! Do two traces establish the same theory? The program that compares.
#![allow(unexpected_cfgs)]
mod dependencies;
use crate::kernel::arena::*;
use crate::kernel::replay::*;
use crate::kernel::rules::*;
use crate::claims::*;
use holtrace_spec::trace::claims::*;
#[cfg(verus_keep_ghost)]
use holtrace_spec::trace::derivations::alpha_same;
#[cfg(verus_keep_ghost)]
use holtrace_spec::trace::refine::aconv_same;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::state::*;
use holtrace_spec::trace::*;
use holtrace_spec::trace::Theory;
use holtrace_spec::trace::reach::*;
use holtrace_spec::trace::comparison::*;
use vstd::prelude::*;
verus! {

pub struct Marks { pub mc: Vec<bool>, pub mt: Vec<bool> }
pub open spec fn mk_marked(nv: Seq<Name>, mc: Seq<bool>, mt: Seq<bool>) -> Marked {
    |x: Sym| match x { Sym::Const(n) => exists|i: int| 0 <= i < nv.len() && #[trigger] nv[i] == n && mc[i], Sym::Ty(n) => exists|i: int| 0 <= i < nv.len() && #[trigger] nv[i] == n && mt[i] }
}
impl Marks {
    pub open spec fn ok(&self, a: &Arena) -> bool { self.mc.len() == a.nv@.len() && self.mt.len() == a.nv@.len() }
    pub open spec fn v(&self, a: &Arena) -> Marked { mk_marked(a.nv@, self.mc@, self.mt@) }

}
pub open spec fn picked(b: &Tab, sel: Seq<u32>, ns: Seq<Name>) -> Seq<(Name, Thm)> { Seq::new(ns.len(), |i: int| (ns[i], b.st@.ths[sel[i] as int])) }

impl Tab {
    /// The theorems called ns.
    fn sel(&self, a: &Arena, ns: &[Vec<u8>], ids: &Vec<u32>) -> (r: Option<Vec<u32>>)
        requires a.wf(), self.tables(a), ns.len() == ids.len(), forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ids@[k]) < a.nv@.len() && a.nv@[ids@[k] as int] == ns@[k]@
        ensures r is None ==> forall|n:Seq<(Name,Thm)>| !#[trigger] select(self.st@,bytes(ns@),n),
            r matches Some(s) ==> s.len() == ns.len() && (forall|k: int| 0 <= k < s.len() ==> (#[trigger] s@[k]) < self.ths.len()) && select(self.st@, bytes(ns@), picked(self, s@, bytes(ns@)))
    {
        let mut r: Vec<u32> = Vec::new();
        let mut i = 0usize;
        while i < ns.len()
            invariant a.wf(), i <= ns.len(), r.len() == i, self.tables(a), ns.len() == ids.len(), forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ids@[k]) < a.nv@.len() && a.nv@[ids@[k] as int] == ns@[k]@,
                forall|k: int| 0 <= k < i ==> (#[trigger] r@[k]) < self.ths.len() && self.st@.names.contains((ns@[k]@, self.st@.ths[r@[k] as int]))
            decreases ns.len() - i
        {
            match find2(&self.names, ids[i]) {
                Some(t) => { proof { let j = choose|j: int| 0 <= j < self.names.len() && #[trigger] self.names@[j] == (ids@[i as int], t); assert(self.st@.names[j] == (ns@[i as int]@, self.st@.ths[t as int])); } r.push(t); }
                None => {
                    proof {
                        assert forall|n:Seq<(Name,Thm)>| !#[trigger] select(self.st@,bytes(ns@),n) by {
                            if select(self.st@,bytes(ns@),n) {
                                let h=choose|h:int|0<=h<self.names.len() && #[trigger] self.st@.names[h]==n[i as int];
                                let row=self.names@[h];
                                a.inj_name(row.0 as int,ids@[i as int] as int);
                            }
                        }
                    }
                    return None;
                }
            }
            i += 1;
        }
        proof { let N = picked(self, r@, bytes(ns@)); assert forall|i: int| 0 <= i < ns.len() implies (#[trigger] N[i]).0 == bytes(ns@)[i] && self.st@.names.contains(N[i]) by { assert(r@[i] < self.ths.len()); } }
        Some(r)
    }
    fn dmarked(&self, a: &Arena, k: &Marks, i: usize) -> (r: bool)
        requires a.wf(), self.tables(a), k.ok(a), i < self.defs.len() ensures r == dm(k.v(a))(self.st@.defs[i as int])
    {
        let n = self.defs[i].0;
        proof { if k.v(a)(Sym::Const(a.nv@[n as int])) { let j = choose|j: int| 0 <= j < a.nv@.len() && #[trigger] a.nv@[j] == a.nv@[n as int] && k.mc@[j]; a.inj_name(j, n as int); } }
        k.mc[n as usize]
    }
    fn tmarked(&self, a: &Arena, k: &Marks, i: usize) -> (r: bool)
        requires a.wf(), self.tables(a), k.ok(a), i < self.tydefs.len() ensures r == tm_(k.v(a))(self.st@.tydefs[i as int])
    {
        let d = &self.tydefs[i];
        proof {
            assert(self.tydefs@[i as int].is(a, self.st@.tydefs[i as int])); let M = k.v(a);
            if M(Sym::Ty(a.nv@[d.ty as int])) { let j = choose|j: int| 0 <= j < a.nv@.len() && #[trigger] a.nv@[j] == a.nv@[d.ty as int] && k.mt@[j]; a.inj_name(j, d.ty as int); }
            if M(Sym::Const(a.nv@[d.an as int])) { let j = choose|j: int| 0 <= j < a.nv@.len() && #[trigger] a.nv@[j] == a.nv@[d.an as int] && k.mc@[j]; a.inj_name(j, d.an as int); }
            if M(Sym::Const(a.nv@[d.rn as int])) { let j = choose|j: int| 0 <= j < a.nv@.len() && #[trigger] a.nv@[j] == a.nv@[d.rn as int] && k.mc@[j]; a.inj_name(j, d.rn as int); }
        }
        k.mt[d.ty as usize] || k.mc[d.an as usize] || k.mc[d.rn as usize]
    }
    fn kept_defs(&self, a: &Arena, k: &Marks) -> (r: Option<Vec<u32>>)
        requires a.wf(), self.tables(a), k.ok(a)
        ensures r is None ==> self.defs.len()>0xffff_fff0,
            r matches Some(r) ==> (forall|i: int| 0 <= i < r.len() ==> (#[trigger] r@[i]) < self.defs.len()) && r@.map_values(|i: u32| self.st@.defs[i as int]) == self.st@.defs.filter(dm(k.v(a)))
    {
        if self.defs.len() > 0xffff_fff0 { return None; }
        let ghost (D, p) = (self.st@.defs, dm(k.v(a)));
        let ghost f = |i: u32| D[i as int];
        let mut r: Vec<u32> = Vec::new();
        let mut i = 0u32;
        proof { reveal(Seq::filter); assert(D.take(0).filter(p) =~= seq![]); assert(r@.map_values(f) =~= seq![]); }
        while (i as usize) < self.defs.len()
            invariant i <= self.defs.len() <= 0xffff_fff0, a.wf(), self.tables(a), k.ok(a), D == self.st@.defs, p == dm(k.v(a)), f == (|i: u32| D[i as int]), forall|j: int| 0 <= j < r.len() ==> (#[trigger] r@[j]) < i, r@.map_values(f) == D.take(i as int).filter(p)
            decreases self.defs.len() - i
        {
            proof { reveal(Seq::filter); assert(D.take(i + 1).drop_last() =~= D.take(i as int)); assert(D.take(i + 1).last() == D[i as int]); }
            let ghost r0 = r@;
            if self.dmarked(a, k, i as usize) { r.push(i); proof { assert(r@.map_values(f) =~= r0.map_values(f).push(D[i as int])); } }
            i += 1;
        }
        proof { assert(D.take(i as int) =~= D); }
        Some(r)
    }
    fn kept_tydefs(&self, a: &Arena, k: &Marks) -> (r: Option<Vec<u32>>)
        requires a.wf(), self.tables(a), k.ok(a)
        ensures r is None ==> self.tydefs.len()>0xffff_fff0,
            r matches Some(r) ==> (forall|i: int| 0 <= i < r.len() ==> (#[trigger] r@[i]) < self.tydefs.len()) && r@.map_values(|i: u32| self.st@.tydefs[i as int]) == self.st@.tydefs.filter(tm_(k.v(a)))
    {
        if self.tydefs.len() > 0xffff_fff0 { return None; }
        let ghost (D, p) = (self.st@.tydefs, tm_(k.v(a)));
        let ghost f = |i: u32| D[i as int];
        let mut r: Vec<u32> = Vec::new();
        let mut i = 0u32;
        proof { reveal(Seq::filter); assert(D.take(0).filter(p) =~= seq![]); assert(r@.map_values(f) =~= seq![]); }
        while (i as usize) < self.tydefs.len()
            invariant i <= self.tydefs.len() <= 0xffff_fff0, a.wf(), self.tables(a), k.ok(a), D == self.st@.tydefs, p == tm_(k.v(a)), f == (|i: u32| D[i as int]), forall|j: int| 0 <= j < r.len() ==> (#[trigger] r@[j]) < i, r@.map_values(f) == D.take(i as int).filter(p)
            decreases self.tydefs.len() - i
        {
            proof { reveal(Seq::filter); assert(D.take(i + 1).drop_last() =~= D.take(i as int)); assert(D.take(i + 1).last() == D[i as int]); }
            let ghost r0 = r@;
            if self.tmarked(a, k, i as usize) { r.push(i); proof { assert(r@.map_values(f) =~= r0.map_values(f).push(D[i as int])); } }
            i += 1;
        }
        proof { assert(D.take(i as int) =~= D); }
        Some(r)
    }

    /// The named theorems, if both have them and they are equal.
    fn same_named(&self, b: &Tab, e: &Eng, ns: &[Vec<u8>], alpha: bool) -> (r: Option<(Vec<u32>, Vec<u32>)>)
        requires e.wf(), self.tables(&e.ar), b.tables(&e.ar), uniq(self.st@), uniq(b.st@)
        ensures r is None ==> forall|x:Seq<(Name,Thm)>,y:Seq<(Name,Thm)>|
                !(#[trigger] select(self.st@,bytes(ns@),x) && #[trigger] select(b.st@,bytes(ns@),y) && same_named(y,x,alpha)),
            r matches Some((sa, sb)) ==> sa.len() == ns.len() && sb.len() == ns.len() && (forall|k: int| 0 <= k < sa.len() ==> (#[trigger] sa@[k]) < self.ths.len()) && (forall|k: int| 0 <= k < sb.len() ==> (#[trigger] sb@[k]) < b.ths.len())
            && same_named(picked(b, sb@, bytes(ns@)), picked(self, sa@, bytes(ns@)), alpha) && select(self.st@, bytes(ns@), picked(self, sa@, bytes(ns@))) && select(b.st@, bytes(ns@), picked(b, sb@, bytes(ns@)))
    {
        let ghost (a, N) = (e.ar, bytes(ns@));
        let mut ids: Vec<u32> = Vec::new();
        let mut i = 0usize;
        while i < ns.len()
            invariant i <= ns.len(), N==bytes(ns@), self.tables(&a), ids.len() == i, e.wf(), a == e.ar, forall|k: int| 0 <= k < i ==> (#[trigger] ids@[k]) < a.nv@.len() && a.nv@[ids@[k] as int] == ns@[k]@
            decreases ns.len() - i
        {
            match e.ar.find_name(&ns[i]) {
                Some(x) => ids.push(x),
                None => {
                    proof {
                        assert forall|n:Seq<(Name,Thm)>| !#[trigger] select(self.st@,N,n) by {
                            if select(self.st@,N,n) {
                                let j=choose|j:int|0<=j<self.names.len() && #[trigger] self.st@.names[j]==n[i as int];
                                assert(a.nv@[self.names@[j].0 as int]==N[i as int]);
                            }
                        }
                    }
                    return None;
                }
            }
            i += 1;
        }
        let sa = match self.sel(&e.ar, ns, &ids) { Some(s) => s, None => return None };
        let sb = match b.sel(&e.ar, ns, &ids) { Some(s) => s, None => return None };
        let mut i = 0usize;
        while i < ns.len()
            invariant i <= ns.len(), N==bytes(ns@), uniq(self.st@), uniq(b.st@), select(self.st@,N,picked(self,sa@,N)), select(b.st@,N,picked(b,sb@,N)), e.wf(), a == e.ar, self.tables(&a), b.tables(&a), sa.len() == ns.len(), sb.len() == ns.len(), forall|k: int| 0 <= k < sa.len() ==> (#[trigger] sa@[k]) < self.ths.len(), forall|k: int| 0 <= k < sb.len() ==> (#[trigger] sb@[k]) < b.ths.len(),
                forall|k: int| 0 <= k < i ==> same_sequent(b.st@.ths[sb@[k] as int], self.st@.ths[#[trigger] sa@[k] as int], alpha)
            decreases ns.len() - i
        {
            let (x, y) = (sa[i] as usize, sb[i] as usize);
            proof { assert(self.ths@[x as int].v(&a) == self.st@.ths[x as int]); assert(b.ths@[y as int].v(&a) == b.st@.ths[y as int]); }
            if !b.ths[y].same_sequent_as(&self.ths[x],&e.ar,alpha) {
                proof {
                    assert forall|u:Seq<(Name,Thm)>,v:Seq<(Name,Thm)>|
                        !(#[trigger] select(self.st@,N,u) && #[trigger] select(b.st@,N,v) && same_named(v,u,alpha)) by {
                        if select(self.st@,N,u) && select(b.st@,N,v) {
                            select_uniq(self.st@,N,u,picked(self,sa@,N));
                            select_uniq(b.st@,N,v,picked(b,sb@,N));
                            assert(u[i as int].1==self.st@.ths[x as int]);
                            assert(v[i as int].1==b.st@.ths[y as int]);
                        }
                    }
                }
                return None;
            }
            i += 1;
        }
        proof {
            let (x,y)=(picked(self,sa@,N),picked(b,sb@,N));
            assert forall|k:int| 0<=k<N.len() implies
                (#[trigger] y[k]).0==x[k].0 && same_sequent(y[k].1,x[k].1,alpha) by {
                assert(same_sequent(b.st@.ths[sb@[k] as int],self.st@.ths[sa@[k] as int],alpha));
            }
            if !alpha { assert(y =~= x); }
        }
        Some((sa, sb))
    }
    /// Do both have the same marked definitions?
    fn same_marked(&self, b: &Tab, a: &Arena, k: &Marks) -> (r: bool)
        requires a.wf(), self.tables(a), b.tables(a), k.ok(a)
        ensures r ==> self.st@.defs.filter(dm(k.v(a))) == b.st@.defs.filter(dm(k.v(a))) && self.st@.tydefs.filter(tm_(k.v(a))) == b.st@.tydefs.filter(tm_(k.v(a))),
            self.defs.len()<=0xffff_fff0 && b.defs.len()<=0xffff_fff0 &&
            self.tydefs.len()<=0xffff_fff0 && b.tydefs.len()<=0xffff_fff0 && !r ==>
                self.st@.defs.filter(dm(k.v(a))) != b.st@.defs.filter(dm(k.v(a))) || self.st@.tydefs.filter(tm_(k.v(a))) != b.st@.tydefs.filter(tm_(k.v(a)))
    {
        let (da, db) = match (self.kept_defs(a, &k), b.kept_defs(a, &k)) { (Some(x), Some(y)) => (x, y), _ => return false };
        if da.len() != db.len() {
            assert(self.st@.defs.filter(dm(k.v(a))).len()==da.len());
            assert(b.st@.defs.filter(dm(k.v(a))).len()==db.len());
            return false;
        }
        let mut i = 0usize;
        while i < da.len()
            invariant i <= da.len(), da.len() == db.len(),k.ok(a),
                da@.map_values(|n:u32|self.st@.defs[n as int])==self.st@.defs.filter(dm(k.v(a))),
                db@.map_values(|n:u32|b.st@.defs[n as int])==b.st@.defs.filter(dm(k.v(a))), self.tables(a), b.tables(a), a.wf(), forall|k: int| 0 <= k < da.len() ==> (#[trigger] da@[k]) < self.defs.len(), forall|k: int| 0 <= k < db.len() ==> (#[trigger] db@[k]) < b.defs.len(),
                forall|k: int| 0 <= k < i ==> self.st@.defs[#[trigger] da@[k] as int] == b.st@.defs[db@[k] as int]
            decreases da.len() - i
        { let (x, y) = (self.defs[da[i] as usize], b.defs[db[i] as usize]); if x.0 != y.0 || x.1 != y.1 {
                proof {
                    a.inj_name(x.0 as int,y.0 as int);
                    a.inj(x.1 as int,y.1 as int);
                    assert(self.st@.defs.filter(dm(k.v(a)))[i as int]==self.st@.defs[da@[i as int] as int]);
                    assert(b.st@.defs.filter(dm(k.v(a)))[i as int]==b.st@.defs[db@[i as int] as int]);
                }
                return false;
            } i += 1; }
        let (ta, tb) = match (self.kept_tydefs(a, &k), b.kept_tydefs(a, &k)) { (Some(x), Some(y)) => (x, y), _ => return false };
        if ta.len() != tb.len() {
            assert(self.st@.tydefs.filter(tm_(k.v(a))).len()==ta.len());
            assert(b.st@.tydefs.filter(tm_(k.v(a))).len()==tb.len());
            return false;
        }
        let mut i = 0usize;
        while i < ta.len()
            invariant i <= ta.len(), ta.len() == tb.len(),k.ok(a),
                ta@.map_values(|n:u32|self.st@.tydefs[n as int])==self.st@.tydefs.filter(tm_(k.v(a))),
                tb@.map_values(|n:u32|b.st@.tydefs[n as int])==b.st@.tydefs.filter(tm_(k.v(a))), self.tables(a), b.tables(a), a.wf(), forall|k: int| 0 <= k < ta.len() ==> (#[trigger] ta@[k]) < self.tydefs.len(), forall|k: int| 0 <= k < tb.len() ==> (#[trigger] tb@[k]) < b.tydefs.len(),
                forall|k: int| 0 <= k < i ==> self.st@.tydefs[#[trigger] ta@[k] as int] == b.st@.tydefs[tb@[k] as int]
            decreases ta.len() - i
        {
            let (x, y) = (&self.tydefs[ta[i] as usize], &b.tydefs[tb[i] as usize]);
            proof { assert(self.tydefs@[ta@[i as int] as int].is(a, self.st@.tydefs[ta@[i as int] as int])); assert(b.tydefs@[tb@[i as int] as int].is(a, b.st@.tydefs[tb@[i as int] as int])); }
            if x.ty != y.ty || x.an != y.an || x.rn != y.rn || !x.ath.same(&y.ath) || !x.rth.same(&y.rth) {
                proof {
                    a.inj_name(x.ty as int,y.ty as int);
                    a.inj_name(x.an as int,y.an as int);
                    a.inj_name(x.rn as int,y.rn as int);
                    x.ath.same_value(&y.ath,a);
                    x.rth.same_value(&y.rth,a);
                    assert(self.st@.tydefs.filter(tm_(k.v(a)))[i as int]==self.st@.tydefs[ta@[i as int] as int]);
                    assert(b.st@.tydefs.filter(tm_(k.v(a)))[i as int]==b.st@.tydefs[tb@[i as int] as int]);
                }
                return false;
            }
            i += 1;
        }
        proof {
            let (fa, fb) = (|i: u32| self.st@.defs[i as int], |i: u32| b.st@.defs[i as int]);
            assert(da@.map_values(fa) =~= db@.map_values(fb)) by { assert forall|i: int| 0 <= i < da.len() implies fa(da@[i]) == fb(db@[i]) by { assert(self.st@.defs[da@[i] as int] == b.st@.defs[db@[i] as int]); } }
            let (ga, gb) = (|i: u32| self.st@.tydefs[i as int], |i: u32| b.st@.tydefs[i as int]);
            assert(ta@.map_values(ga) =~= tb@.map_values(gb)) by { assert forall|i: int| 0 <= i < ta.len() implies ga(ta@[i]) == gb(tb@[i]) by { assert(self.st@.tydefs[ta@[i] as int] == b.st@.tydefs[tb@[i] as int]); } }
        }
        true
    }
    /// Compare named sequents, the axiom subsequence and the rows
    /// defining every symbol reached from this output.
    pub fn within_theory(&self,b:&Tab,e:&mut Eng,ns:&[Vec<u8>],alpha:bool)->(r:bool)
        requires old(e).wf(),self.tables(&old(e).ar),b.tables(&old(e).ar),self.sound(),b.sound()
        ensures final(e).wf(),final(e).ar==old(e).ar,
            r ==> agrees_with(b.st@,self.st@,bytes(ns@),alpha),
            !r ==> self.defs.len()>0xffff_fff0 || b.defs.len()>0xffff_fff0 ||
                self.tydefs.len()>0xffff_fff0 || b.tydefs.len()>0xffff_fff0 || !agrees_with(b.st@,self.st@,bytes(ns@),alpha),
            r && !alpha ==> exists|th:Theory| #[trigger] holds(b.st@,bytes(ns@),th),
            r && !alpha ==> forall|th:Theory| #[trigger] holds(b.st@,bytes(ns@),th) ==> exists|out:Theory| #[trigger] holds(self.st@,bytes(ns@),out) && within(out,th)
    {
        let ghost names=bytes(ns@);
        let (sa,sb)=match self.same_named(b,e,ns,alpha) {
            Some(s)=>s,None=>return false,
        };
        let ghost chosen=picked(self,sa@,names);
        proof {
            assert forall|n:Seq<(Name,Thm)>| #[trigger] select(self.st@,names,n) implies n==chosen by {
                select_uniq(self.st@,names,chosen,n);
            }
            axiom_ids(&e.ar,self,b);
        }
        if !part_x(&self.ax,&b.ax){return false;}
        let marks=dependencies::mark(self,&e.ar,&sa,Ghost(names));
        proof {assert(marks.v(&e.ar) =~= selected_symbols(self.st@,chosen));}
        if !self.same_marked(b,&e.ar,&marks){return false;}
        proof {
            let old=picked(b,sb@,names);
            assert(select(b.st@,names,old));
            assert(same_named(old,chosen,alpha));
            assert(agrees_with(b.st@,self.st@,names,alpha));
            if !alpha { agreement_supports(b.st@,self.st@,names,self.decls@); }
        }
        true
    }
}
proof fn axiom_ids(a:&Arena,out:&Tab,input:&Tab)
    requires a.wf(),out.tables(a),input.tables(a)
    ensures part(out.ax@,input.ax@)==part(out.st@.axioms,input.st@.axioms)
{
    if part(out.ax@,input.ax@) {
        let f=choose|f:Seq<int>|part_by(out.ax@,input.ax@,f);
        assert(part_by(out.st@.axioms,input.st@.axioms,f)) by {
            assert forall|i:int| 0<=i<f.len() implies 0<=#[trigger] f[i]<input.ax.len() && out.st@.axioms[i]==input.st@.axioms[f[i]] by {
                assert(out.ax@[i]==input.ax@[f[i]]);
            }
        }
    } else if part(out.st@.axioms,input.st@.axioms) {
        let f=choose|f:Seq<int>|part_by(out.st@.axioms,input.st@.axioms,f);
        assert(part_by(out.ax@,input.ax@,f)) by {
            assert forall|i:int| 0<=i<f.len() implies 0<=#[trigger] f[i]<input.ax.len() && out.ax@[i]==input.ax@[f[i]] by {
                assert(out.st@.axioms[i]==input.st@.axioms[f[i]]);
                a.inj(out.ax@[i] as int,input.ax@[f[i]] as int);
            }
        }
    }
}
/// Is v a part of w, in order? The first fitting entry is as good as any.
fn part_x(v: &Vec<u32>, w: &Vec<u32>) -> (r: bool)
    ensures r == part(v@,w@)
{
    let (mut i,mut j)=(0usize,0usize);
    let ghost mut f=Seq::<int>::empty();
    while i<v.len()
        invariant i<=v.len(),j<=w.len(),f.len()==i,part_by(v@.take(i as int),w@,f),
            forall|k:int| 0<=k<i ==> #[trigger] f[k]<j,
            forall|g:Seq<int>| #[trigger] part_by(v@,w@,g) && i<v.len() ==> j<=g[i as int]
        decreases w.len()-j+v.len()-i
    {
        if j>=w.len() {
            proof { if part(v@,w@) {let g=choose|g:Seq<int>|part_by(v@,w@,g);assert(g[i as int]<w.len());} }
            return false;
        }
        if v[i]==w[j] {
            proof {
                let next=f.push(j as int);
                assert(part_by(v@.take(i+1),w@,next)) by {
                    assert forall|k:int| 0<=k<next.len() implies 0<=#[trigger] next[k]<w.len()
                        && v@.take(i+1)[k]==w@[next[k]] by {
                        if k<i {assert(next[k]==f[k]);assert(v@.take(i as int)[k]==v@.take(i+1)[k]);}
                    }
                    assert forall|x:int,y:int|0<=x<y<next.len() implies #[trigger] next[x]<#[trigger] next[y] by {
                        if y<i { assert(next[y]==f[y]); }
                        assert(next[x]==f[x]);
                    }
                }
                f=next;
                assert forall|g:Seq<int>| #[trigger] part_by(v@,w@,g) && i+1<v.len() implies j+1<=g[i+1] by {
                    assert(j<=g[i as int]<g[i+1]);
                }
            }
            i+=1;
        } else {
            assert forall|g:Seq<int>| #[trigger] part_by(v@,w@,g) implies j+1<=g[i as int] by {
                if j==g[i as int] {assert(v@[i as int]==w@[g[i as int]]);}
            }
        }
        j+=1;
    }
    assert(v@.take(i as int) =~= v@);
    true
}
/// Compare term identities modulo binding, using the kernel's alpha order.
fn same_term(a:&Arena,x:u32,y:u32)->(r:bool)
    requires a.wf(),x<a.mv@.len(),y<a.mv@.len()
    ensures r==(nameless(a.mv@[x as int])==nameless(a.mv@[y as int]))
{
    let r=a.alpha_ord(x,y)==0;
    proof {
        if r { aconv_same(a.mv@[x as int],a.mv@[y as int]); }
        else if nameless(a.mv@[x as int])==nameless(a.mv@[y as int]) {
            alpha_same(a.mv@[x as int],a.mv@[y as int]);
        }
    }
    r
}

impl XThm {
    fn same_sequent_as(&self,other:&XThm,a:&Arena,alpha:bool)->(r:bool)
        requires a.wf(),self.ok(a),other.ok(a)
        ensures r==same_sequent(self.v(a),other.v(a),alpha)
    {
        if !alpha {
            proof { self.same_value(other,a); }
            return self.same(other);
        }
        let ghost (l,r)=(self.v(a),other.v(a));
        if self.hyps.len()!=other.hyps.len() {
            assert(l.hyps.len()==self.hyps.len() && r.hyps.len()==other.hyps.len());
            assert(l.hyps.map_values(|t:Tm| nameless(t)).len()!=r.hyps.map_values(|t:Tm| nameless(t)).len());
            return false;
        }
        if !same_term(a,self.c,other.c) {return false;}
        let mut i=0usize;
        while i<self.hyps.len()
            invariant a.wf(),self.ok(a),other.ok(a),l==self.v(a),r==other.v(a),
                i<=self.hyps.len()==other.hyps.len(),nameless(l.c)==nameless(r.c),
                forall|j:int| 0<=j<i ==> nameless(#[trigger] l.hyps[j])==nameless(r.hyps[j])
            decreases self.hyps.len()-i
        {
            if !same_term(a,self.hyps[i],other.hyps[i]) {
                assert(l.hyps.map_values(|t:Tm| nameless(t))[i as int]
                    !=r.hyps.map_values(|t:Tm| nameless(t))[i as int]);
                return false;
            }
            i+=1;
        }
        proof {
            assert(l.hyps.map_values(|t:Tm| nameless(t)) =~= r.hyps.map_values(|t:Tm| nameless(t)));
        }
        true
    }

    proof fn same_value(&self,other:&XThm,a:&Arena)
        requires a.wf(),self.ok(a),other.ok(a)
        ensures (self.c==other.c && self.hyps@==other.hyps@) == (self.v(a)==other.v(a))
    {
        if self.v(a)==other.v(a) {
            a.inj(self.c as int,other.c as int);
            assert(self.hyps.len()==self.v(a).hyps.len());
            assert(other.hyps.len()==other.v(a).hyps.len());
            assert(self.hyps@ =~= other.hyps@) by {
                assert forall|i:int| 0<=i<self.hyps.len() implies #[trigger] self.hyps@[i]==other.hyps@[i] by {
                    assert(self.v(a).hyps[i]==other.v(a).hyps[i]);
                    a.inj(self.hyps@[i] as int,other.hyps@[i] as int);
                }
            }
        }
    }

    pub fn same(&self, o: &XThm) -> (r: bool) ensures r==(self.c==o.c && self.hyps@==o.hyps@), r ==> forall|a: &Arena| #[trigger] self.v(a) == o.v(a) { self.c == o.c && eq_u32s(&self.hyps, &o.hyps) }
}
}
