//! Lemmas on the definitions that the axioms and the selected theorems need.
use crate::trace::syntax::*;
use crate::trace::state::*;
use crate::trace::*;
use vstd::prelude::*;
verus! {

pub proof fn filter_in<A>(s: Seq<A>, p: spec_fn(A) -> bool, x: A)
    ensures s.filter(p).contains(x) <==> s.contains(x) && p(x)
    decreases s.len()
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let (r, l) = (s.drop_last(), s.last());
        filter_in(r, p, x);
        let f = r.filter(p);
        if p(l) { let g = f.push(l); assert(s.filter(p) == g); if g.contains(x) { let i = choose|i: int| 0 <= i < g.len() && g[i] == x; if i < f.len() { assert(f[i] == x); } } if f.contains(x) { let i = choose|i: int| 0 <= i < f.len() && f[i] == x; assert(g[i] == x); } if x == l { assert(g[f.len() as int] == x); } }
        if s.contains(x) { let i = choose|i: int| 0 <= i < s.len() && s[i] == x; if i < r.len() { assert(r[i] == x); } }
        if r.contains(x) { let i = choose|i: int| 0 <= i < r.len() && r[i] == x; assert(s[i] == x); }
        assert(s[s.len() - 1] == l);
    }
}
pub proof fn filter_twice<A>(s: Seq<A>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    requires forall|x: A| #[trigger] p(x) ==> q(x) ensures s.filter(q).filter(p) == s.filter(p)
    decreases s.len()
{
    reveal(Seq::filter);
    if s.len() > 0 { let l = s.last(); let f = s.drop_last().filter(q); filter_twice(s.drop_last(), p, q); if q(l) { assert(f.push(l).drop_last() =~= f); assert(f.push(l).last() == l); } }
}
pub type Marked = spec_fn(Sym) -> bool;
pub open spec fn dm(m: Marked) -> spec_fn((Name, Tm)) -> bool { |d: (Name, Tm)| m(Sym::Const(d.0)) }
pub open spec fn tm_(m: Marked) -> spec_fn(TyDefn) -> bool { |d: TyDefn| m(Sym::Ty(d.ty)) || m(Sym::Const(d.abs)) || m(Sym::Const(d.rep)) }
/// The marked symbols contain the roots and are closed under definitions.
pub open spec fn covers(s: St, named: Seq<(Name, Thm)>, m: Marked) -> bool {
    &&& forall|x: Sym| #[trigger] root(s, named, x) ==> m(x)
    &&& forall|i: int, x: Sym| 0 <= i < s.defs.len() && dm(m)(s.defs[i]) && #[trigger] mentions(x, s.defs[i].1) ==> m(x)
    &&& forall|i: int, x: Sym| 0 <= i < s.tydefs.len() && tm_(m)(s.tydefs[i]) && #[trigger] thm_mentions(x, s.tydefs[i].rth) ==> m(x)
}
proof fn reach_marked(s: St, named: Seq<(Name, Thm)>, m: Marked, n: nat, x: Sym)
    requires covers(s, named, m), reach(s, named, n, x) ensures m(x)
    decreases n
{
    if !root(s, named, x) {
        let k = (n - 1) as nat;
        if exists|y: Sym, i: int| reach(s, named, k, y) && #[trigger] def_of(s, i, y) && mentions(x, s.defs[i].1) {
            let (y, i) = choose|y: Sym, i: int| reach(s, named, k, y) && #[trigger] def_of(s, i, y) && mentions(x, s.defs[i].1);
            reach_marked(s, named, m, k, y); assert(dm(m)(s.defs[i]));
        } else {
            let (y, i) = choose|y: Sym, i: int| reach(s, named, k, y) && #[trigger] tydef_of(s, i, y) && thm_mentions(x, s.tydefs[i].rth);
            reach_marked(s, named, m, k, y); assert(tm_(m)(s.tydefs[i]));
        }
    }
}
pub proof fn select_uniq(s: St, ns: Seq<Name>, a: Seq<(Name, Thm)>, b: Seq<(Name, Thm)>)
    requires uniq(s), select(s, ns, a), select(s, ns, b) ensures a == b
{
    assert forall|i: int| 0 <= i < ns.len() implies a[i] == b[i] by {
        let j = choose|j: int| 0 <= j < s.names.len() && s.names[j] == a[i]; let k = choose|k: int| 0 <= k < s.names.len() && s.names[k] == b[i]; assert(s.names[j].0 == s.names[k].0); }
    assert(a =~= b);
}
proof fn part_filter<A>(s: Seq<A>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool) requires forall|x: A| #[trigger] p(x) ==> q(x) ensures part(s.filter(p), s.filter(q)) decreases s.len()
{
    reveal(Seq::filter);
    if s.len() == 0 { assert(part_by(s.filter(p), s.filter(q), seq![])); } else {
        let (r, l) = (s.drop_last(), s.last()); part_filter(r, p, q); let (a, b) = (r.filter(p), r.filter(q)); let f = choose|f: Seq<int>| part_by(a, b, f); let (c, d) = (s.filter(p), s.filter(q));
        let g = if p(l) { f.push(b.len() as int) } else { f };
        assert forall|k: int| 0 <= k < g.len() implies 0 <= #[trigger] g[k] < d.len() && c[k] == d[g[k]] by { if k < f.len() { assert(g[k] == f[k]); assert(a[k] == b[f[k]]); } }
        assert forall|x: int, y: int| 0 <= x < y < g.len() implies #[trigger] g[x] < #[trigger] g[y] by { assert(g[x] == f[x]); if y < f.len() { assert(g[y] == f[y]); } }
        assert(part_by(c, d, g));
    }
}
/// What the new trace needs is needed in the old one as well.
proof fn reach_up(a: St, b: St, named: Seq<(Name, Thm)>, m: Marked, n: nat, x: Sym)
    requires covers(a, named, m), part(a.axioms, b.axioms), a.defs.filter(dm(m)) == b.defs.filter(dm(m)), a.tydefs.filter(tm_(m)) == b.tydefs.filter(tm_(m)), reach(a, named, n, x) ensures reach(b, named, n, x)
    decreases n
{
    if root(a, named, x) {
        if exists|i: int| 0 <= i < a.axioms.len() && mentions(x, #[trigger] a.axioms[i]) { let i = choose|i: int| 0 <= i < a.axioms.len() && mentions(x, #[trigger] a.axioms[i]); let f = choose|f: Seq<int>| part_by(a.axioms, b.axioms, f); let _ = f[i]; assert(mentions(x, b.axioms[f[i]])); }
        assert(root(b, named, x));
    } else {
        let k = (n - 1) as nat;
        if exists|y: Sym, i: int| reach(a, named, k, y) && #[trigger] def_of(a, i, y) && mentions(x, a.defs[i].1) {
            let (y, i) = choose|y: Sym, i: int| reach(a, named, k, y) && #[trigger] def_of(a, i, y) && mentions(x, a.defs[i].1);
            reach_marked(a, named, m, k, y); reach_up(a, b, named, m, k, y);
            let d = a.defs[i]; assert(a.defs.contains(d)); filter_in(a.defs, dm(m), d); filter_in(b.defs, dm(m), d);
            let j = choose|j: int| 0 <= j < b.defs.len() && b.defs[j] == d; assert(def_of(b, j, y));
        } else {
            let (y, i) = choose|y: Sym, i: int| reach(a, named, k, y) && #[trigger] tydef_of(a, i, y) && thm_mentions(x, a.tydefs[i].rth);
            reach_marked(a, named, m, k, y); reach_up(a, b, named, m, k, y);
            let d = a.tydefs[i]; assert(a.tydefs.contains(d)); filter_in(a.tydefs, tm_(m), d); filter_in(b.tydefs, tm_(m), d);
            let j = choose|j: int| 0 <= j < b.tydefs.len() && b.tydefs[j] == d; assert(tydef_of(b, j, y));
        }
    }
}
pub proof fn within_ok(a: St, b: St, named: Seq<(Name, Thm)>, m: Marked)
    requires covers(a, named, m), part(a.axioms, b.axioms), a.defs.filter(dm(m)) == b.defs.filter(dm(m)), a.tydefs.filter(tm_(m)) == b.tydefs.filter(tm_(m)) ensures within(theory(a, named), theory(b, named))
{
    assert forall|x: Sym| #[trigger] reached(a, named, x) implies reached(b, named, x) && m(x) by { let n = choose|n: nat| reach(a, named, n, x); reach_up(a, b, named, m, n, x); reach_marked(a, named, m, n, x); }
    let (pa, pb) = (|d: (Name, Tm)| reached(a, named, Sym::Const(d.0)), |d: (Name, Tm)| reached(b, named, Sym::Const(d.0)));
    filter_twice(a.defs, pa, dm(m)); filter_twice(b.defs, pa, dm(m)); part_filter(b.defs, pa, pb);
    let qa = |d: TyDefn| reached(a, named, Sym::Ty(d.ty)) || reached(a, named, Sym::Const(d.abs)) || reached(a, named, Sym::Const(d.rep));
    let qb = |d: TyDefn| reached(b, named, Sym::Ty(d.ty)) || reached(b, named, Sym::Const(d.abs)) || reached(b, named, Sym::Const(d.rep));
    filter_twice(a.tydefs, qa, tm_(m)); filter_twice(b.tydefs, qa, tm_(m)); part_filter(b.tydefs, qa, qb);
}
}
