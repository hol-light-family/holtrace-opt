use super::import::*;
use crate::kernel::arena::*;
use crate::kernel::replay::*;
use crate::kernel::rules::*;
use holtrace_spec::trace::state::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

#[derive(Copy, Clone)]
pub(super) enum Kind { Axiom, Definition, Type, Name }

pub(super) enum Observation {
    Axiom(Tm), Definition(Name, Tm), Type(TyDefn), Name(Name, Thm),
}

pub(super) open spec fn observations(k: Kind, s: St) -> Seq<Observation> {
    match k {
        Kind::Axiom => s.axioms.map_values(|t: Tm| Observation::Axiom(t)),
        Kind::Definition => s.defs.map_values(|d: (Name, Tm)| Observation::Definition(d.0, d.1)),
        Kind::Type => s.tydefs.map_values(|d: TyDefn| Observation::Type(d)),
        Kind::Name => s.names.map_values(|p: (Name, Thm)| Observation::Name(p.0, p.1)),
    }
}

pub(super) struct Translation<'a> {
    pub a: &'a Arena, pub b: &'a Arena, pub ids: Option<&'a Import>,
}

impl Translation<'_> {
    pub(super) open spec fn ok(&self) -> bool {
        self.a.wf() && self.b.wf() && match self.ids {
            None => self.a == self.b, Some(ids) => ids.represents(self.a, self.b),
        }
    }
    fn name(&self, n: u32) -> (id: u32)
        requires self.ok(), n < self.b.nv@.len()
        ensures id < self.a.nv@.len(), self.a.nv@[id as int] == self.b.nv@[n as int]
    { match self.ids { Some(ids) => ids.names[n as usize], None => n } }

    fn term(&self, t: u32) -> (id: u32)
        requires self.ok(), t < self.b.mv@.len()
        ensures id < self.a.mv@.len(), self.a.mv@[id as int] == self.b.mv@[t as int]
    { match self.ids { Some(ids) => ids.terms[t as usize], None => t } }

    fn theorem(&self, th: &XThm) -> (r: XThm)
        requires self.ok(), th.ok(self.b)
        ensures r.ok(self.a), r.v(self.a) == th.v(self.b)
    {
        let mut h = Vec::new();
        while h.len() < th.hyps.len()
            invariant self.ok(), th.ok(self.b), h.len() <= th.hyps.len(),
                hok(h@, self.a.mv@.len() as int),
                forall|j: int| 0 <= j < h.len() ==> self.a.mv@[#[trigger] h@[j] as int] == self.b.mv@[th.hyps@[j] as int]
            decreases th.hyps.len() - h.len()
        {
            let i = h.len();
            proof { assert(th.hyps@[i as int] < self.b.mv@.len()); }
            h.push(self.term(th.hyps[i]));
        }
        proof { assert(hv(self.a.mv@, h@) =~= hv(self.b.mv@, th.hyps@)); }
        XThm { hyps: h, c: self.term(th.c) }
    }
}

pub(super) enum Row { Axiom(u32), Definition(u32, u32), Type(u32, u32, u32, XThm, XThm), Name(u32, XThm) }
impl Row {
    pub(super) open spec fn ok(&self, a: &Arena) -> bool {
        match *self {
            Self::Axiom(t) => t < a.mv@.len(),
            Self::Definition(n, t) => n < a.nv@.len() && t < a.mv@.len(),
            Self::Type(n, ab, r, x, y) => n < a.nv@.len() && ab < a.nv@.len() && r < a.nv@.len() &&
                x.ok(a) && y.ok(a),
            Self::Name(n, t) => n < a.nv@.len() && t.ok(a),
        }
    }
    pub(super) open spec fn value(&self, a: &Arena)->Observation {
        let (ns, ts) = (a.nv@, a.mv@);
        match *self {
            Self::Axiom(t) => Observation::Axiom(ts[t as int]),
            Self::Definition(n, t) => Observation::Definition(ns[n as int], ts[t as int]),
            Self::Type(n, ab, r, x, y) => Observation::Type(TyDefn {ty:ns[n as int], abs:ns[ab as int], rep:ns[r as int], ath:x.v(a), rth:y.v(a)}),
            Self::Name(n, t) => Observation::Name(ns[n as int], t.v(a)),
        }
    }

    pub(super) fn key(&self) -> (r: Option<u32>)
        ensures r == match *self { Self::Axiom(_) => None,
            Self::Type(n, ..) | Self::Definition(n, _) | Self::Name(n, _) => Some(n) }
    {
        match self { Self::Axiom(_) => None,
            Self::Type(n, ..) | Self::Definition(n, _) | Self::Name(n, _) => Some(*n),
        }
    }
}

fn count(t: &Tab, a: &Arena, k: Kind) -> (r: usize)
    requires t.tables(a)
    ensures r == observations(k, t.st@).len()
{
    match k { Kind::Axiom => t.ax.len(), Kind::Definition => t.defs.len(),
        Kind::Type => t.tydefs.len(), Kind::Name => t.names.len() }
}

fn row(v: &Translation, t: &Tab, k: Kind, i: usize) -> (r: Row)
    requires v.ok(), t.tables(v.b), i < observations(k, t.st@).len()
    ensures r.ok(v.a), r.value(v.a) == observations(k, t.st@)[i as int]
{
    match k {
        Kind::Axiom => Row::Axiom(v.term(t.ax[i])),
        Kind::Definition => { let (n, p) = t.defs[i]; Row::Definition(v.name(n), v.term(p)) },
        Kind::Type => {
            let d = &t.tydefs[i];
            proof { assert(d.is(v.b, t.st@.tydefs[i as int])); }
            Row::Type(v.name(d.ty), v.name(d.an), v.name(d.rn), v.theorem(&d.ath), v.theorem(&d.rth))
        },
        Kind::Name => {
            let (n, id) = t.names[i];
            proof { assert(t.ths@[id as int].v(v.b) == t.st@.ths[id as int]); }
            Row::Name(v.name(n), v.theorem(&t.ths[id as usize]))
        },
    }
}

pub(super) open spec fn values(a: &Arena, rows: Seq<Row>)->Seq<Observation> {
    rows.map_values(|r: Row|r.value(a))
}
pub(super) open spec fn valid(a: &Arena, rows: Seq<Row>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).ok(a)
}
pub(super) fn collect(v: &Translation, t: &Tab, k: Kind) -> (rs: Vec<Row>)
    requires v.ok(), t.tables(v.b)
    ensures valid(v.a, rs@), values(v.a, rs@) == observations(k, t.st@)
{
    let n = count(t, v.b, k);
    let mut rs = Vec::new();
    while rs.len() < n
        invariant v.ok(), t.tables(v.b), n == observations(k, t.st@).len(), rs.len() <= n,
            valid(v.a, rs@), forall|i: int| 0 <= i < rs.len() ==>
                (#[trigger] rs@[i]).value(v.a) == observations(k, t.st@)[i]
        decreases n - rs.len()
    { let r = row(v, t, k, rs.len()); rs.push(r); }
    proof { assert(values(v.a, rs@) =~= observations(k, t.st@)); }
    rs
}

fn term_eq(a: &Arena, x: u32, y: u32) -> (r: bool)
    requires a.wf(), x < a.mv@.len(), y < a.mv@.len()
    ensures r == (a.mv@[x as int] == a.mv@[y as int])
{
    proof { a.inj(x as int, y as int); }
    x == y
}

fn theorem_eq(a:&Arena,x:&XThm,y:&XThm)->(r:bool)
    requires a.wf(),x.ok(a),y.ok(a)
    ensures r==(x.v(a)==y.v(a))
{
    if !term_eq(a,x.c,y.c) || x.hyps.len()!=y.hyps.len() { return false; }
    for i in 0..x.hyps.len()
        invariant a.wf(), x.ok(a), y.ok(a), x.hyps.len()==y.hyps.len(),
            x.v(a).c==y.v(a).c,
            forall|j:int| 0<=j<i ==> #[trigger] x.v(a).hyps[j]==y.v(a).hyps[j]
    {
        assert(x.v(a).hyps[i as int]==a.mv@[x.hyps@[i as int] as int]);
        assert(y.v(a).hyps[i as int]==a.mv@[y.hyps@[i as int] as int]);
        if !term_eq(a,x.hyps[i],y.hyps[i]) {return false;}
    }
    assert(x.v(a).hyps =~= y.v(a).hyps);
    true
}

pub(super) fn same(a: &Arena, x: &Row, y: &Row) -> (r: bool)
    requires a.wf(), x.ok(a), y.ok(a)
    ensures r == (x.value(a) == y.value(a))
{
    match (x, y) {
        (Row::Axiom(t), Row::Axiom(u)) => term_eq(a, *t, *u),
        (Row::Definition(n, t), Row::Definition(m, u)) => {
            proof { a.inj_name(*n as int, *m as int); }
            *n == *m && term_eq(a, *t, *u)
        },
        (Row::Type(n, b, r, x, y), Row::Type(m, c, s, z, w)) => {
            proof { a.inj_name(*n as int, *m as int); a.inj_name(*b as int, *c as int); a.inj_name(*r as int, *s as int); }
            *n == *m && *b == *c && *r == *s && theorem_eq(a, x, z) && theorem_eq(a, y, w)
        },
        (Row::Name(n, t), Row::Name(m, u)) => {
            proof { a.inj_name(*n as int, *m as int); }
            *n == *m && theorem_eq(a,t,u)
        },
        _ => false,
    }
}
}
