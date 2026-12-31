//! The numbered theorems and the recent window in chronological order.
mod index;
pub(super) mod proof;
pub(super) mod shapes;
use index::Index;
use shapes::Shapes;
use super::goals::{self, Side};
use crate::kernel::{arena::Arena, rules::XThm};
use holtrace_spec::trace::syntax::*;
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub(crate) struct Keys {
    pub(crate) first: u64,
    pub(crate) second: Option<u64>,
}

impl Keys {
    pub(crate) open spec fn contains(self, k: u64) -> bool {
        self.first == k || self.second == Some(k)
    }

    #[inline]
    fn has(self, k: u64) -> (out: bool)
        ensures out == self.contains(k)
    { self.first == k || self.second == Some(k) }
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) theorem: u32,
    pub(crate) keys: Keys,
    pub(crate) shape: u16,
}

/// Chronological theorem occurrences and the newest occurrence of each exact key.
pub(crate) struct History {
    rows: VecDeque<Entry>,
    index: Index,
    shapes: Shapes,
}

pub(crate) open spec fn valid_key(key: u64) -> bool {
    key < 12_884_901_888u64
}

pub(super) fn code(side: Side, term: u32) -> (out: u64)
    ensures out == proof::code(side.value(), term), valid_key(out)
{
    let tag = match side { Side::Left => 0u64, Side::Right => 1, Side::Statement => 2 };
    tag * 4294967296 + term as u64
}

fn keys(a: &Arena, c: u32) -> (out: (Keys,u16))
    requires a.wf(), c < a.mv@.len(), a.shapes_view() is Some,
    ensures proof::describes(out.0, a.mv@, a.mv@[c as int]), out.1 < 512,
        out.1 == proof::shape(a.mv@[c as int]), valid_key(out.0.first),
        out.0.second matches Some(k) ==> valid_key(k)
{
    let (keys, part, left) = match a.dest_eq(c) {
        Some((l,r,_)) => {
            let keys = Keys { first: code(Side::Left,l), second: Some(code(Side::Right,r)) };
            assert(proof::describes(keys,a.mv@,a.mv@[c as int]));
            (keys,l,true)
        }
        None => {
            let keys = Keys { first: code(Side::Statement,c), second: None };
            assert(proof::describes(keys,a.mv@,a.mv@[c as int]));
            (keys,c,false)
        }
    };
    let digest = a.form_hash(part).unwrap();
    (keys,shapes::sign(digest,left))
}

pub(crate) open spec fn matching(xs: Seq<Entry>, k: u64) -> Seq<u32> {
    xs.filter(|e: Entry| e.keys.contains(k)).map_values(|e: Entry| e.theorem)
}

impl History {
    pub(crate) closed spec fn entries(&self) -> Seq<Entry> { self.rows@ }
    pub(crate) closed spec fn width(&self) -> Option<u32> { self.index.width() }
    pub(crate) open spec fn ids(&self) -> Seq<u32> { self.entries().map_values(|e: Entry| e.theorem) }
    spec fn signs(&self) -> Seq<u16> {
        self.entries().map_values(|row: Entry| row.shape)
    }

    pub(super) fn skip_shape_block(&self, i: usize, shape: u16) -> (r: Option<usize>)
        requires self.valid(), i < self.entries().len(), shape < 512,
        ensures r matches Some(k) ==> k <= i &&
            forall|j: int| k <= j <= i ==> (#[trigger] self.entries()[j]).shape != shape,
    {
        let r = self.shapes.skip(i,shape,Ghost(self.signs()));
        if let Some(k) = r {
            assert forall|j: int| k <= j <= i implies (#[trigger] self.entries()[j]).shape != shape by {
                assert(self.signs()[j] == self.entries()[j].shape);
            }
        }
        r
    }

    pub(crate) closed spec fn valid(&self) -> bool {
        &&& self.shapes.valid(self.signs())
        &&& self.index.valid()
        &&& self.index.rows() == self.entries()
    }

    pub(crate) open spec fn theorems(&self) -> Seq<nat> {
        proof::theorem_ids(self.entries())
    }

    pub(crate) open spec fn represents(&self, a: &Arena, ths: Seq<Thm>, expected: Seq<nat>) -> bool {
        self.valid() && self.theorems() == expected && proof::interpreted(self.entries(), a.mv@, ths)
    }

    pub(crate) fn get(&self, i: usize) -> (out: Option<u32>)
        ensures out == if i < self.entries().len() { Some(self.ids()[i as int]) } else { None },
            out matches Some(h) ==> self.theorems()[i as int] == h as nat
    {
        if i < self.len() {
            let h = self.at(i);
            assert(self.theorems()[i as int] == h as nat);
            Some(h)
        } else {
            None
        }
    }

    pub(crate) fn record(&mut self, a: &Arena, ths: &Vec<XThm>, h: u32)
        requires a.wf(), a.shapes_view() is Some, goals::valid_thms(a,ths), h < ths.len(),
            old(self).represents(a,goals::statements(a,ths),old(self).theorems())
        ensures
            final(self).width() == old(self).width(),
            final(self).represents(a,goals::statements(a,ths),{
                let xs = old(self).theorems().push(h as nat);
                if old(self).width() matches Some(n) && xs.len()>n { xs.skip(1) } else { xs }
            }),
            old(self).width() matches Some(n) ==> final(self).entries().len() <= n
    {
        let ghost hs = goals::statements(a,ths);
        let width = self.index.limit();
        proof {
            if width is Some { self.index.window_bound(); }
        }
        if width == Some(0) {
            assert(old(self).entries().len() == 0);
            assert(old(self).theorems().push(h as nat).skip(1) =~= old(self).theorems());
            return;
        }
        let len = self.len();
        let mut keep = len;
        if let Some(width) = width {
            assert(len <= width);
            if len == width as usize {
                self.shapes.pop(Ghost(old(self).signs()));
                self.rows.pop_front();
                keep -= 1;
                assert(self.signs() =~= old(self).signs().skip(1));
            }
        }
        assert(ths@[h as int].ok(a));
        let c = ths[h as usize].c;
        let (keys,shape) = keys(a,c);
        let row = Entry { theorem: h, keys, shape };
        let ghost prev = self.entries();
        self.shapes.push(shape,Ghost(self.signs()),keep);
        self.rows.push_back(row);
        proof {
            vstd::std_specs::vecdeque::axiom_spec_len(&self.rows);
            if width is None { assert(old(self).entries().len() < usize::MAX); }
            else { self.index.window_bound(); }
        }
        self.index.record(row,len);
        proof {
            assert(self.signs() =~= prev.map_values(|e:Entry|e.shape).push(shape));
            let xs = self.entries();
            assert(xs =~= self.index.rows());
            assert forall|i:int| 0<=i<xs.len() implies {
                let row = #[trigger] xs[i];
                row.theorem < hs.len() && proof::describes(row.keys,a.mv@,hs[row.theorem as int].c)
                            && row.shape == proof::shape(hs[row.theorem as int].c)
            } by {
                if i<prev.len() {
                    if keep==len { assert(xs[i] == old(self).entries()[i]); }
                    else { assert(xs[i] == old(self).entries()[i+1]); }
                } else { assert(hs[h as int].c == a.mv@[c as int]); }
            }
            assert(self.theorems() =~= if keep == len {
                old(self).theorems().push(h as nat)
            } else {
                old(self).theorems().push(h as nat).skip(1)
            });
        }
    }

    pub(crate) fn new(width: Option<u32>) -> (out: Self)
        ensures out.entries() == seq![], out.valid(), out.width() == width
    {
        let out = Self { rows: VecDeque::new(), index: Index::new(width), shapes: Shapes::new() };
        assert(out.signs() =~= seq![]);
        out
    }

    pub(crate) fn len(&self) -> (out: usize)
        ensures out == self.entries().len()
    { self.rows.len() }

    pub(crate) fn entry_at(&self, i: usize) -> (out: Entry)
        requires i < self.entries().len()
        ensures out == self.entries()[i as int]
    { self.rows[i] }

    pub(crate) fn at(&self, i: usize) -> (out: u32)
        requires i < self.entries().len()
        ensures out == self.ids()[i as int]
    { self.entry_at(i).theorem }

    pub(crate) fn latest(&self, key: u64) -> (out: Option<u32>)
        requires self.valid(), valid_key(key)
        ensures out == if matching(self.entries(), key).len() == 0 { None }
            else { Some(matching(self.entries(), key).last()) }
    {
        self.index.latest(&self.rows,key)
    }
}

}
