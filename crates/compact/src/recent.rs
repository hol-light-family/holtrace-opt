//! The circular window of compact theorem ids. A slot's index is kept in the
//! recall table until a newer theorem with the same lookup key is inserted.
#![allow(unexpected_cfgs)]
#[cfg(feature = "verify")]
use vstd::prelude::*;

#[cfg_attr(feature = "verify", verus_verify)]
pub(super) struct Recent {
    slots: Vec<u32>,
    size: u32,
    next: usize,
}

#[cfg(feature = "verify")]
verus! {
impl Recent {
    pub(super) closed spec fn valid(&self) -> bool {
        &&& self.slots@.len()<=self.size
        &&& if self.slots@.len()<self.size { self.next==self.slots@.len() }
            else if self.size==0 { self.next==0 } else { self.next<self.size }
    }
    pub(super) closed spec fn width(&self) -> nat { self.size as nat }
    /// Oldest first, including occurrences of the same theorem at distinct times.
    pub(super) closed spec fn entries(&self) -> Seq<u32> {
        self.slots@.skip(self.next as int) + self.slots@.take(self.next as int)
    }
    /// Entries in the same order, paired with their physical ring slot.
    pub(super) closed spec fn rows(&self) -> Seq<(u32,u32)> {
        let slots = self.slots@.map(|i:int, h:u32| (i as u32,h));
        slots.skip(self.next as int) + slots.take(self.next as int)
    }
    pub(super) closed spec fn lookup(&self, i: u32) -> Option<u32> {
        if i < self.slots@.len(){Some(self.slots@[i as int])}else{None}
    }
}
}

impl Recent {
    /// The returned slot remains associated with this key until it is reused.
    #[cfg_attr(feature="verify",verus_spec(r =>
        requires old(self).valid()
        ensures final(self).valid(), final(self).width()==old(self).width(),
            final(self).entries()== ({
                let xs=old(self).entries().push(h);
                if xs.len()>old(self).width(){xs.skip(1)}else{xs}
            }),
            match r {
                Some(slot)=> old(self).width()>0 && final(self).lookup(slot)==Some(h)
                    && final(self).rows() == ({
                        let xs = old(self).rows().push((slot,h));
                        if xs.len() > old(self).width() { xs.skip(1) } else { xs }
                    })
                    && forall|other:u32| other!=slot ==> #[trigger] final(self).lookup(other)==old(self).lookup(other),
                None=>old(self).width()==0,
            }
    ))]
    pub(super) fn note(&mut self, h: u32) -> Option<u32> {
        if self.size == 0 {
            return None;
        }
        let slot = self.next;
        if slot == self.slots.len() {
            self.slots.push(h);
        } else {
            self.slots[slot] = h;
        }
        self.next = if slot + 1 == self.size as usize { 0 } else { slot + 1 };
        #[cfg(feature = "verify")]
        proof! {
            let a=old(self).slots@;
            let b=self.slots@;
            let i=slot as int;
            let aa=a.map(|i:int,h:u32| (i as u32,h));
            let bb=b.map(|i:int,h:u32| (i as u32,h));
            let row = (slot as u32,h);
            if i==a.len(){
                assert(bb =~= aa.push(row));
                assert(old(self).entries()==a);
                assert(b==a.push(h));
                assert(self.entries()==b);
            } else {
                assert(a.len()==old(self).size);
                assert(bb =~= aa.update(i,row));
                assert((old(self).rows().push(row)).skip(1) =~= aa.skip(i+1)+aa.take(i).push(row));
                if self.next==0 { assert(bb =~= aa.take(i).push(row)); }
                else {
                    assert(bb.skip(i+1) =~= aa.skip(i+1));
                    assert(bb.take(i+1) =~= aa.take(i).push(row));
                }
                assert(b==a.update(i,h));
                assert((old(self).entries().push(h)).skip(1) =~= a.skip(i+1)+a.take(i).push(h));
                if self.next==0 { assert(b =~= a.take(i).push(h)); }
                else {
                    assert(b.skip(i+1) =~= a.skip(i+1));
                    assert(b.take(i+1) =~= a.take(i).push(h));
                }
            }
        }
        Some(slot as u32)
    }

    #[cfg_attr(feature="verify",verus_spec(r => ensures r==self.lookup(slot)))]
    pub(super) fn get(&self, slot: u32) -> Option<u32> {
        self.slots.get(slot as usize).copied()
    }
}

#[cfg_attr(feature="verify",verus_spec(r=>ensures r.valid(),r.entries().len()==0,r.rows().len()==0,
    r.width()==if size<=u32::MAX {size as nat}else{u32::MAX as nat}))]
pub(super) fn empty(size: usize) -> Recent {
    Recent { slots: Vec::new(), size: size.min(u32::MAX as usize) as u32, next: 0 }
}

/// A dense lookup by term id for one side of an equation. Entries default
/// to the sentinel, which cannot name a slot in a u32-sized window.
#[cfg_attr(feature = "verify", verus_verify)]
#[derive(Default)]
pub(super) struct Index(Vec<u32>);

#[cfg(feature = "verify")]
verus! {
impl Index {
    pub(super) closed spec fn at(&self, key: u32) -> u32 {
        if key < self.0@.len() { self.0@[key as int] } else { u32::MAX }
    }
}
}

impl Index {
    #[cfg_attr(feature="verify",verus_spec(r=>ensures r==self.at(key)))]
    pub(super) fn slot(&self, key: u32) -> u32 {
        self.0.get(key as usize).copied().unwrap_or(u32::MAX)
    }

    #[cfg_attr(feature="verify",verus_spec(requires key < terms, ensures
        final(self).at(key)==slot,
        forall|other:u32| other!=key ==> #[trigger] final(self).at(other)==old(self).at(other)
    ))]
    pub(super) fn put(&mut self, key: u32, slot: u32, terms: usize) {
        let i = key as usize;
        if i >= self.0.len() {
            self.0.resize(terms, u32::MAX);
        }
        self.0[i] = slot;
    }
}

#[cfg(all(feature = "verify", verus_keep_ghost))]
#[path = "recent/recall.rs"]
pub(super) mod recall;
