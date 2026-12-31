//! Small containers shared by the kernel and the passes.

use std::any::Any;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::hint::black_box;
use std::ops::Range;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::Ordering::{self, Relaxed};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};
use std::sync::mpsc::{channel, sync_channel, Receiver, Sender, SyncSender};
use std::sync::{Arc, Barrier, Mutex, RwLock, RwLockReadGuard};
use std::thread::{Builder, JoinHandle};

/// A HOLTrace name field extends to the end of the record.
pub fn trace_name(b: &[u8]) -> crate::Result<&str> {
    match std::str::from_utf8(b) {
        Ok("") => Err("a name is missing".into()),
        Ok(s) if b.iter().all(|c| (b' '..=b'~').contains(c)) => Ok(s),
        _ => Err("a name has a character that is not printable ASCII".into()),
    }
}

/// "No such id" in packed tables of ids.
pub const NONE: u32 = u32::MAX;

/// Hashes three words.
#[inline]
pub fn mix(a: u32, b: u32, c: u32) -> u64 {
    mix64(((a as u64) << 32 | b as u64) ^ (c as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
}

/// A bijective 64-bit mixer.
#[inline]
pub fn mix64(mut h: u64) -> u64 {
    h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    h ^= h >> 32;
    h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    h ^ (h >> 32)
}

/// Extends the hash `h` by the word `x`; order matters.
#[inline]
pub fn chain(h: u64, x: u64) -> u64 {
    mix64(h.rotate_left(23) ^ x.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x632B_E59B_D9B4_E019))
}

/// Fast hasher for keys made of integers. It is deterministic, and not
/// meant to resist keys chosen to collide.
#[derive(Default, Clone, Copy)]
pub struct FastHasher(u64);

impl Hasher for FastHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(b as u64);
        }
    }
    fn write_u8(&mut self, x: u8) {
        self.write_u64(x as u64);
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64);
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = chain(self.0, x);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
}

/// Hash map with a fixed hash function. Its iteration order depends on the
/// history of the map only, but sort before letting the order matter.
pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;
pub type FastSet<K> = HashSet<K, BuildHasherDefault<FastHasher>>;

/// Hash table of ids. The caller keeps the values and compares them.
///
/// A slot holds an id and 32 bits of its hash. The position comes from the
/// same 32 bits, so the table can grow without asking for hashes again.
///
/// A large table has many parts, and the first bits of the hash choose one.
/// Each part grows on its own and by a quarter, so the table never needs
/// twice its memory, and seldom has many free slots.
#[derive(Clone)]
pub struct IdTable {
    parts: Vec<Part>,
    /// there are `1 << bits` parts
    bits: u32,
}

/// One thread can add slots while others look for older ones.
struct Part {
    slots: Vec<AtomicU64>,
    used: AtomicUsize,
}

const FREE: u64 = u64::MAX;
/// ids for which one part is enough
const SMALL: usize = 1 << 17;
/// the number of parts of a larger table, as a power of two
const PART_BITS: u32 = 10;

impl Clone for Part {
    fn clone(&self) -> Self {
        let slots = self.slots.iter().map(|s| s.load(Relaxed).into()).collect();
        Part { slots, used: self.used().into() }
    }
}

impl Part {
    fn new(slots: usize) -> Self {
        Part { slots: Self::free(slots), used: 0.into() }
    }

    fn free(slots: usize) -> Vec<AtomicU64> {
        std::iter::repeat_with(|| FREE.into()).take(slots).collect()
    }

    fn used(&self) -> usize {
        self.used.load(Relaxed)
    }

    /// All slots that are in use.
    fn in_use(&self) -> impl Iterator<Item = u64> + '_ {
        self.slots.iter().map(|s| s.load(Relaxed)).filter(|&s| s != FREE)
    }

    /// Where a slot belongs whose first `bits` bits are those of the part.
    #[inline]
    fn at(&self, slot: u64, bits: u32) -> usize {
        // the lower half of a slot is no part of the hash
        let rest = ((slot >> 32) as u32) << bits;
        ((rest as u64 * self.slots.len() as u64) >> 32) as usize
    }

    #[inline]
    fn insert(&mut self, slot: u64, bits: u32) {
        if self.is_full() {
            *self = self.larger(bits);
        }
        self.add(slot, bits);
    }

    /// The same with more free slots.
    fn larger(&self, bits: u32) -> Part {
        let new = Part::new(self.slots.len() + self.slots.len() / 4);
        self.in_use().for_each(|s| new.add(s, bits));
        new
    }

    #[inline]
    fn is_full(&self) -> bool {
        (self.used() + 1) * 4 > self.slots.len() * 3
    }

    /// Only for one thread at a time, and if the part is not full.
    #[inline]
    fn add(&self, slot: u64, bits: u32) {
        self.used.store(self.used() + 1, Relaxed);
        self.place(slot, bits);
    }

    #[inline]
    fn place(&self, slot: u64, bits: u32) {
        let mut at = self.at(slot, bits);
        while self.slots[at].load(Relaxed) != FREE {
            at += 1;
            if at == self.slots.len() {
                at = 0;
            }
        }
        self.slots[at].store(slot, Relaxed);
    }

    #[inline]
    fn find(&self, hash: u64, bits: u32, mut same: impl FnMut(u32) -> bool) -> Option<u32> {
        let mut at = self.at(hash, bits);
        loop {
            let s = self.slots[at].load(Relaxed);
            if s == FREE {
                return None;
            }
            if s >> 32 == hash >> 32 && same(s as u32) {
                return Some(s as u32);
            }
            at += 1;
            if at == self.slots.len() {
                at = 0;
            }
        }
    }
}

impl Default for IdTable {
    fn default() -> Self {
        IdTable { parts: vec![Part::new(1 << 10)], bits: 0 }
    }
}

impl IdTable {
    /// A table for nothing, not even for a question: `find` and `insert`
    /// panic.
    pub(crate) fn missing() -> Self {
        IdTable { parts: vec![], bits: 0 }
    }
    pub(crate) fn is_missing(&self) -> bool {
        self.parts.is_empty()
    }

    #[inline]
    fn part_of(&self, slot: u64) -> usize {
        // two shifts, as there can be 0 bits
        (slot >> 32 << self.bits >> 32) as usize
    }

    /// The id with this hash for which `same` holds.
    #[inline]
    pub fn find(&self, hash: u64, same: impl FnMut(u32) -> bool) -> Option<u32> {
        self.parts[self.part_of(hash)].find(hash, self.bits, same)
    }

    /// Adds an id that is not in the table.
    #[inline]
    pub fn insert(&mut self, hash: u64, id: u32) {
        debug_assert!(id != NONE);
        if self.must_split() {
            self.split();
        }
        let slot = (hash >> 32) << 32 | id as u64;
        let k = self.part_of(slot);
        self.parts[k].insert(slot, self.bits);
    }

    #[inline]
    fn must_split(&self) -> bool {
        self.bits == 0 && self.parts[0].used() == SMALL
    }

    /// Looks at the places for new ids. If several are added at once, that
    /// comes first, because a processor can wait for several cache misses at
    /// the same time if none depends on another.
    fn look_at(&self, hashes: &[u64]) {
        let look = |&h: &u64| {
            let part = &self.parts[self.part_of(h)];
            part.slots[part.at(h, self.bits)].load(Relaxed)
        };
        black_box(hashes.iter().map(look).fold(0, u64::wrapping_add));
    }

    /// Adds ids that are not in the table.
    fn insert_all(&mut self, ids: Range<u32>, hash: impl Fn(u32) -> u64) {
        let mut hashes = [0; 64];
        for at in ids.clone().step_by(hashes.len()) {
            let hashes = &mut hashes[..(ids.end - at).min(64) as usize];
            hashes.iter_mut().zip(at..).for_each(|(h, id)| *h = hash(id));
            self.look_at(hashes);
            hashes.iter().zip(at..).for_each(|(&h, id)| self.insert(h, id));
        }
    }

    fn split(&mut self) {
        let mut new = Self::large(SMALL);
        // If all parts had the same size, all would have to grow at the same
        // time.
        for (k, part) in new.parts.iter_mut().enumerate() {
            let slots = part.slots.len();
            *part = Part::new(slots + slots * k / (4 << PART_BITS));
        }
        let old = std::mem::replace(self, new);
        old.parts.iter().flat_map(Part::in_use).for_each(|s| self.insert(s, s as u32));
    }

    /// An empty table in many parts, for about `n` ids.
    fn large(n: usize) -> Self {
        let slots = (n >> PART_BITS) * 10 / 7 + 16;
        IdTable { parts: vec![Part::new(slots); 1 << PART_BITS], bits: PART_BITS }
    }

    /// The table with the ids `0..n`, which must be different. It finds what
    /// one finds after `n` calls of `insert`.
    pub fn with_ids(n: usize, threads: usize, hash: impl Fn(u32) -> u64 + Sync) -> IdTable {
        let mut table = IdTable::default();
        if n <= SMALL {
            (0..n as u32).for_each(|id| table.insert(hash(id), id));
            return table;
        }
        table = Self::large(n);
        // Several threads sort the ids by their part, and then each one fills
        // other parts. A few ranges at once, because this takes memory, too.
        const RANGE: usize = 1 << 19;
        let ranges: Vec<_> = (0..n).step_by(RANGE).map(|at| at..n.min(at + RANGE)).collect();
        for ranges in ranges.chunks(16) {
            let sorted = in_parallel(threads, ranges.to_vec(), |range| {
                let mut parts = (0..1 << PART_BITS).map(|_| Vec::with_capacity(RANGE >> PART_BITS)).collect::<Vec<_>>();
                for id in range {
                    let slot = (hash(id as u32) >> 32) << 32 | id as u64;
                    parts[(slot >> (64 - PART_BITS)) as usize].push(slot);
                }
                parts
            });
            in_parallel(threads, table.parts.iter_mut().enumerate().collect(), |(k, part)| {
                sorted.iter().flat_map(|parts| &parts[k]).for_each(|&s| part.insert(s, PART_BITS));
            });
        }
        table
    }
}

/// Hash table of ids for a list that grows at its end. Like [`IdTable`], but
/// what is recent is found without a look at the large table, which mostly
/// is a cache miss.
///
/// If a value has a part that was added recently, then so was the value: it
/// is younger than its parts. So a small table of the last ids tells whether
/// the value exists. Nearly all terms that a proof makes have such a part.
///
/// The small table has lists of ids with the same bits of the hash, each
/// with the youngest one first. A list ends at an id that is too old, so
/// nothing has to be removed. The large table gets new ids later, many at
/// once. A background thread can update the large table.
pub struct RecentTable {
    /// missing while there is a helper, which has it
    all: IdTable,
    helper: Option<Helper>,
    /// the ids below this are in `all`
    done: u32,
    /// the ids from this on were in `lists`
    start: u32,
    /// the youngest id for some bits of the hash, or NONE
    first: Vec<u32>,
    /// for the last ids, at their last bits: the hash, and the next older id
    /// in the list
    lists: Vec<[u32; 2]>,
}

/// ids that the small table knows
const RECENT: u32 = 1 << 14;
/// ids to add to the large table at once
const LATER: u32 = RECENT / 2;

impl Default for RecentTable {
    fn default() -> Self {
        Self::of(IdTable::default(), 0)
    }
}

impl RecentTable {
    /// The ids below `n` are in `all`.
    fn of(all: IdTable, n: u32) -> Self {
        RecentTable {
            all,
            helper: None,
            done: n,
            start: n,
            first: vec![NONE; 2 * RECENT as usize],
            lists: vec![[0, NONE]; RECENT as usize],
        }
    }
    /// See [`IdTable::missing`].
    pub(crate) fn missing() -> Self {
        RecentTable { all: IdTable::missing(), helper: None, done: 0, start: 0, first: vec![], lists: vec![] }
    }
    pub(crate) fn is_missing(&self) -> bool {
        self.all.is_missing() && self.helper.is_none()
    }
    /// See [`IdTable::with_ids`].
    pub fn with_ids(n: usize, threads: usize, hash: impl Fn(u32) -> u64 + Sync) -> Self {
        Self::of(IdTable::with_ids(n, threads, hash), n as u32)
    }

    /// The first list and the hash for it. The large table takes the upper
    /// half of the hash, and this one the lower half.
    #[inline]
    fn list(&self, hash: u64) -> (usize, u32) {
        (hash as usize & (self.first.len() - 1), hash as u32)
    }

    /// The id with this hash for which `same` holds, if there are `n` ids.
    /// `part` is an id that is older than this one, or 0 if none is known.
    #[inline]
    pub fn find(&self, hash: u64, n: u32, part: u32, mut same: impl FnMut(u32) -> bool) -> Option<u32> {
        let (list, h) = self.list(hash);
        let oldest = self.start.max(n.saturating_sub(RECENT));
        let mut i = self.first[list];
        while i != NONE && i >= oldest {
            let [other, next] = self.lists[(i % RECENT) as usize];
            if other == h && same(i) {
                return Some(i);
            }
            i = next;
        }
        if part >= oldest {
            return None;
        }
        match &self.helper {
            None => self.all.find(hash, same),
            Some(helper) => helper.find(hash, same),
        }
    }

    /// Adds the next id `id`, which is not in the table. `hash_of` gives the
    /// hash of older ones.
    #[inline]
    pub fn insert(&mut self, hash: u64, id: u32, hash_of: impl Fn(u32) -> u64) {
        let (list, h) = self.list(hash);
        self.lists[(id % RECENT) as usize] = [h, self.first[list]];
        self.first[list] = id;
        match &mut self.helper {
            None if id - self.done == LATER => self.all.insert_all(self.done..id, hash_of),
            Some(helper) if id - self.done >= BATCH => helper.insert_all((self.done..id).map(|i| hash_of(i) >> 32 << 32 | i as u64)),
            _ => return,
        }
        self.done = id;
    }

    /// From now on, another thread fills the large table, if there can be one.
    /// The table finds the same as before.
    pub(crate) fn start_helper(&mut self) {
        if self.is_missing() || self.helper.is_some() {
            return;
        }
        let all = std::mem::replace(&mut self.all, IdTable::missing());
        match Helper::new(all) {
            Ok(helper) => self.helper = Some(helper),
            Err(all) => self.all = all,
        }
    }

    /// Waits for the helper and does without it.
    pub(crate) fn stop_helper(&mut self) {
        if let Some(helper) = self.helper.take() {
            self.all = helper.stop();
        }
    }
}

/// While a helper owns the large table, cloning returns a missing table.
impl Clone for RecentTable {
    fn clone(&self) -> Self {
        match self.helper {
            Some(_) => Self::missing(),
            None => RecentTable { all: self.all.clone(), helper: None, first: self.first.clone(), lists: self.lists.clone(), ..*self },
        }
    }
}

/// ids that a [`Helper`] gets at once
const BATCH: u32 = RECENT / 4;
/// batches that it may not have done when more ids come. Until the next batch
/// is full, the small table knows these ids.
const WAITING: usize = (RECENT / BATCH) as usize - 1;

/// A thread that fills a large table. For a proof with many terms, almost each
/// new id is a cache miss there.
struct Helper {
    /// Only the helper changes it. It needs the table alone when a part must grow.
    table: Arc<RwLock<IdTable>>,
    /// takes slots, and gives the memory back when they are in the table
    send: SyncSender<Vec<u64>>,
    done: Mutex<Receiver<Vec<u64>>>,
    /// batches that are not known to be done
    waiting: usize,
    thread: JoinHandle<()>,
}

const HELPER: &str = "the thread that fills the table is alive";

impl Helper {
    /// Gives the table back if there cannot be another thread.
    fn new(all: IdTable) -> std::result::Result<Self, IdTable> {
        let table = Arc::new(RwLock::new(all));
        let (send, batches) = sync_channel::<Vec<u64>>(WAITING + 1);
        let (ready, done) = channel();
        let shared = table.clone();
        let work = move || {
            for mut slots in batches {
                slots.chunks(64).for_each(|some| Self::fill(&shared, some));
                slots.clear();
                // nobody may want it any more
                let _ = ready.send(slots);
            }
        };
        match Builder::new().spawn(work) {
            Ok(thread) => Ok(Helper { table, send, done: Mutex::new(done), waiting: 0, thread }),
            Err(_) => Err(Self::alone(table)),
        }
    }

    fn fill(shared: &RwLock<IdTable>, slots: &[u64]) {
        let alone = || shared.write().unwrap_or_else(|e| e.into_inner());
        let mut table = read(shared);
        table.look_at(slots);
        for &s in slots {
            if table.must_split() {
                drop(table);
                alone().split();
                table = read(shared);
            }
            let k = table.part_of(s);
            if table.parts[k].is_full() {
                // others can use the old part until the new one is ready
                let larger = table.parts[k].larger(table.bits);
                drop(table);
                let old = std::mem::replace(&mut alone().parts[k], larger);
                drop(old);
                table = read(shared);
            }
            table.parts[k].add(s, table.bits);
        }
    }

    /// The table, if no other thread has it.
    fn alone(table: Arc<RwLock<IdTable>>) -> IdTable {
        Arc::into_inner(table).expect("the thread is over").into_inner().unwrap_or_else(|e| e.into_inner())
    }

    #[inline]
    fn find(&self, hash: u64, same: impl FnMut(u32) -> bool) -> Option<u32> {
        read(&self.table).find(hash, same)
    }

    fn insert_all(&mut self, slots: impl ExactSizeIterator<Item = u64>) {
        // the first time there can be more, and the small table forgets some
        // of them before the next batch
        let most = if slots.len() > BATCH as usize { 0 } else { WAITING };
        let done = self.done.lock().expect(HELPER);
        let mut batch = done.try_recv().inspect(|_| self.waiting -= 1).unwrap_or_default();
        batch.extend(slots);
        self.send.send(batch).expect(HELPER);
        self.waiting += 1;
        while self.waiting > most {
            done.recv().expect(HELPER);
            self.waiting -= 1;
        }
    }

    fn stop(self) -> IdTable {
        drop(self.send);
        self.thread.join().unwrap_or_else(|e| resume_unwind(e));
        Self::alone(self.table)
    }
}

#[inline]
fn read(table: &RwLock<IdTable>) -> RwLockReadGuard<'_, IdTable> {
    table.read().unwrap_or_else(|e| e.into_inner())
}

/// A table id -> id in which most ids have no value. It takes memory only
/// where some have one.
#[derive(Clone, Default)]
pub struct Sparse(Vec<Option<Box<[u32; PAGE]>>>);

const PAGE: usize = 1 << 9;

impl Sparse {
    /// The value, or NONE.
    #[inline]
    pub fn get(&self, i: u32) -> u32 {
        match self.0.get(i as usize / PAGE) {
            Some(Some(page)) => page[i as usize % PAGE],
            _ => NONE,
        }
    }
    pub fn set(&mut self, i: u32, value: u32) {
        let k = i as usize / PAGE;
        if k >= self.0.len() {
            self.0.resize(k + 1, None);
        }
        self.0[k].get_or_insert_with(|| Box::new([NONE; PAGE]))[i as usize % PAGE] = value;
    }
}

/// Memo table (u32, u32) -> u32 that is emptied in constant time.
#[derive(Clone)]
pub struct Memo {
    slots: Vec<[u32; 4]>, // stamp, key, key, value
    used: usize,
    stamp: u32,
}

impl Default for Memo {
    fn default() -> Self {
        Memo { slots: vec![[0; 4]; 1 << 10], used: 0, stamp: 1 }
    }
}

impl Memo {
    pub fn reset(&mut self) {
        self.used = 0;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.slots.fill([0; 4]);
            self.stamp = 1;
        }
    }

    /// The slot of the key, or the free slot where it belongs.
    #[inline]
    fn slot(&self, a: u32, b: u32) -> (usize, bool) {
        let mask = self.slots.len() - 1;
        let mut at = mix(a, b, 7) as usize & mask;
        loop {
            let s = &self.slots[at];
            if s[0] != self.stamp {
                return (at, false);
            }
            if s[1] == a && s[2] == b {
                return (at, true);
            }
            at = (at + 1) & mask;
        }
    }

    #[inline]
    pub fn get(&self, a: u32, b: u32) -> Option<u32> {
        let (at, found) = self.slot(a, b);
        found.then(|| self.slots[at][3])
    }

    #[inline]
    pub fn put(&mut self, a: u32, b: u32, value: u32) {
        if (self.used + 1) * 2 > self.slots.len() {
            let cap = self.slots.len() * 2;
            let old = std::mem::replace(&mut self.slots, vec![[0; 4]; cap]);
            self.used = 0;
            for s in old {
                if s[0] == self.stamp {
                    self.put(s[1], s[2], s[3]);
                }
            }
        }
        let (at, found) = self.slot(a, b);
        self.slots[at] = [self.stamp, a, b, value];
        self.used += !found as usize;
    }
}

/// A set of ids below a bound.
#[derive(Default, Clone)]
pub struct Bits(Vec<u64>);

impl Bits {
    pub fn new(n: usize) -> Self {
        Bits(vec![0; n / 64 + 1])
    }
    #[inline]
    pub fn get(&self, i: u32) -> bool {
        self.0[i as usize / 64] >> (i % 64) & 1 == 1
    }
    #[inline]
    pub fn set(&mut self, i: u32) {
        self.0[i as usize / 64] |= 1 << (i % 64);
    }
    /// Adds `i`; true if it was not in the set.
    #[inline]
    pub fn add(&mut self, i: u32) -> bool {
        let new = !self.get(i);
        self.set(i);
        new
    }
    pub fn count(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }
    /// The elements, smallest first.
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        let bits = |(k, &w): (usize, &u64)| {
            let mut w = w;
            std::iter::from_fn(move || {
                let i = w.trailing_zeros();
                w &= w.wrapping_sub(1);
                (i < 64).then_some(64 * k as u32 + i)
            })
        };
        self.0.iter().enumerate().flat_map(bits)
    }
}

/// `f` of each item, in their order. With several threads, each one takes the
/// next item when it has finished one. `f` must not walk terms or proofs
/// recursively, since the stacks are of the usual size.
pub fn in_parallel<T: Send, R: Send>(threads: usize, items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let threads = threads.min(items.len());
    if threads <= 1 {
        return items.into_iter().map(f).collect();
    }
    let next = Mutex::new(items.into_iter().enumerate());
    let work = || {
        let take = || next.lock().expect("no thread panics here").next();
        std::iter::from_fn(take).map(|(i, x)| (i, f(x))).collect::<Vec<_>>()
    };
    let mut done: Vec<(usize, R)> = std::thread::scope(|s| {
        let others: Vec<_> = (1..threads).map_while(|_| Builder::new().spawn_scoped(s, work).ok()).collect();
        let mut done = work();
        others.into_iter().for_each(|t| done.extend(t.join().unwrap_or_else(|e| resume_unwind(e))));
        done
    });
    done.sort_unstable_by_key(|x| x.0);
    done.into_iter().map(|x| x.1).collect()
}

/// Calls `next` with the result of `f` for each item, in order, while other
/// threads work on the items after it. They stay a few items ahead at most, so
/// not all results are in memory at once. Ends at the first error of `next`.
pub fn in_order<T: Send, R: Send, E>(
    threads: usize,
    items: impl Iterator<Item = T> + Send,
    f: impl Fn(T) -> R + Sync,
    mut next: impl FnMut(R) -> Result<(), E>,
) -> Result<(), E> {
    // who takes an item needs a permit
    let (permit, permits) = channel();
    let source = Mutex::new((permits, items.enumerate()));
    let take = || {
        let mut source = source.lock().ok()?;
        source.0.recv().ok()?;
        source.1.next()
    };
    let (send, results) = channel();
    let work = |send: Sender<(usize, std::thread::Result<R>)>| {
        while let Some((k, x)) = take() {
            let result = catch_unwind(AssertUnwindSafe(|| f(x)));
            if send.send((k, result)).is_err() {
                break;
            }
        }
    };
    std::thread::scope(|s| {
        // dropped at the end, whatever happens, and then the threads end
        let permit = permit;
        let others = (1..threads).map_while(|_| {
            let send = send.clone();
            Builder::new().spawn_scoped(s, || work(send)).ok()
        });
        let others = others.count();
        drop(send);
        if others == 0 {
            loop {
                permit.send(()).expect("the source is here");
                match take() {
                    Some((_, x)) => next(f(x))?,
                    None => return Ok(()),
                }
            }
        }
        (0..2 * others).for_each(|_| permit.send(()).expect("the source is here"));
        let (mut early, mut at) = (BTreeMap::new(), 0);
        for (k, result) in results {
            early.insert(k, result);
            while let Some(result) = early.remove(&at) {
                next(result.unwrap_or_else(|e| resume_unwind(e)))?;
                at += 1;
                permit.send(()).expect("the source is here");
            }
        }
        Ok(())
    })
}

/// The results of both, at the same time if there are several threads. `g`
/// gets a large stack.
pub fn both<A, B: Send>(threads: usize, f: impl FnOnce() -> A, g: impl FnOnce() -> B + Send) -> (A, B) {
    if threads <= 1 {
        return (f(), g());
    }
    // a thread that does not start would take `g` with it
    let g = Mutex::new(Some(g));
    let run = || {
        let g = g.lock().ok().and_then(|mut g| g.take());
        g.expect("nobody else runs it")()
    };
    std::thread::scope(|s| {
        let t = Builder::new().stack_size(STACK).spawn_scoped(s, run);
        let a = f();
        (a, t.map_or_else(|_| run(), |t| t.join().unwrap_or_else(|e| resume_unwind(e))))
    })
}

/// Terms are walked recursively. Untouched stack costs no memory, but the
/// system can refuse it. Then there are fewer threads, not smaller stacks: the
/// calling thread has a large one, and its results are the same.
const STACK: usize = if cfg!(target_pointer_width = "64") { 4 << 30 } else { 64 << 20 };

/// Takes `items` in batches of `size`. Threads call `look` for each item of a
/// batch, with the state as it was before the batch. Then `next` gets the
/// batch and what was found, and may change the state for the batch after
/// it, which is its last argument. It is also called before the first batch.
///
/// Each thread has a working memory, which `memory` makes. `look` must not let
/// a result depend on what is in it. Then the number of threads makes no
/// difference. The stacks are large enough to walk terms recursively.
pub fn in_batches<S: Send + Sync, W, T: Sync, R: Send>(
    threads: usize,
    size: usize,
    items: &[T],
    state: S,
    memory: impl Fn() -> W + Sync,
    look: impl Fn(&S, &mut W, &T) -> R + Sync,
    mut next: impl FnMut(&mut S, &[T], Vec<R>, &[T]),
) -> S {
    // items that a thread takes at once
    let portion = (size / (8 * threads.max(1))).clamp(1, 32);
    let state = RwLock::new(state);
    let batches = Batches {
        batch: RwLock::new(&items[..0]),
        at: AtomicUsize::new(0),
        found: Mutex::new(vec![]),
        panic: Mutex::new(None),
        over: AtomicBool::new(false),
        barrier: RwLock::new(Barrier::new(1)),
    };
    let work = |w: &mut W| {
        let (state, batch) = (state.read().unwrap_or_else(|e| e.into_inner()), *batches.batch.read().unwrap_or_else(|e| e.into_inner()));
        loop {
            let at = batches.at.fetch_add(portion, Ordering::Relaxed);
            let some = &batch[at.min(batch.len())..batch.len().min(at + portion)];
            if some.is_empty() {
                return;
            }
            let found = some.iter().map(|x| look(&state, w, x)).collect::<Vec<R>>();
            batches.found.lock().unwrap_or_else(|e| e.into_inner()).push((at, found));
        }
    };
    std::thread::scope(|s| {
        let mut barrier = batches.barrier.write().expect("not used before");
        let mut started = 1;
        while started < threads {
            let run = || {
                let mut w = memory();
                loop {
                    batches.meet();
                    if batches.over.load(Ordering::Relaxed) {
                        return;
                    }
                    // the others wait for this thread, so it must go on
                    if let Err(e) = catch_unwind(AssertUnwindSafe(|| work(&mut w))) {
                        *batches.panic.lock().unwrap_or_else(|e| e.into_inner()) = Some(e);
                    }
                    batches.meet();
                }
            };
            if Builder::new().stack_size(STACK).spawn_scoped(s, run).is_err() {
                break;
            }
            started += 1;
        }
        *barrier = Barrier::new(started);
        drop(barrier);
        // lets the threads end, also after a panic
        let _over = Over(&batches);
        let mut w = memory();
        let (mut last, mut found) = (&items[..0], vec![]);
        for batch in items.chunks(size).chain([&items[..0]]) {
            next(&mut state.write().unwrap_or_else(|e| e.into_inner()), last, found, batch);
            *batches.batch.write().unwrap_or_else(|e| e.into_inner()) = batch;
            batches.at.store(0, Ordering::Relaxed);
            batches.meet();
            let own = catch_unwind(AssertUnwindSafe(|| work(&mut w)));
            batches.meet();
            let panic = own.err().or_else(|| batches.panic.lock().unwrap_or_else(|e| e.into_inner()).take());
            if let Some(e) = panic {
                resume_unwind(e);
            }
            let mut parts = std::mem::take(&mut *batches.found.lock().unwrap_or_else(|e| e.into_inner()));
            parts.sort_unstable_by_key(|x| x.0);
            (last, found) = (batch, parts.into_iter().flat_map(|x| x.1).collect());
        }
    });
    state.into_inner().unwrap_or_else(|e| e.into_inner())
}

/// What the threads of [`in_batches`] share.
struct Batches<'a, T, R> {
    batch: RwLock<&'a [T]>,
    /// the next item that nobody has taken
    at: AtomicUsize,
    found: Mutex<Vec<(usize, Vec<R>)>>,
    panic: Mutex<Option<Box<dyn Any + Send>>>,
    over: AtomicBool,
    /// All threads meet here before and after each batch. Locked until it is
    /// known how many there are.
    barrier: RwLock<Barrier>,
}

impl<T, R> Batches<'_, T, R> {
    fn meet(&self) {
        self.barrier.read().unwrap_or_else(|e| e.into_inner()).wait();
    }
}

struct Over<'a, 'b, T, R>(&'a Batches<'b, T, R>);

impl<T, R> Drop for Over<'_, '_, T, R> {
    fn drop(&mut self) {
        self.0.over.store(true, Ordering::Relaxed);
        self.0.meet();
    }
}

/// Runs `f` on a thread with a large stack: terms and proofs are walked
/// recursively and can be deep. Untouched stack costs no memory, but Linux
/// refuses a stack that is larger than memory and swap together. Then `f` gets
/// a smaller one. Panics if there is no thread at all.
pub fn with_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    try_with_big_stack(f).expect("cannot start a thread")
}

/// The same, with an error if there is no thread.
pub fn try_with_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> std::io::Result<T> {
    const SMALLEST: usize = 256 << 20;
    let mut size = if cfg!(target_pointer_width = "64") { 16usize << 30 } else { SMALLEST };
    // a thread that does not start would take `f` with it
    let f = Mutex::new(Some(f));
    let run = || {
        let f = f.lock().ok().and_then(|mut f| f.take());
        f.expect("only one thread starts")()
    };
    std::thread::scope(|s| loop {
        match std::thread::Builder::new().stack_size(size).spawn_scoped(s, run) {
            Ok(t) => return Ok(t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))),
            Err(e) if size <= SMALLEST => return Err(e),
            Err(_) => size /= 2,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn id_table_finds_what_was_inserted() {
        let mut t = IdTable::default();
        for i in 0..5000u32 {
            let h = mix(i, 0, 1);
            assert_eq!(t.find(h, |x| x == i), None);
            t.insert(h, i);
        }
        for i in 0..5000u32 {
            assert_eq!(t.find(mix(i, 0, 1), |x| x == i), Some(i));
        }
    }

    #[test]
    fn id_table_from_all_ids() {
        for (n, threads) in [(0, 1), (1000, 2), (100_000, 1), (3_000_000, 3)] {
            // some hashes are equal, and many are near the end of the table
            let hash = |i: u32| if i.is_multiple_of(16) { !0 << 45 } else { mix(i / 2, 0, 1) };
            let hash = |i: u32| if i < 5000 { hash(i) } else { mix(i, 0, 1) };
            let mut t = IdTable::with_ids(n, threads, hash);
            let missing = (0..n as u32).step_by(7).find(|&i| t.find(hash(i), |x| x == i) != Some(i));
            assert_eq!(missing, None);
            assert_eq!(t.find(mix(n as u32, 0, 1), |x| x == n as u32), None);
            let mut u = IdTable::default();
            (0..n as u32).for_each(|i| u.insert(hash(i), i));
            assert_eq!((0..n as u32).step_by(7).find(|&i| u.find(hash(i), |x| x == i) != Some(i)), None);
            let used = |t: &IdTable| t.parts.iter().map(Part::used).sum::<usize>();
            assert_eq!(used(&t), used(&u));
            t.insert(mix(n as u32, 0, 1), n as u32);
            assert_eq!(t.find(mix(n as u32, 0, 1), |x| x == n as u32), Some(n as u32));
        }
    }

    /// Finds each value that exists and no other, whether it is recent or its
    /// parts are, and also in a table that was made for many ids at once.
    #[test]
    fn a_recent_table_finds_the_same() {
        // value i has the part of[i]; many values share one
        let n = 5 * RECENT;
        let of = |i: u32| if i.is_multiple_of(3) { i / 1000 } else { i - 1 - mix(i, 0, 2) as u32 % i.min(2 * RECENT) };
        // some hashes are equal
        let hash = |i: u32, part: u32| if i.is_multiple_of(500) { 7 << 32 } else { mix(i, part, 1) };
        for (start, helper) in [0, 1, RECENT / 3, 3 * RECENT].into_iter().flat_map(|s| [(s, NONE), (s, 5000), (s, 9999)]) {
            let mut t = RecentTable::with_ids(start as usize, 2, |i| hash(i, if i == 0 { 0 } else { of(i) }));
            for i in start.max(1)..n {
                if start == 0 && i == 1 {
                    t.insert(hash(0, 0), 0, |_| unreachable!());
                }
                // a helper comes and goes
                match i % helper {
                    100 => t.start_helper(),
                    4900 => t.stop_helper(),
                    _ => {}
                }
                let h = hash(i, of(i));
                assert_eq!(t.find(h, i, of(i), |x| x == i), None);
                t.insert(h, i, |x| hash(x, if x == 0 { 0 } else { of(x) }));
                for old in [i, i - i.min(LATER), i - i.min(RECENT - 1), i - i.min(RECENT), i / 2, 1] {
                    assert_eq!(t.find(hash(old, of(old)), i + 1, of(old), |x| x == old), Some(old), "{old} of {i}");
                }
            }
            if helper == 9999 {
                t.start_helper();
                assert!(t.clone().is_missing() && !t.is_missing());
            }
            t.stop_helper();
            assert_eq!(t.all.parts.iter().map(Part::used).sum::<usize>() as u32, t.done);
            (1..n).for_each(|i| assert_eq!(t.find(hash(i, of(i)), n, of(i), |x| x == i), Some(i)));
        }
    }

    #[test]
    fn results_come_in_order() {
        for threads in [1, 2, 5] {
            for stop in [0, 7, 100, 200] {
                let (mut seen, ahead) = (vec![], AtomicUsize::new(0));
                let f = |i: usize| {
                    ahead.fetch_max(i, Relaxed);
                    i * i
                };
                let end = in_order(threads, 0..100, f, |x| {
                    seen.push(x);
                    assert!(ahead.load(Relaxed) <= seen.len() + 2 * threads);
                    if seen.len() == stop {
                        Err(stop)
                    } else {
                        Ok(())
                    }
                });
                assert_eq!(end.err(), (1..=100).contains(&stop).then_some(stop));
                assert!(seen.iter().copied().eq((0..100).map(|i| i * i).take(if stop == 0 { 100 } else { stop })));
            }
            let odd = |i: usize| if i == 50 { panic!("50") } else { i };
            assert!(catch_unwind(|| in_order(threads, 0..100, odd, |_| Ok::<_, ()>(()))).is_err());
            assert!(catch_unwind(|| in_order(threads, 0..100, |i| i, |i| if i == 50 { panic!("50") } else { Ok::<_, ()>(()) })).is_err());
        }
    }

    #[test]
    fn a_missing_table_answers_nothing() {
        assert!(catch_unwind(|| IdTable::missing().find(0, |_| true)).is_err());
        assert!(catch_unwind(|| IdTable::missing().insert(0, 0)).is_err());
        assert!(catch_unwind(|| RecentTable::missing().find(0, 1, 0, |_| true)).is_err());
        assert!(catch_unwind(|| RecentTable::missing().insert(0, 0, |_| 0)).is_err());
    }

    #[test]
    fn sparse_tables() {
        let mut t = Sparse::default();
        for i in [5, 100_000, 7, 511, 512] {
            assert_eq!(t.get(i), NONE);
            t.set(i, i + 1);
        }
        t.set(7, 0);
        assert_eq!([5, 6, 7, 511, 512, 100_000, 1 << 30].map(|i| t.get(i)), [6, NONE, 0, 512, 513, 100_001, NONE]);
        assert_eq!(t.0.iter().flatten().count(), 3);
    }

    /// Each batch sees what the ones before it have added, for any number of
    /// threads, and a panic in a thread does not stop the others for ever.
    #[test]
    fn batches_see_earlier_batches() {
        let items: Vec<u64> = (0..1000).collect();
        let run = |threads, bad: u64| {
            let next = |sum: &mut u64, last: &[u64], found: Vec<u64>, next: &[u64]| {
                assert_eq!(last.len(), found.len());
                assert!(next.len() <= 300);
                *sum = found.iter().fold(*sum, |s, x| s.wrapping_mul(3) + x);
            };
            let look = |sum: &u64, calls: &mut u64, x: &u64| {
                *calls += 1;
                assert_ne!(*x, bad);
                sum % 1000 + x
            };
            in_batches(threads, 300, &items, 7, || 0, look, next)
        };
        let one = run(1, 5000);
        assert!((2..5).all(|n| run(n, 5000) == one));
        for (threads, bad) in [(1, 10), (4, 999), (4, 0)] {
            assert!(catch_unwind(|| run(threads, bad)).is_err());
        }
        let bad_next = || in_batches(3, 10, &items, (), || (), |_, _, &x| x, |_, last, _, _| assert!(last.len() < 5));
        assert!(catch_unwind(bad_next).is_err());
    }

    #[test]
    fn memo_forgets_on_reset() {
        let mut m = Memo::default();
        for i in 0..3000 {
            m.put(i, 1, i + 1);
        }
        assert_eq!(m.get(2999, 1), Some(3000));
        assert_eq!(m.get(2999, 0), None);
        m.reset();
        assert_eq!(m.get(2999, 1), None);
    }
}
