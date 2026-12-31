//! Takes repeated parts of expressions out as macros.
//!
//! Expressions are trees: a symbol with its operands. This is grammar
//! compression in the manner of TreeRePair: while there is one that pays,
//! take the pair "symbol a with symbol b as its operand number i" that saves
//! most, make it a symbol of its own, and put it in all places. The new
//! symbol has the other operands of a, with those of b at position i, so a
//! macro uses each of its arguments once and in order, and the replayer
//! needs no substitution.
//!
//! The replayed proof does not change, only its text.
#![allow(unexpected_cfgs)]

use super::check_compression::{checked, Candidate as Compressed, Label, Source};
use super::pair::{fuse, omit_last_arguments, unfuse, Pair, Tree};
use crate::format::{digits, Op, Symbol};
use inspect::util::{FastMap, NONE};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
#[cfg(feature = "verify")]
use vstd::prelude::*;

/// Macros have at most this many arguments.
const MAX_ARGUMENTS: u32 = 8;

/// The text of a macro call: `!` and mostly two digits.
const CALL: i64 = 3;

/// A pair of short symbols is not longer than a call. It saves nothing by
/// itself, but it may grow, so if it is frequent it counts a little: this
/// many 16th of a byte for each place.
const SHORT_PAIR_GAIN: i64 = 2;
const SHORT_PAIR_USES: i64 = 8;

#[cfg_attr(feature = "verify", verus_verify)]
struct Node {
    /// NONE for a node that became a part of its parent
    label: u32,
    parent: u32,
    /// the first operand, and the next operand of the same parent
    first: u32,
    next: u32,
}

/// Expressions as trees. The unchanged labels and roots record the input
/// before mining starts to mutate the node labels.
#[cfg_attr(feature = "verify", verus_verify)]
pub struct Forest {
    source: Source,
    plan: Plan,
}

#[cfg_attr(feature = "verify", verus_verify(external_body))]
struct Plan {
    labels: Vec<Label>,
    ids: FastMap<Label, u32>,
    nodes: Vec<Node>,
    /// one for each expression
    roots: Vec<u32>,
    /// symbols that wait for operands
    open: Vec<Open>,
}

#[cfg_attr(feature = "verify", verus_verify)]
struct Open {
    node: u32,
    missing: u32,
    last: u32,
}

#[cfg(feature = "verify")]
verus! {
impl Forest {
    pub(super) closed spec fn input(self) -> Source { self.source }
}
}

impl Default for Forest {
    fn default() -> Self {
        empty_forest()
    }
}

#[cfg_attr(feature="verify",verus_spec(r => ensures r.input().valid(),r.input().all().len()==0,
    r.input().pending==0,r.input().roots.len()==0))]
pub(super) fn empty_forest() -> Forest {
    #[cfg(feature = "verify")]
    proof! { reveal(Source::valid); }
    Forest { source: Source { labels: Vec::new(), ids: Vec::new(), roots: Vec::new(), pending: 0 }, plan: Plan::empty() }
}

impl Forest {
    #[cfg_attr(feature="verify",verus_spec(r => ensures r==self.input().ids.len()))]
    pub(super) fn len(&self) -> usize {
        self.source.ids.len()
    }

    #[cfg_attr(feature="verify",verus_spec(r => ensures r==(n==self.input().roots.len() && self.input().pending==0)))]
    pub(super) fn complete_at(&self, n: usize) -> bool {
        self.source.roots.len() == n && self.source.pending == 0
    }

    #[cfg_attr(feature="verify",verus_spec(r => ensures r ==> self.input().valid()))]
    pub(super) fn valid_input(&self) -> bool {
        self.source.valid_input()
    }

    /// Adds the next symbol in prefix order. After a complete expression, a
    /// new one starts.
    #[cfg_attr(feature="verify",verus_spec(
        requires old(self).input().valid(), old(self).input().ids.len() < u32::MAX
        ensures final(self).input().valid(),
            final(self).input().all()==old(self).input().all().push((symbol.view(),operands as nat)),
            final(self).input().pending==if old(self).input().pending==0 {operands as int} else {old(self).input().pending-1+operands},
            final(self).input().roots@==if old(self).input().pending==0 {
                old(self).input().roots@.push(old(self).input().ids.len() as u32)
            } else {old(self).input().roots@}
    ))]
    pub(super) fn push(&mut self, symbol: Symbol, operands: u32) {
        let descriptor = Label { symbol, operands };
        let hint = self.plan.intern(descriptor, self.source.labels.len() as u32);
        let label = self.source.append(descriptor, hint);
        self.plan.push_node(label, operands);
    }

    /// Finds macros and applies them.
    ///
    /// Cost: about linear in the number of symbols, times the logarithm of
    /// the number of different pairs; some 40 bytes for each symbol.
    #[cfg_attr(feature="verify", verus_spec(r => requires self.input().valid() ensures r.preserves(&self.input())))]
    pub(super) fn compress(self) -> Compressed {
        // The plan may change every node label and choose any macro numbers.
        // Its only connection to the result is the candidate checked below.
        let (candidate, ranks) = self.plan.propose(&self.source);
        checked(&self.source, candidate, &ranks)
    }
}

impl Plan {
    #[cfg_attr(feature = "verify", verus_verify(external_body))]
    fn empty() -> Self {
        Self { labels: Vec::new(), ids: FastMap::default(), nodes: Vec::new(), roots: Vec::new(), open: Vec::new() }
    }

    #[cfg_attr(feature = "verify", verus_verify(external_body))]
    fn intern(&mut self, label: Label, next: u32) -> u32 {
        *self.ids.entry(label).or_insert(next)
    }

    #[cfg_attr(feature = "verify", verus_verify(external_body))]
    fn push_node(&mut self, label: u32, operands: u32) {
        let node = self.nodes.len() as u32;
        let mut parent = NONE;
        if let Some(o) = self.open.last_mut() {
            parent = o.node;
            if o.last == NONE {
                self.nodes[parent as usize].first = node;
            } else {
                self.nodes[o.last as usize].next = node;
            }
            o.last = node;
            o.missing -= 1;
            if o.missing == 0 {
                self.open.pop();
            }
        }
        self.nodes.push(Node { label, parent, first: NONE, next: NONE });
        if operands > 0 {
            self.open.push(Open { node, missing: operands, last: NONE });
        }
    }

    #[cfg_attr(feature = "verify", verus_verify(external_body))]
    fn propose(mut self, original: &Source) -> (Compressed, Vec<u32>) {
        assert!(self.open.is_empty(), "an expression is not complete");
        self.labels.clone_from(&original.labels);
        self.roots.clone_from(&original.roots);
        let mut m = Miner::new(self);
        m.run();
        let mut r = m.finish();
        name_long_symbols(&mut r);
        (Compressed { macros: r.macros, expressions: r.expressions }, r.rank)
    }

    fn operands(&self, node: u32) -> impl Iterator<Item = u32> + '_ {
        let next = |n: u32| (n != NONE).then_some(n);
        std::iter::successors(next(self.nodes[node as usize].first), move |&n| next(self.nodes[n as usize].next))
    }
}

/// The places of a pair: a list through the nodes of its `b`.
struct Places {
    pair: Pair,
    count: u32,
    first: u32,
    last: u32,
}

/// A node's entry in the list of places of the pair with its parent.
#[derive(Clone)]
struct Entry {
    places: u32,
    previous: u32,
    next: u32,
}

struct Miner {
    forest: Plan,
    /// the first labels are plain symbols; label `plain + k` is macro k
    plain: usize,
    macros: Vec<Pair>,
    entries: Vec<Entry>,
    places: Vec<Places>,
    ids: FastMap<Pair, u32>,
    /// the length of the text of each label
    widths: Vec<i64>,
    /// pairs that now occur more than once
    new: Vec<u32>,
}

/// Macros by number with their uses, and the expressions.
struct Result {
    // The creation order strictly decreases at every macro call. An alias
    // introduced for a single ordinary symbol has rank zero.
    rank: Vec<u32>,
    macros: Vec<Vec<Symbol>>,
    uses: Vec<u64>,
    expressions: Vec<Vec<Symbol>>,
}

impl Miner {
    fn new(mut forest: Plan) -> Miner {
        forest.ids = FastMap::default();
        Miner {
            plain: forest.labels.len(),
            macros: vec![],
            entries: vec![Entry { places: NONE, previous: NONE, next: NONE }; forest.nodes.len()],
            places: vec![],
            ids: FastMap::default(),
            widths: forest.labels.iter().map(|l| l.symbol.width() as i64).collect(),
            new: vec![],
            forest,
        }
    }

    /// Enters `node`, operand number `at` of its parent, as a place of the
    /// pair that they form.
    fn enter(&mut self, node: u32, at: u32) {
        let parent = self.forest.nodes[node as usize].parent;
        let pair = Pair { a: self.forest.nodes[parent as usize].label, at, b: self.forest.nodes[node as usize].label };
        let operands = |l: u32| self.forest.labels[l as usize].operands;
        if operands(pair.a) + operands(pair.b) - 1 > MAX_ARGUMENTS {
            return;
        }
        let places = &mut self.places;
        let id = *self.ids.entry(pair).or_insert_with(|| {
            places.push(Places { pair, count: 0, first: NONE, last: NONE });
            places.len() as u32 - 1
        });
        let p = &mut self.places[id as usize];
        p.count += 1;
        if p.count == 2 {
            self.new.push(id);
        }
        self.entries[node as usize] = Entry { places: id, previous: p.last, next: NONE };
        if p.last == NONE {
            p.first = node;
        } else {
            self.entries[p.last as usize].next = node;
        }
        p.last = node;
    }

    fn remove(&mut self, node: u32) {
        let Entry { places, previous, next } = self.entries[node as usize];
        if places == NONE {
            return;
        }
        let p = &mut self.places[places as usize];
        p.count -= 1;
        match previous {
            NONE => p.first = next,
            _ => self.entries[previous as usize].next = next,
        }
        match next {
            NONE => p.last = previous,
            _ => self.entries[next as usize].previous = previous,
        }
        self.entries[node as usize].places = NONE;
    }

    /// 16 times the bytes that are saved if this pair becomes a macro.
    fn gain(&self, id: u32) -> i64 {
        let p = &self.places[id as usize];
        let text = self.widths[p.pair.a as usize] + self.widths[p.pair.b as usize];
        let uses = p.count as i64;
        if text > CALL {
            16 * (uses * (text - CALL) - text - 4)
        } else if uses >= SHORT_PAIR_USES {
            uses * SHORT_PAIR_GAIN
        } else {
            0
        }
    }

    /// Replaces pairs, the best first. The heap can hold old gains: then the
    /// pair goes back with its new one.
    fn run(&mut self) {
        for node in 0..self.forest.nodes.len() as u32 {
            self.enter_operands(node);
        }
        let mut heap = BinaryHeap::new();
        self.add_new(&mut heap);
        while let Some((gain, Reverse(id))) = heap.pop() {
            let now = self.gain(id);
            if now == gain {
                self.replace(id);
                self.add_new(&mut heap);
            } else if now > 0 {
                heap.push((now, Reverse(id)));
            }
        }
    }

    fn add_new(&mut self, heap: &mut BinaryHeap<(i64, Reverse<u32>)>) {
        for id in std::mem::take(&mut self.new) {
            let gain = self.gain(id);
            if gain > 0 {
                heap.push((gain, Reverse(id)));
            }
        }
    }

    fn enter_operands(&mut self, node: u32) {
        let mut x = self.forest.nodes[node as usize].first;
        let mut at = 0;
        while x != NONE {
            self.enter(x, at);
            x = self.forest.nodes[x as usize].next;
            at += 1;
        }
    }

    /// Makes a macro of this pair, and puts it in all places.
    fn replace(&mut self, id: u32) {
        let pair = self.places[id as usize].pair;
        let operands = |l: u32| self.forest.labels[l as usize].operands;
        let operands = operands(pair.a) + operands(pair.b) - 1;
        let label = self.forest.labels.len() as u32;
        self.forest.labels.push(Label { symbol: Symbol::new(Op::Macro, self.macros.len() as u32), operands });
        self.widths.push((self.widths[pair.a as usize] + self.widths[pair.b as usize]).min(CALL));
        self.macros.push(pair);
        loop {
            let node = self.places[id as usize].first;
            if node == NONE {
                break;
            }
            self.merge(node, self.forest.nodes[node as usize].parent, pair.at, label);
        }
    }

    /// Makes `node` a part of its parent, which gets a new label.
    fn merge(&mut self, node: u32, parent: u32, at: u32, label: u32) {
        self.remove(parent);
        let siblings: Vec<u32> = self.forest.operands(parent).collect();
        let inner: Vec<u32> = self.forest.operands(node).collect();
        for &x in siblings.iter().chain(&inner) {
            self.remove(x);
        }
        for &x in &inner {
            self.forest.nodes[x as usize].parent = parent;
        }
        // the operands of the node take its place among those of the parent
        let mut previous = NONE;
        debug_assert_eq!(siblings[at as usize], node);
        for x in fuse(siblings, at as usize, inner) {
            match previous {
                NONE => self.forest.nodes[parent as usize].first = x,
                _ => self.forest.nodes[previous as usize].next = x,
            }
            previous = x;
        }
        match previous {
            NONE => self.forest.nodes[parent as usize].first = NONE,
            _ => self.forest.nodes[previous as usize].next = NONE,
        }
        self.forest.nodes[node as usize].label = NONE;
        self.forest.nodes[parent as usize].label = label;
        let above = self.forest.nodes[parent as usize].parent;
        if above != NONE {
            let at = self.forest.operands(above).take_while(|&x| x != parent).count();
            self.enter(parent, at as u32);
        }
        self.enter_operands(parent);
    }

    /// Decides which macros to keep, and numbers them by their uses. The
    /// others are put back where they were used.
    fn finish(self) -> Result {
        let n = self.macros.len();
        let mut direct = vec![0u64; self.forest.labels.len()];
        for x in &self.forest.nodes {
            if x.label != NONE {
                direct[x.label as usize] += 1;
            }
        }
        let mut kept = vec![true; n];
        let mut uses = direct.clone();
        // the uses of a macro depend on which others are kept
        for _ in 0..4 {
            let mut lengths = self.widths.clone();
            let mut bodies = vec![0; n];
            for (k, pair) in self.macros.iter().enumerate() {
                bodies[k] = lengths[pair.a as usize] + lengths[pair.b as usize];
                lengths[self.plain + k] = if kept[k] { CALL } else { bodies[k] };
            }
            uses.clone_from(&direct);
            for (k, pair) in self.macros.iter().enumerate().rev() {
                let label = self.plain + k;
                let arguments = self.forest.labels[label].operands as i64;
                kept[k] = uses[label] as i64 * (bodies[k] - CALL) > bodies[k] + 2 + arguments / 2;
                let written = if kept[k] { 1 } else { uses[label] };
                uses[pair.a as usize] += written;
                uses[pair.b as usize] += written;
            }
        }
        let mut order: Vec<usize> = (0..n).filter(|&k| kept[k]).collect();
        order.sort_by_key(|&k| Reverse(uses[self.plain + k]));
        let mut numbers = vec![None; n];
        for (number, &k) in order.iter().enumerate() {
            numbers[k] = Some(number as u32);
        }
        let printer = Printer { m: &self, numbers };
        let body = |&k: &usize| {
            let label = self.plain + k;
            let arguments = (0..self.forest.labels[label].operands).map(|_| Tree::Argument).collect();
            let mut out = vec![];
            printer.expand(label as u32, arguments, &mut out);
            // the last arguments just follow the call
            omit_last_arguments(&mut out);
            out
        };
        let expression = |&root: &u32| {
            let mut out = vec![];
            printer.print(Tree::Node(root), &mut out);
            out
        };
        Result {
            rank: order.iter().map(|&k| k as u32 + 1).collect(),
            macros: order.iter().map(body).collect(),
            uses: order.iter().map(|&k| uses[self.plain + k]).collect(),
            expressions: self.forest.roots.iter().map(expression).collect(),
        }
    }
}

struct Printer<'a> {
    m: &'a Miner,
    /// the numbers of the macros that are kept
    numbers: Vec<Option<u32>>,
}

impl Printer<'_> {
    fn print(&self, t: Tree, out: &mut Vec<Symbol>) {
        match t {
            Tree::Argument => out.push(Symbol::new(Op::Argument, 0)),
            Tree::Call(label, operands) => self.call(label, operands, out),
            Tree::Node(n) => {
                let operands = self.m.forest.operands(n).map(Tree::Node).collect();
                self.call(self.m.forest.nodes[n as usize].label, operands, out);
            }
        }
    }

    fn call(&self, label: u32, operands: Vec<Tree>, out: &mut Vec<Symbol>) {
        let symbol = match (label as usize).checked_sub(self.m.plain) {
            None => self.m.forest.labels[label as usize].symbol,
            Some(k) => match self.numbers[k] {
                Some(number) => Symbol::new(Op::Macro, number),
                None => return self.expand(label, operands, out),
            },
        };
        out.push(symbol);
        for t in operands {
            self.print(t, out);
        }
    }

    /// Prints the two parts of a macro in place of its call.
    fn expand(&self, label: u32, operands: Vec<Tree>, out: &mut Vec<Symbol>) {
        let pair = self.m.macros[label as usize - self.m.plain];
        let inner = self.m.forest.labels[pair.b as usize].operands as usize;
        self.call(pair.a, unfuse(pair, operands, inner), out);
    }
}

/// Gives symbols with long numbers that occur often a macro of their own.
/// All macros are numbered by their uses, so each new one makes the numbers
/// of rarer ones longer: this looks for a good choice by a few rounds of
/// deciding each symbol, given the choice for the others.
fn name_long_symbols(r: &mut Result) {
    let mut count: FastMap<Symbol, u64> = FastMap::default();
    for &s in r.macros.iter().chain(&r.expressions).flatten() {
        if s.op != Op::Macro && s.width() > 2 {
            *count.entry(s).or_default() += 1;
        }
    }
    let mut candidates: Vec<(Symbol, u64)> = count.into_iter().filter(|c| c.1 > 2).collect();
    candidates.sort_by_key(|&(s, uses)| (Reverse(uses), s));

    let size = |rank: usize| digits(rank as u32) as i64;
    let mut chosen = vec![false; candidates.len()];
    let mut best: Option<(i64, Vec<bool>)> = None;
    for _ in 0..12 {
        // the uses of all macros, most frequent first
        let mut uses = r.uses.clone();
        uses.extend(candidates.iter().zip(&chosen).filter(|x| *x.1).map(|x| x.0 .1));
        uses.sort_unstable_by_key(|&n| Reverse(n));
        let numbers: i64 = uses.iter().enumerate().map(|(rank, &n)| n as i64 * size(rank)).sum();
        let symbols = candidates.iter().zip(&chosen).map(|(&(s, n), &is_chosen)| match is_chosen {
            true => s.width() as i64 + 2 + n as i64,
            false => n as i64 * s.width() as i64,
        });
        let total = numbers + symbols.sum::<i64>();
        if best.as_ref().is_none_or(|b| total < b.0) {
            best = Some((total, chosen.clone()));
        }
        // one more macro at a rank moves one macro over each later limit
        // between numbers of different length
        let limits: Vec<usize> = (1..uses.len()).filter(|&rank| size(rank) != size(rank - 1)).collect();
        for (&(s, n), is_chosen) in candidates.iter().zip(&mut chosen) {
            let rank = uses.partition_point(|&x| x > n);
            let moved = if *is_chosen { 0 } else { limits.iter().filter(|&&l| l > rank).map(|&l| uses[l - 1] as i64).sum() };
            let width = s.width() as i64;
            *is_chosen = n as i64 * (width - 1 - size(rank)) > width + 2 + moved;
        }
    }

    // number all macros again
    let (_, chosen) = best.unwrap_or_default();
    let mut all: Vec<(u64, Vec<Symbol>, Symbol)> = vec![];
    for (k, (&uses, body)) in r.uses.iter().zip(std::mem::take(&mut r.macros)).enumerate() {
        all.push((uses, body, Symbol::new(Op::Macro, k as u32)));
    }
    all.extend(candidates.iter().zip(chosen).filter(|x| x.1).map(|(&(s, uses), _)| (uses, vec![s], s)));
    all.sort_by_key(|x| Reverse(x.0));
    let names: FastMap<Symbol, Symbol> = all.iter().zip(0..).map(|(x, n)| (x.2, Symbol::new(Op::Macro, n))).collect();
    let rename = |body: &mut Vec<Symbol>| {
        for s in body {
            if let Some(&name) = names.get(s) {
                *s = name;
            }
        }
    };
    r.expressions.iter_mut().for_each(rename);
    let old_rank = std::mem::take(&mut r.rank);
    for (_, mut body, old) in all {
        r.rank.push(if old.op == Op::Macro { old_rank[old.number as usize] } else { 0 });
        // the macro for a symbol contains just this symbol
        if old.op == Op::Macro {
            rename(&mut body);
        }
        r.macros.push(body);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// In these tests a symbol tells its number of operands.
    fn operands(s: Symbol) -> u32 {
        s.number % 4
    }

    /// Reads symbols and puts macros in, as the replayer does.
    struct Reader<'a> {
        macros: &'a [Vec<Symbol>],
        text: &'a [Symbol],
        calls: Vec<&'a [Symbol]>,
    }

    impl<'a> Reader<'a> {
        fn next(&mut self) -> Symbol {
            loop {
                let s = match self.calls.last_mut() {
                    None => take(&mut self.text).unwrap(),
                    Some(body) => match take(body) {
                        Some(s) => s,
                        None => {
                            self.calls.pop();
                            continue;
                        }
                    },
                };
                if s.op != Op::Macro {
                    return s;
                }
                self.calls.push(&self.macros[s.number as usize]);
            }
        }
        fn expression(&mut self, out: &mut Vec<Symbol>) {
            let s = self.next();
            if s.op == Op::Argument {
                let call = self.calls.pop().unwrap();
                self.expression(out);
                self.calls.push(call);
                return;
            }
            out.push(s);
            for _ in 0..operands(s) {
                self.expression(out);
            }
        }
    }

    fn take(text: &mut &[Symbol]) -> Option<Symbol> {
        let (&s, rest) = text.split_first()?;
        *text = rest;
        Some(s)
    }

    #[test]
    fn expressions_are_the_same_with_macros_put_in() {
        for seed in 0..50u64 {
            let mut random = seed;
            let mut next = |n: u64| {
                random = chain_hash(random);
                random % n
            };
            // random trees of few symbols, so that parts repeat
            let mut forest = Forest::default();
            let mut texts = vec![];
            for _ in 0..20 {
                let mut text = vec![];
                let mut missing = 1;
                while missing > 0 {
                    let number = if text.len() > 200 { 4 * next(3) } else { next(12) * 1000 + next(4) } as u32;
                    let s = Symbol::new(Op::Term, number);
                    missing += operands(s) as usize;
                    missing -= 1;
                    forest.push(s, operands(s));
                    text.push(s);
                }
                texts.push(text);
            }
            let c = forest.compress();
            assert_eq!(c.expressions.len(), texts.len());
            for (short, long) in c.expressions.iter().zip(&texts) {
                let mut r = Reader { macros: &c.macros, text: short, calls: vec![] };
                let mut out = vec![];
                r.expression(&mut out);
                assert_eq!(&out, long);
                assert!(r.text.is_empty() && r.calls.iter().all(|c| c.is_empty()));
            }
            let size = |v: &[Vec<Symbol>]| v.iter().flatten().map(|s| s.width() + 1).sum::<usize>();
            assert!(size(&c.expressions) + size(&c.macros) < size(&texts));
        }
    }

    fn chain_hash(x: u64) -> u64 {
        inspect::util::mix64(x.wrapping_add(0x9E37_79B9_7F4A_7C15))
    }
}
