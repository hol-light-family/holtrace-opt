//! A filter for consecutive blocks of theorem occurrences.
//! An unset bit rules out the whole block. A set bit still needs a term check.
use std::collections::VecDeque;
use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

pub(super) struct Shapes {
    blocks: VecDeque<[u64; 8]>,
    front: usize,
}

pub(crate) open spec fn signature(hash: u64, left: bool) -> u16 {
    ((hash ^ if left { 0x9377_9b99_f449_19cdu64 } else { 0 }) & 511) as u16
}

pub(crate) fn sign(hash: u64, left: bool) -> (r: u16)
    ensures r == signature(hash, left), r < 512
{
    let salt = if left { 0x9377_9b99_f449_19cdu64 } else { 0 };
    let r = ((hash ^ salt) & 511) as u16;
    assert(r < 512) by (bit_vector) requires r == ((hash ^ salt) & 511) as u16;
    r
}

spec fn mask(s: u16) -> u64 { 1u64 << ((s % 64) as u64) }
spec fn has(b: [u64; 8], s: u16) -> bool {
    s < 512 && b@[(s as int / 64)] & mask(s) != 0
}

fn add_bit(block: &mut [u64; 8], s: u16)
    requires s < 512,
    ensures has(*final(block), s),
        forall|p: u16| has(*old(block), p) ==> #[trigger] has(*final(block), p)
{
    let at = (s / 64) as usize;
    let shift = (s % 64) as u64;
    let bit = 1u64 << shift;
    let prior = block[at];
    block[at] = prior | bit;
    proof {
        assert(bit != 0) by (bit_vector) requires bit == 1u64 << shift, shift < 64;
        assert((prior | bit) & bit == bit) by (bit_vector);
        assert forall|p: u16| has(*old(block), p) implies #[trigger] has(*block, p) by {
            let w = p as int / 64;
            let q = mask(p);
            if w == at {
                assert((prior | bit) & q != 0) by (bit_vector) requires prior & q != 0;
            }
        }
    }
}

fn has_bit(block: &[u64; 8], s: u16) -> (r: bool)
    requires s < 512
    ensures r == has(*block, s)
{
    block[(s / 64) as usize] & (1u64 << (s % 64) as u64) != 0
}

fn address(i: usize, front: usize) -> (r: (usize, usize))
    requires front < 128,
    ensures r.0 == (i as int + front) / 128, r.1 == (i as int + front) % 128,
        r.1 < 128,
{
    let low = i % 128 + front;
    let hi = i / 128 + low / 128;
    proof {
        lemma_fundamental_div_mod(i as int, 128);
        lemma_fundamental_div_mod(low as int, 128);
        lemma_fundamental_div_mod_converse(i as int + front, 128, hi as int, (low % 128) as int);
    }
    (hi,low % 128)
}

impl Shapes {
    pub(super) closed spec fn valid(&self, rows: Seq<u16>) -> bool {
        &&& self.front < 128
        &&& self.blocks@.len() == (self.front + rows.len() + 127) / 128
        &&& forall|i: int| 0 <= i < rows.len() ==>
            has(self.blocks@[(self.front + i) / 128], #[trigger] rows[i])
    }

    pub(super) fn new() -> (r: Self)
        ensures r.valid(seq![])
    {
        Self { blocks: VecDeque::new(), front: 0 }
    }

    #[verifier::spinoff_prover]
    pub(super) fn push(&mut self, s: u16, Ghost(rows): Ghost<Seq<u16>>, len: usize)
        requires old(self).valid(rows), len == rows.len(), s < 512,
        ensures final(self).valid(rows.push(s)),
    {
        let (block, inside) = address(len, self.front);
        proof { vstd::std_specs::vecdeque::axiom_spec_len(&self.blocks); }
        if inside == 0 {
            assert(block == self.blocks@.len()) by {
                lemma_fundamental_div_mod(len as int + self.front, 128);
            }
            self.blocks.push_back([0u64;8]);
        }
        proof {
            lemma_fundamental_div_mod(len as int + self.front, 128);
        }
        assert(block < self.blocks@.len());
        add_bit(&mut self.blocks[block], s);
        proof {
            assert forall|i: int| 0 <= i < rows.len()+1 implies
                has(self.blocks@[(self.front+i)/128], #[trigger] rows.push(s)[i])
            by {
                if i < rows.len() {
                    let b = (self.front+i)/128;
                    assert(b < old(self).blocks@.len()) by {
                        lemma_div_is_ordered(self.front + i, self.front + len as int + 127, 128);
                        lemma_fundamental_div_mod(self.front + len as int, 128);
                    }
                    assert(has(old(self).blocks@[b],rows[i]));
                } else {
                    assert(i == len);
                }
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(super) fn pop(&mut self, Ghost(rows): Ghost<Seq<u16>>)
        requires old(self).valid(rows), rows.len() > 0,
        ensures final(self).valid(rows.skip(1))
    {
        self.front += 1;
        if self.front == 128 {
            assert(self.blocks@.len() > 0);
            self.blocks.pop_front();
            self.front = 0;
        }
        proof {
            assert forall|i: int| 0 <= i < rows.len()-1 implies
                has(self.blocks@[(self.front+i)/128], #[trigger] rows.skip(1)[i])
            by {
                let before = (old(self).front + i + 1)/128;
                if old(self).front == 127 {
                    assert(before == i/128 + 1) by {
                        lemma_fundamental_div_mod(i, 128);
                    }
                }
                assert(has(old(self).blocks@[before], rows[i+1]));
            }
        }
    }

    /// The start of a block that cannot contain the requested signature.
    pub(super) fn skip(&self, i: usize, s: u16, Ghost(rows): Ghost<Seq<u16>>)
        -> (r: Option<usize>)
        requires self.valid(rows), i < rows.len(), s < 512,
        ensures r matches Some(k) ==> k <= i &&
            forall|j: int| k <= j <= i ==> #[trigger] rows[j] != s
    {
        let (block, within) = address(i, self.front);
        proof {
            lemma_fundamental_div_mod(i as int + self.front,128);
            lemma_div_is_ordered(i as int+self.front+128, self.front+rows.len()+127, 128);
        }
        assert(block < self.blocks@.len());
        if has_bit(&self.blocks[block], s) { return None; }
        let first = i.saturating_sub(within);
        proof {
            assert forall|j: int| first <= j <= i implies #[trigger] rows[j] != s by {
                assert((self.front+j)/128 == block) by {
                    lemma_fundamental_div_mod(self.front+j,128);
                }
                assert(has(self.blocks@[block as int], rows[j]));
            }
        }
        Some(first)
    }
}

}
