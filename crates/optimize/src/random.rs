//! A small random number generator with a fixed sequence, so that the same
//! input always gives the same output.

pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Random(seed)
    }

    /// The next 64 bits (the "splitmix64" step).
    pub fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    /// A number below `n`.
    pub fn below(&mut self, n: u32) -> u32 {
        (((self.bits() >> 32) * n as u64) >> 32) as u32
    }

    pub fn coin(&mut self) -> bool {
        self.bits() & 1 == 1
    }

    /// The items in random order, but in blocks of `size` items that stay
    /// together. If close items use the same parts of the memory, a loop
    /// over them is several times as fast as one in fully random order.
    pub fn shuffle_blocks<T: Copy>(&mut self, items: &[T], size: usize) -> Vec<T> {
        let mut blocks: Vec<&[T]> = items.chunks(size).collect();
        self.shuffle(&mut blocks);
        let mut all = Vec::with_capacity(items.len());
        for b in blocks {
            let from = all.len();
            all.extend_from_slice(b);
            self.shuffle(&mut all[from..]);
        }
        all
    }

    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i as u32 + 1) as usize);
        }
    }
}
