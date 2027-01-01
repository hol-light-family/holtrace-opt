//! The calls into the assembly, and the memory for them.
use std::ffi::{c_int, c_void};
use std::fs::File;
use std::io::Read;

include!(concat!(env!("OUT_DIR"), "/layout.rs"));

/// Room for the output. The checkers refuse a file that needs more.
const OUT_SIZE: usize = 1 << 37;
/// Huge pages are at multiples of this.
const HUGE_PAGE: usize = 1 << 21;
/// Files from this size on use huge pages.
const HUGE_FILE: usize = 1 << 18;
const MADV_HUGEPAGE: c_int = 14;

#[repr(C)]
struct Outcome {
    status: u64,
    length: u64,
}

/// `check(file, size, work, worksize, out, outsize, flags)`, see `aarch64/*/check.S`
type Check = unsafe extern "C" fn(*const u8, u64, *mut u8, u64, *mut u8, u64, u64) -> Outcome;

extern "C" {
    fn holtrace_1_check(file: *const u8, size: u64, work: *mut u8, worksize: u64, out: *mut u8, outsize: u64, flags: u64) -> Outcome;
    fn holtrace_c_check(file: *const u8, size: u64, work: *mut u8, worksize: u64, out: *mut u8, outsize: u64, flags: u64) -> Outcome;
    fn mmap(addr: *mut c_void, length: usize, prot: c_int, flags: c_int, fd: c_int, offset: i64) -> *mut c_void;
    fn madvise(addr: *mut c_void, length: usize, advice: c_int) -> c_int;
}

pub struct Checker {
    run: Check,
    work_size: usize,
    /// The tables from this offset on gain from huge pages.
    work_huge: usize,
}

/// For HOLTrace 1, with and without claims
static V1: Checker = Checker { run: holtrace_1_check, work_size: V1_WORK_SIZE, work_huge: V1_WORK_HUGE };
/// For HOLTrace-c
static COMPACT: Checker = Checker { run: holtrace_c_check, work_size: COMPACT_WORK_SIZE, work_huge: COMPACT_WORK_HUGE };

impl Checker {
    /// The checker for a file. That for HOLTrace 1 refuses files with an unknown first line.
    pub fn of(file: &[u8]) -> &'static Checker {
        if file.starts_with(b"HOLTrace-c") {
            &COMPACT
        } else {
            &V1
        }
    }

    /// Status and output for a file, or `None` without enough memory. The memory is never released,
    /// because the program ends after one file.
    pub fn check(&self, file: &[u8], print: bool) -> Option<(u64, &'static [u8])> {
        let work = self.reserve(file.len() >= HUGE_FILE)?;
        // SAFETY: the function reads `file`, reads and writes `work_size` bytes from `work`, writes
        // at most OUT_SIZE bytes behind them, and keeps to the calling convention. It wrote the
        // first `length` bytes of the output.
        unsafe {
            let out = work.add(self.work_size);
            let r = (self.run)(file.as_ptr(), file.len() as u64, work, self.work_size as u64, out, OUT_SIZE as u64, print as u64);
            Some((r.status, std::slice::from_raw_parts(out, r.length as usize)))
        }
    }

    /// Reserves memory for the work area and the output. Only pages that are used cost memory.
    /// Returns the start of the work area; the output follows it.
    fn reserve(&self, huge: bool) -> Option<*mut u8> {
        const PROT_READ_WRITE: c_int = 3;
        const MAP_PRIVATE_ANONYMOUS_NORESERVE: c_int = 0x4022;
        let size = HUGE_PAGE + self.work_size + OUT_SIZE;
        // SAFETY: a new mapping, whose address is chosen by the kernel, and calls that only concern
        // parts of it.
        unsafe {
            let map = mmap(std::ptr::null_mut(), size, PROT_READ_WRITE, MAP_PRIVATE_ANONYMOUS_NORESERVE, -1, 0);
            if map as isize == -1 {
                return None;
            }
            let work = map.add((map as usize).wrapping_neg() % HUGE_PAGE);
            if huge {
                madvise(work.add(self.work_huge), self.work_size - self.work_huge, MADV_HUGEPAGE);
                // only a hint
            }
            Some(work.cast())
        }
    }
}

/// Reads a file into memory with huge pages, which saves most of the page faults.
pub fn read(mut file: File) -> std::io::Result<Vec<u8>> {
    let size = file.metadata()?.len() as usize;
    let mut bytes = Vec::with_capacity(size.saturating_add(1));
    let start = bytes.as_mut_ptr() as usize;
    let first = start.next_multiple_of(HUGE_PAGE);
    let end = (start + bytes.capacity()) & !(HUGE_PAGE - 1);
    if first < end {
        // SAFETY: this part belongs to the vector, and the call does not change what it holds.
        unsafe { madvise(first as *mut c_void, end - first, MADV_HUGEPAGE) }; // only a hint
    }
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests;
