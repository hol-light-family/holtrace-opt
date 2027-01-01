//! Tests of the calls: many in one process, with a work area that is not cleared.
use super::*;
use std::path::PathBuf;

/// A checker, the directory of its sources and test files, and a valid file with some output
struct Tested {
    checker: &'static Checker,
    name: &'static str,
    example: &'static str,
}

const ALL: [Tested; 2] =
    [Tested { checker: &V1, name: "v1", example: "definitions.50" }, Tested { checker: &COMPACT, name: "compact", example: "num.5c" }];

impl Tested {
    fn path(&self, file: &str) -> PathBuf {
        PathBuf::from(format!("{}/tests/{}/{file}", env!("CARGO_MANIFEST_DIR"), self.name))
    }

    fn files(&self) -> Vec<PathBuf> {
        let mut v: Vec<_> = std::fs::read_dir(self.path("")).unwrap().map(|f| f.unwrap().path()).collect();
        v.retain(|p| p.extension().unwrap() != "out");
        v.sort();
        assert!(v.len() > 150);
        v
    }

    fn example(&self) -> Vec<u8> {
        std::fs::read(self.path(self.example)).unwrap()
    }

    /// The offsets in `layout.h` with names that start with `prefix`
    fn offsets(&self, prefix: &str) -> Vec<usize> {
        let path = format!("{}/aarch64/{}/layout.h", env!("CARGO_MANIFEST_DIR"), self.name);
        let layout = std::fs::read_to_string(path).unwrap();
        let lines = layout.lines().filter_map(|l| l.strip_prefix("#define ")).filter(|l| l.starts_with(prefix));
        lines.map(|l| usize::from_str_radix(l.split_whitespace().nth(1).unwrap().trim_start_matches("0x"), 16).unwrap()).collect()
    }
}

/// A work area with the output behind it
struct Memory {
    checker: &'static Checker,
    work: *mut u8,
}

impl Drop for Memory {
    fn drop(&mut self) {
        extern "C" {
            fn munmap(addr: *mut c_void, length: usize) -> c_int;
        }
        // SAFETY: the mapping of `reserve` contains this part, and nothing refers to it any more
        assert_eq!(unsafe { munmap(self.work.cast(), self.checker.work_size + OUT_SIZE) }, 0);
    }
}

impl Memory {
    fn new(t: &Tested) -> Memory {
        Memory { checker: t.checker, work: t.checker.reserve(false).unwrap() }
    }

    fn out(&self) -> *mut u8 {
        // SAFETY: inside of the mapping
        unsafe { self.work.add(self.checker.work_size) }
    }

    fn check(&self, file: &[u8], outsize: usize) -> (u64, Vec<u8>) {
        // SAFETY: as in `Checker::check`; the checker does not rely on the contents of the work area
        unsafe {
            let size = self.checker.work_size as u64;
            let r = (self.checker.run)(file.as_ptr(), file.len() as u64, self.work, size, self.out(), outsize as u64, 1);
            assert!(r.length <= outsize as u64);
            (r.status, std::slice::from_raw_parts(self.out(), r.length as usize).to_vec())
        }
    }
}

#[test]
fn contents_of_the_work_area_do_not_matter() {
    for t in &ALL {
        let used = Memory::new(t);
        let parts = t.offsets("O_");
        for (i, name) in t.files().iter().enumerate() {
            let file = std::fs::read(name).unwrap();
            let expected = Memory::new(t).check(&file, OUT_SIZE);
            assert_eq!(used.check(&file, OUT_SIZE), expected, "{name:?} after another file");
            for offset in &parts {
                // SAFETY: the start of a part of the work area
                unsafe { used.work.add(*offset).write_bytes([0xff, 0x01, 0xa5][i % 3], 1 << 20) }
            }
            assert_eq!(used.check(&file, OUT_SIZE), expected, "{name:?} with a work area full of other data");
            assert_eq!(used.check(&file, OUT_SIZE), expected, "{name:?} again");
        }
    }
}

/// In these files, goals do not fit the theorem that is used as a rule. The expected results agree
/// with `holtrace-opt`.
#[test]
fn rules_with_other_goals_prove_only_instances() {
    let t = &ALL[1];
    let m = Memory::new(t);
    let files: Vec<_> = t.files().into_iter().filter(|p| p.with_extension("out").exists()).collect();
    assert!(files.len() >= 17);
    for name in files {
        let expected = std::fs::read_to_string(name.with_extension("out")).unwrap();
        let (_, text) = m.check(&std::fs::read(&name).unwrap(), OUT_SIZE);
        assert_eq!(String::from_utf8_lossy(&text), expected, "{name:?}");
    }
}

/// Offset 0 of the plans means that a theorem has none, but its key is read.
#[test]
fn an_old_plan_at_offset_0_is_not_used() {
    let t = &ALL[1];
    let file = std::fs::read(t.path("unsound-left-only.5c")).unwrap();
    let m = Memory::new(t);
    let expected = m.check(&file, OUT_SIZE);
    // SAFETY: inside of the work area. The first plan is at offset 64 and starts with its key.
    unsafe {
        let plan = m.work.add(t.offsets("O_PLANS")[0]);
        assert!(std::slice::from_raw_parts(plan.add(64), 4).iter().any(|&b| b != 0));
        plan.write_bytes(0, 64);
        plan.copy_from(plan.add(64), 16);
    }
    assert_eq!(m.check(&file, OUT_SIZE), expected);
}

/// The address of a type definition 2^32 - 1 places back is negative if the work area is at a low address.
#[test]
fn references_before_a_low_work_area_are_refused() {
    let checker = &V1;
    let low = HUGE_PAGE as *mut c_void;
    // SAFETY: a new mapping. The address is only a hint, so it replaces no other one.
    let map = unsafe { mmap(low, checker.work_size + OUT_SIZE, 3, 0x4022, -1, 0) };
    assert_eq!(map, low, "no room at low addresses");
    let m = Memory { checker, work: map.cast() };
    let (status, text) = m.check(b"HOLTrace 1\nD-3VVVVVV\n", OUT_SIZE);
    assert_eq!((status, String::from_utf8_lossy(&text)), (1, "refused: line 2: reference to nothing\n".into()));
}

#[test]
fn a_full_output_buffer_is_refused() {
    for t in &ALL {
        let m = Memory::new(t);
        let file = t.example();
        let (status, full) = m.check(&file, OUT_SIZE);
        assert_eq!(status, 0);
        for size in 256..full.len() + 3 {
            // SAFETY: inside of the output area
            let end = unsafe { std::slice::from_raw_parts_mut(m.out().add(size), 64) };
            end.fill(0x5a);
            let (status, text) = m.check(&file, size);
            assert!(end.iter().all(|&b| b == 0x5a));
            if size < full.len() {
                assert_eq!(status, 1);
                assert!(text.ends_with(b"limit reached: too much output\n"));
            } else {
                assert_eq!((status, text), (0, full.clone()));
            }
        }
    }
}

#[test]
fn bad_arguments_are_refused_without_writing() {
    for t in &ALL {
        let m = Memory::new(t);
        let file = t.example();
        let size = t.checker.work_size;
        for (shift, worksize, outsize) in [(0, size - 1, 1 << 20), (0, 0, 1 << 20), (0, 4096, 1 << 20), (16, size, 1 << 20), (0, size, 255)]
        {
            // SAFETY: the function returns before it uses the areas; they are valid anyway
            let r = unsafe { (t.checker.run)(file.as_ptr(), file.len() as u64, m.work.add(shift), worksize as u64, m.out(), outsize, 0) };
            assert_eq!((r.status, r.length), (2, 0));
        }
        // SAFETY: inside of the mapping
        unsafe {
            assert!(std::slice::from_raw_parts(m.work, 1 << 16).iter().all(|&b| b == 0));
            assert_eq!(*m.out(), 0);
        }
    }
}

// x0 to x6 as for a checker, x7 = the checker, and on the stack the place for 13 words: the registers
// that a function has to keep, after the call
std::arch::global_asm!(
    ".text",
    ".globl fastcheck_call_and_compare",
    "fastcheck_call_and_compare:",
    "ldr x9, [sp]",
    "stp x29, x30, [sp, #-176]!",
    "stp x19, x20, [sp, #16]",
    "stp x21, x22, [sp, #32]",
    "stp x23, x24, [sp, #48]",
    "stp x25, x26, [sp, #64]",
    "stp x27, x28, [sp, #80]",
    "stp d8, d9, [sp, #96]",
    "stp d14, d15, [sp, #112]",
    "str x9, [sp, #128]",
    "mov x19, #19",
    "mov x20, #20",
    "mov x21, #21",
    "mov x22, #22",
    "mov x23, #23",
    "mov x24, #24",
    "mov x25, #25",
    "mov x26, #26",
    "mov x27, #27",
    "mov x28, #28",
    "mov x29, #29",
    "fmov d8, x19",
    "fmov d15, x20",
    "blr x7",
    "ldr x7, [sp, #128]", // sp is right, or this fails
    "stp x19, x20, [x7]",
    "stp x21, x22, [x7, #16]",
    "stp x23, x24, [x7, #32]",
    "stp x25, x26, [x7, #48]",
    "stp x27, x28, [x7, #64]",
    "str x29, [x7, #80]",
    "stp d8, d15, [x7, #88]",
    "ldp d8, d9, [sp, #96]",
    "ldp d14, d15, [sp, #112]",
    "ldp x19, x20, [sp, #16]",
    "ldp x21, x22, [sp, #32]",
    "ldp x23, x24, [sp, #48]",
    "ldp x25, x26, [sp, #64]",
    "ldp x27, x28, [sp, #80]",
    "ldp x29, x30, [sp], #176",
    "ret",
);

extern "C" {
    #[allow(clippy::too_many_arguments)]
    fn fastcheck_call_and_compare(
        file: *const u8,
        size: u64,
        work: *mut u8,
        worksize: u64,
        out: *mut u8,
        outsize: u64,
        flags: u64,
        checker: Check,
        registers: *mut u64,
    ) -> Outcome;
}

#[test]
fn registers_of_the_caller_are_kept() {
    for t in &ALL {
        let m = Memory::new(t);
        let worksize = t.checker.work_size as u64;
        for name in t.files() {
            let file = std::fs::read(name).unwrap();
            let mut r = [0; 13];
            let (start, size) = (file.as_ptr(), file.len() as u64);
            // SAFETY: as in `Checker::check`, and `registers` has room for 13 words
            unsafe {
                fastcheck_call_and_compare(start, size, m.work, worksize, m.out(), OUT_SIZE as u64, 0, t.checker.run, r.as_mut_ptr())
            };
            assert_eq!(r, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 19, 20]);
        }
    }
}
