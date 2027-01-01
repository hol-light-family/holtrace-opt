//! Compares the program with the verified checker of `holtrace-opt validate` on all test files.
#![cfg(all(target_arch = "aarch64", target_os = "linux"))]
use std::process::Command;

/// The number after `line ` in a message
fn line(text: &str) -> Option<u64> {
    let (_, rest) = text.split_once("line ")?;
    rest.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

fn compare(path: &std::path::Path) -> bool {
    let run = Command::new(env!("CARGO_BIN_EXE_holtrace-fastcheck")).arg(path).output().unwrap();
    let (out, err) = (String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    let file = std::fs::read(path).unwrap();
    match verify::validate(&file[..], &[]) {
        Ok(valid) => {
            let mut report = vec![];
            valid.write(&[], &mut report).unwrap();
            let report = String::from_utf8_lossy(&report);
            assert_eq!(run.status.code(), Some(0), "{path:?}: {err}");
            assert_eq!(out.lines().last(), report.lines().last(), "{path:?}");
            true
        }
        Err(e) => {
            let message = match e {
                verify::Refusal::Differs(m) | verify::Refusal::Unclear(m) => m,
            };
            assert_eq!(run.status.code(), Some(1), "{path:?}: refused by the verified checker: {message}");
            if let Some(n) = line(&message) {
                assert_eq!(line(&err), Some(n), "{path:?}: {err} / {message}");
            }
            false
        }
    }
}

fn compare_all(directory: &str, extension: &str) {
    let directory = format!("{}/tests/{directory}", env!("CARGO_MANIFEST_DIR"));
    // terms in some files are nested deeply
    let work = move || {
        let mut n = [0, 0];
        for f in std::fs::read_dir(directory).unwrap() {
            let path = f.unwrap().path();
            if path.extension().unwrap() == extension {
                n[compare(&path) as usize] += 1;
            }
        }
        assert!(n[0] > 20 && n[1] > 20, "{n:?}");
    };
    std::thread::scope(|s| std::thread::Builder::new().stack_size(4 << 30).spawn_scoped(s, work).unwrap().join().unwrap());
}

#[test]
fn holtrace_1_files_have_the_same_results() {
    compare_all("v1", "50");
}

#[test]
fn compact_files_have_the_same_results() {
    compare_all("compact", "5c");
}
