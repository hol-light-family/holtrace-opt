//! `holtrace-fastcheck [--print] FILE`: checks a HOLTrace 1 or HOLTrace-c file.
//!
//! The checkers are functions in AArch64 assembly that make no system calls. This program reads the
//! file, chooses the checker by the first line, and writes the output.

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
#[allow(unsafe_code)]
mod aarch64;

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
fn main() {
    use std::io::Write;
    use std::process::exit;

    fn refuse(line: u32, reason: &str) -> ! {
        eprintln!("refused: line {line}: {reason}");
        exit(1)
    }
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (print, name) = match &args[..] {
        [name] if name != "--print" => (false, name),
        [option, name] if option == "--print" => (true, name),
        _ => {
            eprintln!("usage: holtrace-fastcheck [--print] FILE");
            exit(2)
        }
    };
    if !std::arch::is_aarch64_feature_detected!("crc") {
        eprintln!("holtrace-fastcheck: this processor has no CRC32 instructions");
        exit(2)
    }
    let Ok(file) = std::fs::File::open(name) else { refuse(0, "cannot read the file") };
    let Ok(file) = aarch64::read(file) else { refuse(1, "cannot read the file") };
    let Some((status, text)) = aarch64::Checker::of(&file).check(&file, print) else { refuse(0, "not enough memory") };
    if status == 0 {
        let mut stdout = std::io::stdout().lock();
        if stdout.write_all(text).and_then(|()| stdout.flush()).is_err() {
            exit(3);
        }
    } else {
        let _ = std::io::stderr().write_all(text);
    }
    exit(status as i32)
}

#[cfg(not(all(target_arch = "aarch64", target_os = "linux")))]
fn main() {
    eprintln!("holtrace-fastcheck: only for Linux on AArch64; use `holtrace-opt validate`");
    std::process::exit(2)
}
