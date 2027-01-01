//! Assembles the checkers for Linux on AArch64, and takes the sizes of their work areas from `layout.h`.
use std::env::var;
use std::path::Path;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=aarch64");
    println!("cargo:rerun-if-env-changed=CC");
    if var("CARGO_CFG_TARGET_ARCH").unwrap() != "aarch64" || var("CARGO_CFG_TARGET_OS").unwrap() != "linux" {
        return;
    }
    let out = var("OUT_DIR").unwrap();
    let cc = var("CC").unwrap_or("cc".to_string());
    let mut sizes = String::new();
    for checker in ["v1", "compact"] {
        let source = Path::new("aarch64").join(checker);
        let object = format!("{out}/{checker}.o");
        let status = Command::new(&cc).args(["-c", "-Wa,--noexecstack", "-o", &object]).arg(source.join("check.S")).status();
        match status {
            Ok(s) if s.success() => println!("cargo:rustc-link-arg={object}"),
            e => panic!("{cc} did not assemble {}: {e:?}", source.display()),
        }
        let layout = std::fs::read_to_string(source.join("layout.h")).unwrap();
        for name in ["WORK_HUGE", "WORK_SIZE"] {
            let value = layout.lines().find_map(|l| l.strip_prefix("#define ")?.strip_prefix(name)).unwrap();
            sizes += &format!("const {}_{name}: usize = {};\n", checker.to_uppercase(), value.trim());
        }
    }
    std::fs::write(format!("{out}/layout.rs"), sizes).unwrap();
}
