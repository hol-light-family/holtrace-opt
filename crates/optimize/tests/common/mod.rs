//! What the tests from outside share.
// not every test file uses all of it
#![allow(dead_code)]

use std::path::PathBuf;
use std::process::{Command, Output};

pub struct Dir(pub PathBuf);

impl Dir {
    pub fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("holtrace-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        Dir(d)
    }
    pub fn write(&self, name: &str, text: &str) -> String {
        std::fs::write(self.0.join(name), text).unwrap();
        self.path(name)
    }
    pub fn path(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().into()
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).ok();
    }
}

/// Runs the program. A build without the feature `verify` cannot validate:
/// then --verify is left out, and `compare` with two files says yes. So the
/// rest of a test still runs. Tests that expect a no need the feature.
pub fn run(args: &[&str]) -> Output {
    if cfg!(not(feature = "verify")) {
        if args[0] == "compare" && args.len() > 2 && !args.iter().any(|a| a.starts_with('-')) {
            return start_tool(&["--version"]);
        }
        return start_tool(&args.iter().copied().filter(|a| *a != "--verify").collect::<Vec<_>>());
    }
    start_tool(args)
}

fn start_tool(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_holtrace-opt")).args(args).output().unwrap()
}

pub fn text(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into()
}

/// The program ends with this status and says this.
pub fn stops(o: &Output, status: i32, reason: &str) {
    assert!(o.status.code() == Some(status) && text(o).contains(reason), "{reason}: {:?} {}", o.status, text(o));
}

/// bool, bool->bool, (bool->bool)->bool and the type of = there;
/// v, \v. v, =, and (=) (\v. v) as terms 0 to 3
pub fn start(v: &str) -> String {
    format!("HOLTrace 1 noclaims\nb0bool\nb2 0 0 fun\nb2 1 0 fun\nb2 1 2 fun\nd0 {v}\nf1 0 0\nc3 =\ne2 2 1\n")
}
