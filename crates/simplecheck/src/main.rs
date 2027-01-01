use simplecheck::check;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let Some(path) = args.next().filter(|_| args.next().is_none()) else {
        eprintln!("usage: holtrace-simplecheck TRACE");
        return ExitCode::from(2);
    };
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("{}: {error}", path.to_string_lossy());
            return ExitCode::from(2);
        }
    };
    let stack = std::thread::Builder::new().stack_size(256 << 20);
    match stack.spawn(move || report(&bytes, &path)) {
        Ok(thread) => thread.join().expect("checker thread panicked"),
        Err(error) => {
            eprintln!("cannot start checker: {error}");
            ExitCode::from(2)
        }
    }
}

fn report(bytes: &[u8], path: &std::ffi::OsStr) -> ExitCode {
    match check(bytes) {
        Ok(checked) => {
            let proof = &checked.proof;
            for &(tag, th) in proof.declarations() {
                println!("{tag}: {}", proof.show_thm(th, 1_048_576));
            }
            for (theorem, name) in checked.named {
                println!("{name}: {}", proof.show_thm(theorem, 1_048_576));
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{}: {error}", path.to_string_lossy());
            ExitCode::FAILURE
        }
    }
}
