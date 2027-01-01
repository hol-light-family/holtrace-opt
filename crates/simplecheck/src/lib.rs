//! Direct replay of ordinary and compact HOL traces using a shared HOL kernel.

mod compact_trace;
mod kernel;
mod ordinary;
mod records;

pub use kernel::{Proof, Result, Thm};
use records::{Reader, References, Tables};

/// The replayed declarations, inference results and named theorems.
pub struct Checked {
    pub proof: Proof,
    pub named: Vec<(Thm, String)>,
}

/// Read an LF-terminated trace and check each record in order.
///
/// Terms and expressions are recursive. The command line runs this on
/// a large stack.
pub fn check(file: &[u8]) -> Result<Checked> {
    let Some(file) = file.strip_suffix(b"\n") else {
        return Err("expected a final newline".into());
    };
    let mut records = file.split(|&byte| byte == b'\n');
    let mut tables = Tables::new();
    let header = records.next().unwrap();
    let mut compact = match header {
        b"HOLTrace 1" | b"HOLTrace 1 noclaims" => None,
        _ => {
            let number = header.strip_prefix(b"HOLTrace-c ").ok_or("unknown trace header")?;
            let mut reader = Reader::new(number, References::Absolute)?;
            let window = reader.digits()?;
            reader.end()?;
            Some(compact_trace::Replay::new(window as usize))
        }
    };
    let mut ordinary = ordinary::Replay::new(header == b"HOLTrace 1");
    let references = if compact.is_some() { References::Absolute } else { References::Relative };
    for (index, record) in records.enumerate() {
        let result = (|| {
            let mut input = Reader::new(record, references)?;
            let tag = input.byte()?;
            if let Some(replay) = &mut compact {
                replay.line(&mut tables, tag, input)
            } else {
                ordinary.line(&mut tables, tag, input)
            }
        })();
        result.map_err(|error| format!("line {}: {error}", index + 2))?;
    }
    if tables.named.is_empty() {
        return Err("no named theorem".into());
    }
    Ok(Checked { proof: tables.proof, named: tables.named })
}
