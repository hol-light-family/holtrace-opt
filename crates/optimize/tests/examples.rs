//! The examples of `examples/rewrite-passes` do what their READMEs say.

mod common;
#[allow(dead_code)]
#[path = "../examples/show.rs"]
mod show;

use common::{run, text, Dir};

#[test]
fn the_examples_give_the_numbers_and_proofs_of_their_readmes() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/rewrite-passes");
    let read = |file: &str| std::fs::read_to_string(format!("{root}/{file}")).unwrap();
    let table = read("README.md");
    let d = Dir::new("examples");
    let (mut examples, mut listings) = (0, 0);
    for row in table.lines().filter(|l| l.starts_with("| [`")) {
        let cells: Vec<_> = row.split('|').map(str::trim).collect();
        let name = cells[1].split('`').nth(1).unwrap();
        let settings = read(&format!("{name}/settings.sh"));
        let options = settings.split("options=\"").nth(1).unwrap().split('"').next().unwrap();
        let options = options.replace("config.toml", &format!("{root}/{name}/config.toml"));
        let (original, short) = (format!("{root}/{name}/original.50"), d.path("short.50"));
        let mut args = vec![original.as_str(), "-o", &short];
        args.extend(options.split_whitespace());
        let o = run(&args);
        let log = text(&o);
        assert!(o.status.success() && !log.contains("dropped"), "{name}: {log}");
        let count = |step: &str| log.lines().find(|l| l.starts_with(step)).and_then(|l| l.split_whitespace().nth(1)).unwrap().to_string();
        let bytes = |file: &str| std::fs::metadata(file).unwrap().len().to_string();
        let results = [count("read"), count("written"), bytes(&original), bytes(&short)];
        assert_eq!(results[..], cells[3..7].iter().map(|c| c.replace(',', "")).collect::<Vec<_>>()[..], "{name}");

        let readme = read(&format!("{name}/README.md"));
        assert!(readme.contains(read(&format!("{name}/proof.ml")).trim()), "{name}: another script");
        assert!(readme.contains("```text") || [3, 4].iter().all(|&i| readme.contains(&format!("{} inferences", cells[i]))), "{name}");
        let shown = [&original, &short].map(|f| show::show(&std::fs::read(f).unwrap()).unwrap());
        for listing in readme.split("```text\n").skip(1) {
            let listing = listing.split("```").next().unwrap();
            assert!(shown.iter().any(|s| s == listing), "{name}: the README shows another proof\n{}", shown.join("\n"));
            listings += 1;
        }
        examples += 1;
    }
    assert_eq!((examples, listings), (18, 27));
}

/// Both tables of large proofs repeat the recorded measurements. The
/// hashes in the detailed table identify the traces downloaded by the scripts.
#[test]
fn the_results_of_large_proofs_agree() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let read = |file: &str| std::fs::read_to_string(format!("{root}/{file}")).unwrap();
    let cells = |row: &str| row.split('|').map(|c| c.trim().replace(',', "")).collect::<Vec<_>>();
    let readme = read("README.md");
    let big_math = read("examples/big-math/README.md");
    let mut seen = 0;
    for row in big_math.lines().filter(|l| l.starts_with("| [") && l.contains("/results.md)")) {
        let (label, link) = row.split_once("](").unwrap();
        let name = link.split_once("/results.md)").unwrap().0;
        let directory = format!("examples/big-math/{name}");
        let results = read(&format!("{directory}/results.md"));
        let hash = results.split('`').find(|w| w.len() == 64).expect("results.md has a hash");
        assert!(read(&format!("{directory}/settings.sh")).contains(&format!("sha256={hash}\n")), "{name}: another trace");
        let of = |name: &str| cells(results.lines().find(|l| l.starts_with(&format!("| `{name}`"))).unwrap());
        let (short, compact) = (of("short.50"), of("short.5c"));
        let mb = |bytes: &str| format!("{:.1} MB", bytes.parse::<f64>().unwrap() / 1e6);
        let measurements = [short[2].clone(), mb(&short[3]), mb(&compact[3]), mb(&short[4]), mb(&compact[4])];
        let row = cells(row);
        assert_eq!(row[2], format!("`{hash}`"), "{name}: input hash");
        assert_eq!(row[3..8], measurements, "{name}: detailed table");
        let summary_link = format!("{label}]({directory}/)");
        let summary_row =
            readme.lines().find(|l| l.starts_with(&summary_link)).unwrap_or_else(|| panic!("{name}: missing from the top-level table"));
        assert_eq!(cells(summary_row)[2..7], measurements, "{name}: top-level table");
        seen += 1;
    }
    let proofs = std::fs::read_dir(format!("{root}/examples/big-math")).unwrap().filter(|e| e.as_ref().unwrap().path().is_dir());
    assert_eq!(seen, proofs.count());
}
