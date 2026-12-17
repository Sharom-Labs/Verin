//! Compiles in the index of the pinned rule data (`src/data/scan.rs`), so
//! no process scans 3 MB of rules to find the few an integrand could match.

use std::fmt::Write as _;
use std::path::PathBuf;

#[path = "src/data/scan.rs"]
mod scan;

fn main() {
    const DATA: &str = "data/integration/integration.osr.txt";
    println!("cargo:rerun-if-changed={DATA}");
    println!("cargo:rerun-if-changed=src/data/scan.rs");
    let text = std::fs::read_to_string(DATA).expect("the pinned integration rules are present");
    let entries = scan::scan(&text).expect("the pinned integration rules are well formed");
    let mut out = String::new();
    let _ = writeln!(
        out,
        "pub static INTEGRATION_ENTRIES: [Entry; {}] = [",
        entries.len()
    );
    for e in &entries {
        let symbols: Vec<String> = e
            .pattern_symbols
            .iter()
            .map(|(cd, name)| format!("({cd:?}, {name:?})"))
            .collect();
        let _ = writeln!(
            out,
            "    Entry {{ id: {:?}, start: {}, end: {}, real: {}, complex: {}, open: {}, \
             pattern_symbols: &[{}], rule: OnceLock::new() }},",
            e.id,
            e.start,
            e.end,
            e.real,
            e.complex,
            e.open,
            symbols.join(", ")
        );
    }
    out.push_str("];\n");
    let mut by_id: Vec<usize> = (0..entries.len()).collect();
    by_id.sort_unstable_by_key(|&i| &entries[i].id);
    let _ = writeln!(
        out,
        "static INTEGRATION_BY_ID: [usize; {}] = {by_id:?};",
        by_id.len()
    );
    for (name, real) in [("INTEGRATION_REAL", true), ("INTEGRATION_COMPLEX", false)] {
        let positions: Vec<usize> = entries
            .iter()
            .enumerate()
            .filter(|(_, e)| if real { e.real } else { e.complex })
            .map(|(i, _)| i)
            .collect();
        let _ = writeln!(
            out,
            "static {name}: [usize; {}] = {positions:?};",
            positions.len()
        );
    }
    let path = PathBuf::from(std::env::var("OUT_DIR").expect("cargo sets OUT_DIR"))
        .join("integration_index.rs");
    std::fs::write(path, out).expect("OUT_DIR is writable");
}
