//! Compile the exact-scale catalogue to portable data, not Rust source.
use std::collections::HashSet;
use std::path::PathBuf;

fn main() {
    const SOURCE: &str = "data/systems.tsv";
    println!("cargo:rerun-if-changed={SOURCE}");
    let input = std::fs::read_to_string(SOURCE).expect("read unit catalogue");
    let mut table = Vec::new();
    let mut names = HashSet::new();
    for (index, line) in input.lines().enumerate() {
        let line = line.split('#').next().unwrap_or("");
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.is_empty() {
            continue;
        }
        let row = index + 1;
        assert_eq!(fields.len(), 14, "malformed unit row {row}");
        let name = fields[0];
        let (system, unit) = name.split_once('.').expect("system-qualified name");
        assert!(matches!(
            system,
            "imperial" | "us_customary" | "astronomical" | "cgs"
        ));
        assert!(!unit.is_empty() && unit.bytes().all(|c| c.is_ascii_lowercase() || c == b'_'));
        assert!(names.insert(name), "duplicate unit name at row {row}");
        table.push(u8::try_from(name.len()).expect("short unit name"));
        table.extend(name.as_bytes());
        for field in &fields[1..8] {
            let exponent: i8 = field.parse().expect("integer dimension exponent");
            assert!((-21..=21).contains(&exponent));
            table.push(exponent.to_le_bytes()[0]);
        }
        let number = |column: usize| fields[column].parse::<i128>().expect("exact scale");
        let (num, den, offset, offset_den) = (number(8), number(9), number(11), number(12));
        assert!(num > 0 && den > 0 && offset_den > 0);
        for value in [num, den, offset, offset_den] {
            table.extend(value.to_le_bytes());
        }
        let pi: i8 = fields[10].parse().expect("power of pi");
        assert!((-1..=1).contains(&pi) && (offset == 0 || pi == 0));
        table.push(pi.to_le_bytes()[0]);
        table.push(match fields[13] {
            "plain" => 0,
            "energy" => 1,
            _ => panic!("unsupported quantity kind at row {row}"),
        });
    }
    let output = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo build directory"));
    std::fs::write(output.join("systems.bin"), table).expect("write unit catalogue");
}
