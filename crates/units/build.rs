//! Compile the exact-scale catalogue to portable data, not Rust source.
use std::collections::HashSet;
use std::path::PathBuf;

fn main() {
    let output = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo build directory"));
    std::fs::write(output.join("systems.bin"), unit_systems()).expect("write unit catalogue");
    std::fs::write(output.join("nominal.bin"), nominal_values()).expect("write IAU nominal values");
}

fn unit_systems() -> Vec<u8> {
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
    table
}

fn nominal_values() -> Vec<u8> {
    const SOURCE: &str = "data/nominal.tsv";
    println!("cargo:rerun-if-changed={SOURCE}");
    let input = std::fs::read_to_string(SOURCE).expect("read IAU nominal values");
    let mut table = Vec::new();
    let mut seen = HashSet::new();
    for line in input.lines() {
        let fields: Vec<_> = line
            .split('#')
            .next()
            .unwrap_or("")
            .split_whitespace()
            .collect();
        if fields.is_empty() {
            continue;
        }
        let [name, dimension @ .., magnitude] = fields.as_slice() else {
            panic!("invalid IAU record")
        };
        assert_eq!(dimension.len(), 7, "invalid IAU dimension for {name}");
        assert!(name.bytes().all(|c| c.is_ascii_alphabetic()) && seen.insert(*name));
        // The source names double as Rust selector names; public lookups
        // use their lower_snake_case spellings in all three bindings.
        let mut key = String::with_capacity(name.len());
        for (index, byte) in name.bytes().enumerate() {
            if index != 0 && byte.is_ascii_uppercase() {
                key.push('_');
            }
            key.push(char::from(byte.to_ascii_lowercase()));
        }
        table.push(u8::try_from(key.len()).expect("short IAU identifier"));
        table.extend(key.as_bytes());
        for field in dimension {
            let exponent: i8 = field.parse().expect("integer dimension exponent");
            assert!((-21..=21).contains(&exponent));
            table.push(exponent.to_le_bytes()[0]);
        }
        let magnitude: i128 = magnitude.parse().expect("exact IAU magnitude");
        assert!(magnitude > 0);
        table.extend(magnitude.to_le_bytes());
    }
    table
}
