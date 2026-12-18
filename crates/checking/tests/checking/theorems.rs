use std::collections::BTreeSet;
use std::path::Path;

use verin_format::theorems::{KNOWN_THEOREMS, is_known_theorem};

fn repository() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}

/// `Verin.Rules.<name>` for each line starting `theorem <name>`.
fn theorems_in<'a>(namespace: &'a str, text: &'a str) -> impl Iterator<Item = String> + 'a {
    text.lines().filter_map(move |line| {
        let name = line.strip_prefix("theorem ")?;
        let end = name
            .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
            .unwrap_or(name.len());
        Some(format!("{namespace}.{}", &name[..end]))
    })
}

#[test]
#[ignore = "slow: reads every Lean rule file (grows with the library); the gate also runs `just lean-theorems --check`"]
fn the_known_theorems_are_exactly_the_lean_rule_library() {
    let mut library = BTreeSet::new();
    let directory = repository().join("lean/Verin/Rules");
    let mut pending = vec![(directory, "Verin.Rules".to_string())];
    while let Some((directory, namespace)) = pending.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if path.is_dir() {
                pending.push((
                    path,
                    format!("{namespace}.{}", entry.file_name().to_str().unwrap()),
                ));
            } else if path
                .extension()
                .is_some_and(|extension| extension == "lean")
            {
                library.extend(theorems_in(
                    &namespace,
                    &std::fs::read_to_string(path).unwrap(),
                ));
            }
        }
    }
    let known: Vec<String> = KNOWN_THEOREMS.iter().map(|name| name.to_string()).collect();
    let library: Vec<String> = library.into_iter().collect();
    assert_eq!(known, library, "run `just lean-theorems`");
}

#[test]
#[ignore = "slow: reads every core-functions source file (grows with the crate); the gate also runs `just lean-theorems --check`"]
fn every_theorem_core_functions_cite_exists() {
    let mut pending = vec![repository().join("crates/core-functions/src")];
    let mut cited = 0;
    while let Some(directory) = pending.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
                continue;
            }
            let text = std::fs::read_to_string(path).unwrap();
            for piece in text.split('"').skip(1).step_by(2) {
                if piece.starts_with("Verin.Rules.") {
                    assert!(
                        is_known_theorem(piece),
                        "{piece} is not in the Lean library"
                    );
                    cited += 1;
                }
            }
        }
    }
    assert!(cited > 20);
}

#[test]
fn unknown_names_are_not_theorems() {
    let _test = verin_test_support::start();
    assert!(is_known_theorem("Verin.Rules.exponentOne"));
    assert!(!is_known_theorem("Verin.Rules.exponentOn"));
    assert!(!is_known_theorem("exponentOne"));
}
