//! The header (with its area headers) declares exactly the functions the
//! library exports.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

fn names_after(text: &str, marker: &str) -> BTreeSet<String> {
    text.match_indices(marker)
        .map(|(at, _)| {
            text[at + marker.len()..]
                .chars()
                .take_while(|character| character.is_ascii_alphanumeric() || *character == '_')
                .collect()
        })
        .collect()
}

fn exported(directory: &Path, names: &mut BTreeSet<String>) {
    for entry in fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            exported(&path, names);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            let text = fs::read_to_string(&path).unwrap();
            for marker in ["extern \"C\" fn ", "extern \"C\" fn $name"] {
                names.extend(
                    names_after(&text, marker)
                        .into_iter()
                        .filter(|name| name.starts_with("cedar_")),
                );
            }
            // The arithmetic exports are written through a macro.
            for line in text.lines() {
                let line = line.trim();
                if let Some(name) = line
                    .strip_prefix("cedar_")
                    .and_then(|rest| rest.split(',').next())
                {
                    if line.ends_with(',') || line.contains(", |ctx") {
                        names.insert(format!("cedar_{name}"));
                    }
                }
            }
        }
    }
}

#[test]
#[ignore = "slow: reads the header and every source file (several milliseconds)"]
fn the_header_declares_every_export_and_nothing_else() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut header = fs::read_to_string(root.join("include/cedar.h")).unwrap();
    for entry in fs::read_dir(root.join("include/cedar")).unwrap() {
        header.push_str(&fs::read_to_string(entry.unwrap().path()).unwrap());
    }
    let declared: BTreeSet<String> = header
        .lines()
        .filter(|line| {
            !line.starts_with(' ')
                && !line.starts_with('#')
                && !line.starts_with('/')
                && !line.starts_with('}')
                && !line.starts_with("typedef")
        })
        .filter_map(|line| {
            let before = line.split('(').next()?;
            let name = before.rsplit([' ', '*']).next()?;
            (name.starts_with("cedar_") && line.contains('(')).then(|| name.to_owned())
        })
        .collect();
    let mut exports = BTreeSet::new();
    exported(&root.join("src"), &mut exports);
    let missing: Vec<_> = exports.difference(&declared).collect();
    let extra: Vec<_> = declared.difference(&exports).collect();
    assert!(
        missing.is_empty() && extra.is_empty(),
        "not declared: {missing:?}; not exported: {extra:?}"
    );
}
