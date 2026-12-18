//! The header (with its area headers) declares exactly the functions the
//! library exports.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

// Check the linked ABI, including exports produced by Rust macros. This
// also catches proposals accidentally linked into the production library.
fn exported() -> BTreeSet<String> {
    let libraries = super::program::build(&["--package", "verin-c-library"], false);
    let (flags, name) = if cfg!(target_os = "macos") {
        (vec!["-gU"], "libverin_c.dylib")
    } else {
        (vec!["-D", "--defined-only"], "libverin_c.so")
    };
    let symbols = std::process::Command::new("nm")
        .args(flags)
        .arg(libraries.join(name))
        .output()
        .unwrap();
    assert!(
        symbols.status.success(),
        "{}",
        String::from_utf8_lossy(&symbols.stderr)
    );
    String::from_utf8(symbols.stdout)
        .unwrap()
        .lines()
        .filter_map(|line| line.split_whitespace().last())
        .map(|name| name.trim_start_matches('_'))
        .filter(|name| name.starts_with("verin_"))
        .map(str::to_owned)
        .collect()
}

#[test]
#[ignore = "slow: links and reads the shared library"]
fn the_header_declares_every_export_and_nothing_else() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut header = fs::read_to_string(root.join("include/verin.h")).unwrap();
    for entry in fs::read_dir(root.join("include/verin")).unwrap() {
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
            (name.starts_with("verin_") && line.contains('(')).then(|| name.to_owned())
        })
        .collect();
    let exports = exported();
    let missing: Vec<_> = exports.difference(&declared).collect();
    let extra: Vec<_> = declared.difference(&exports).collect();
    assert!(
        missing.is_empty() && extra.is_empty(),
        "not declared: {missing:?}; not exported: {extra:?}"
    );
}
