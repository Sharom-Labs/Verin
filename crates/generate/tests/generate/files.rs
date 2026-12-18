use std::fs;

use verin_generate::{Mode, OutputFile, synchronize};

use crate::support::*;

/// Two small files, one in each generated directory: synchronizing does not
/// depend on what the files say, and fewer files keep these tests fast.
fn seed_files() -> Vec<OutputFile> {
    vec![
        OutputFile {
            path: "crates/api/src/generated/mod.rs".to_owned(),
            contents: "// one\n".to_owned(),
        },
        OutputFile {
            path: "crates/python/python/verin/_operations/__init__.py".to_owned(),
            contents: "# two\n".to_owned(),
        },
    ]
}

#[test]
#[ignore = "slow: temporary directory"]
fn writing_creates_every_file_then_nothing_changes() {
    let root = TemporaryRoot::new();
    let files = seed_files();
    let first = synchronize(root.path(), &files, Mode::Write).unwrap();
    assert_eq!(first.changed.len(), files.len());
    for file in &files {
        assert_eq!(
            fs::read_to_string(root.join(&file.path)).unwrap(),
            file.contents
        );
    }
    let second = synchronize(root.path(), &files, Mode::Write).unwrap();
    assert!(second.is_clean());
    assert_eq!(second.unchanged, files.len());
}

#[test]
#[ignore = "slow: temporary directory"]
fn unchanged_files_are_not_rewritten() {
    let root = TemporaryRoot::new();
    let files = seed_files();
    synchronize(root.path(), &files, Mode::Write).unwrap();
    let path = root.join(&files[0].path);
    let modified = fs::metadata(&path).unwrap().modified().unwrap();
    let report = synchronize(root.path(), &files, Mode::Write).unwrap();
    assert!(!report.changed.contains(&files[0].path));
    assert_eq!(fs::metadata(&path).unwrap().modified().unwrap(), modified);
}

#[test]
#[ignore = "slow: temporary directory"]
fn checking_detects_drift_without_changing_anything() {
    let root = TemporaryRoot::new();
    let files = seed_files();
    synchronize(root.path(), &files, Mode::Write).unwrap();
    let edited = root.join(&files[1].path);
    fs::write(&edited, "hand edit\n").unwrap();

    let report = synchronize(root.path(), &files, Mode::Check).unwrap();
    assert_eq!(report.changed, vec![files[1].path.clone()]);
    assert!(!report.is_clean());
    assert_eq!(fs::read_to_string(&edited).unwrap(), "hand edit\n");

    synchronize(root.path(), &files, Mode::Write).unwrap();
    assert!(
        synchronize(root.path(), &files, Mode::Check)
            .unwrap()
            .is_clean()
    );
}

#[test]
fn checking_detects_missing_files() {
    let _test = verin_test_support::start();
    let root = TemporaryRoot::new();
    let files = seed_files();
    let report = synchronize(root.path(), &files, Mode::Check).unwrap();
    assert_eq!(report.changed.len(), files.len());
    assert!(
        !root.join("crates").exists(),
        "checking must not create anything"
    );
}

#[test]
#[ignore = "slow: temporary directory"]
fn files_no_longer_generated_are_stale() {
    let root = TemporaryRoot::new();
    let files = seed_files();
    synchronize(root.path(), &files, Mode::Write).unwrap();
    let stale = "crates/api/src/generated/removed_area.rs";
    fs::write(root.join(stale), "// old\n").unwrap();

    let check = synchronize(root.path(), &files, Mode::Check).unwrap();
    assert_eq!(check.stale, vec![stale.to_owned()]);
    assert!(root.join(stale).exists());

    let write = synchronize(root.path(), &files, Mode::Write).unwrap();
    assert_eq!(write.stale, vec![stale.to_owned()]);
    assert!(!root.join(stale).exists());
}

#[test]
#[ignore = "slow: temporary directory"]
fn other_tools_files_in_generated_directories_are_left_alone() {
    let root = TemporaryRoot::new();
    let files = seed_files();
    synchronize(root.path(), &files, Mode::Write).unwrap();
    let cache = root.join("crates/python/python/verin/_operations/__pycache__");
    fs::create_dir_all(&cache).unwrap();
    fs::write(cache.join("printing.cpython-313.pyc"), b"").unwrap();
    fs::write(root.join("crates/api/src/generated/.DS_Store"), b"").unwrap();
    assert!(
        synchronize(root.path(), &files, Mode::Write)
            .unwrap()
            .is_clean()
    );
    assert!(cache.exists());
}
