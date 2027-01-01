//! The opt-in replay project (`lean-osr/`): whether its build is current
//! covers the libraries it takes from other folders. Stand-ins for `lake`
//! and `git` record what they are asked.

use std::path::{Path, PathBuf};

use verin_lean::LeanProject;

const CHILD_ROOT: &str = "VERIN_REPLAY_PROJECT_TEST_ROOT";

fn executable(path: &Path, text: &str) {
    use std::os::unix::fs::PermissionsExt;
    std::fs::write(path, text).unwrap();
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700)).unwrap();
}

/// The arguments of every `lake build` so far.
fn builds(root: &Path) -> Vec<String> {
    std::fs::read_to_string(root.join("builds"))
        .unwrap_or_default()
        .lines()
        .map(str::to_string)
        .collect()
}

fn open_replay_project(root: &Path) {
    let replay = root.join("lean-osr");
    LeanProject::at(&replay).unwrap();
    // Every module a claim may import, not only the default target's.
    assert_eq!(
        builds(root),
        ["build --no-build -q @verin_osr_replay @verin"]
    );
    // Checked once, and again after either library was rebuilt.
    LeanProject::at(&replay).unwrap();
    assert_eq!(builds(root).len(), 1);
    for (count, library) in [(2, "lean"), (3, "rules")] {
        let trace = root.join(library).join(".lake/build/lib/lean/Module.trace");
        std::fs::write(trace, "built again").unwrap();
        LeanProject::at(&replay).unwrap();
        assert_eq!(builds(root).len(), count, "{library}");
    }
}

#[test]
#[ignore = "slow: starts stand-in processes"]
fn a_replay_project_is_current_only_with_the_libraries_it_uses() {
    if let Some(root) = std::env::var_os(CHILD_ROOT) {
        open_replay_project(&PathBuf::from(root));
        return;
    }

    let root = std::env::temp_dir().join(format!("verin-replay-project-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let replay = root.join("lean-osr");
    let rules = root.join("rules");
    std::fs::create_dir_all(replay.join(".lake/packages/mathlib/.lake/build")).unwrap();
    for folder in [&replay, &root.join("lean"), &rules] {
        std::fs::create_dir_all(folder.join(".lake/build/lib/lean")).unwrap();
        std::fs::write(folder.join(".lake/build/lib/lean/Module.trace"), "built").unwrap();
    }
    std::fs::write(replay.join("lakefile.lean"), "").unwrap();
    std::fs::write(replay.join("osr-revision"), "0123\n").unwrap();
    executable(
        &root.join("git"),
        "#!/bin/sh\n[ \"$1\" = diff ] || echo 0123\n",
    );
    executable(
        &root.join("lake"),
        &format!(
            "#!/bin/sh\n\
             if [ \"$1\" = build ]; then echo \"$*\" >> '{0}/builds'; exit 0; fi\n\
             echo LEAN=lean\necho 'LEAN_PATH={0}/rules/.lake/build/lib/lean'\n",
            root.display()
        ),
    );
    // Set the environment on a child only; other tests may run Lake.
    let search_path = std::env::join_paths([root.as_path(), Path::new("/bin")]).unwrap();
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "replay_project::a_replay_project_is_current_only_with_the_libraries_it_uses",
            "--ignored",
        ])
        .env(CHILD_ROOT, &root)
        .env("VERIN_OSR_LEAN", &rules)
        .env("PATH", search_path)
        .output()
        .unwrap();
    std::fs::remove_dir_all(root).unwrap();
    assert!(
        child.status.success(),
        "{}",
        String::from_utf8_lossy(&child.stdout)
    );
}
