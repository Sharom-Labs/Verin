//! Running Lean on claims: refusals (regular tier), and Lean's verdicts,
//! the axiom check, retries, and the cache (slow tier: needs
//! `VERIN_LEAN_PROJECT`, a Lean project of this repository with Mathlib
//! built).

use std::path::PathBuf;

use verin_lean::{
    LeanClaim, LeanProject, Verdict, VerdictCache, check_fresh, standard_axioms_only,
};

fn claim(statement: &str, proof: &str) -> LeanClaim {
    LeanClaim {
        imports: vec!["Mathlib.Tactic.Ring".into()],
        statement: statement.into(),
        proof: format!("  {proof}\n"),
    }
}

#[test]
fn claims_that_could_change_their_meaning_are_refused() {
    let test = verin_test_support::start();
    assert!(claim("(x : ℤ) : x + 0 = x", "sorry").refusal().is_some());
    assert!(claim("(x : ℤ) : x = x", "rfl\nend Foo").refusal().is_some());
    assert!(
        claim("(x : ℤ) : x = x", "rfl\naxiom bad : False")
            .refusal()
            .is_some()
    );
    assert!(claim("(x : ℤ) : x = x := rfl", "rfl").refusal().is_some());
    assert!(claim("(x : ℤ) : x = x", "rfl /- -/").refusal().is_some());
    let mut other = claim("(x : ℤ) : x = x", "rfl");
    other.imports.push("Evil".into());
    assert!(other.refusal().is_some());
    // Words inside identifiers are fine.
    assert_eq!(
        claim(
            "(sorry_count : ℤ) : sorry_count = sorry_count",
            "simp only [Complex.cpow_one]"
        )
        .refusal(),
        None
    );
    test.finish();
}

#[test]
fn an_axiom_report_counts_only_when_it_is_the_one_line_for_its_claim() {
    let test = verin_test_support::start();
    let name = "VerinCertificate.claim_0123456789abcdef";
    let neighbour = "VerinCertificate.claim_fedcba9876543210";
    let standard = format!("'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]");
    let none = format!("'{name}' does not depend on any axioms");
    let unsound = format!("'{name}' depends on axioms: [propext, sorryAx]");
    let other = format!("'{neighbour}' depends on axioms: [propext]");
    assert!(standard_axioms_only(
        &format!("{other}\n{standard}\n"),
        name
    ));
    assert!(standard_axioms_only(&format!("{none}\n"), name));
    // No report, or only a neighbour's.
    assert!(!standard_axioms_only("", name));
    assert!(!standard_axioms_only(&other, name));
    assert!(!standard_axioms_only(&unsound, name));
    // A neighbouring claim's message forges a clean line for this claim:
    // two reports for one name accept nothing, in either order.
    let forged = format!("/tmp/c.lean:12:2: error: unknown identifier\n{standard}\n");
    assert!(!standard_axioms_only(&format!("{forged}{unsound}\n"), name));
    assert!(!standard_axioms_only(&format!("{unsound}\n{forged}"), name));
    // Two clean lines are still one too many.
    assert!(!standard_axioms_only(
        &format!("{standard}\n{none}\n"),
        name
    ));
    // A malformed line for the name counts as a report too.
    assert!(!standard_axioms_only(
        &format!("{standard}\n'{name}' depends on axioms: [propext,\n"),
        name
    ));
    assert!(!standard_axioms_only(
        &format!("'{name}' depends on axioms: [propext, sorryAx"),
        name
    ));
    test.finish();
}

/// The project named by `VERIN_LEAN_PROJECT`, else this repository's
/// `lean/` when its Mathlib is built.
fn project() -> LeanProject {
    let root = std::env::var_os("VERIN_LEAN_PROJECT")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean"));
    LeanProject::at(&root).expect("set VERIN_LEAN_PROJECT to a built Lean project of Verin")
}

fn scratch_cache(name: &str) -> (VerdictCache, PathBuf) {
    let folder =
        std::env::temp_dir().join(format!("verin-lean-test-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    (VerdictCache::in_directory(&folder), folder)
}

#[test]
#[ignore = "slow: runs Lean"]
fn fresh_lean_accepts_true_claims_and_rejects_false_ones_and_extra_axioms() {
    let project = project();
    let (cache, folder) = scratch_cache("verdicts");
    let claims = [
        claim(
            "(x y : ℤ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2",
            "ring1",
        ),
        claim("(x y : ℤ) : (x + y) ^ 2 = x ^ 2 + y ^ 2", "ring1"),
        // `decide +native` trusts compiled code: the axiom check rejects it.
        claim(": (2 : ℕ) + 2 = 4", "decide +native"),
    ];
    let checked = check_fresh(&project, &claims, Some(&cache)).unwrap();
    assert_eq!(checked.verdicts[0], Verdict::Accepted);
    assert!(matches!(&checked.verdicts[1], Verdict::Rejected(reason) if reason.contains("error")));
    assert!(
        matches!(&checked.verdicts[2], Verdict::Rejected(reason) if reason.contains("axioms")),
        "{:?}",
        checked.verdicts[2]
    );
    // The first run failed, so the accepted claim was checked again alone.
    assert_eq!(checked.lean_runs, 2);
    // Repeats are answered from the cache, without Lean.
    let again = check_fresh(&project, &claims, Some(&cache)).unwrap();
    assert_eq!(again.verdicts, checked.verdicts);
    assert_eq!((again.cached, again.lean_runs), (3, 0));
    let _ = std::fs::remove_dir_all(folder);
}

#[cfg(unix)]
#[test]
#[ignore = "slow: starts stand-in Lean processes"]
fn unfinished_fresh_lean_answers_are_retryable_errors() {
    use std::os::unix::fs::PermissionsExt;
    use std::process::Command;

    const CHILD_ROOT: &str = "VERIN_FRESH_LEAN_TEST_CHILD_ROOT";
    if let Some(root) = std::env::var_os(CHILD_ROOT) {
        let root = PathBuf::from(root);
        let cache = VerdictCache::in_directory(&root);
        let project = LeanProject::unchecked(&root, Default::default(), "fresh stand-in");
        let mut failures = Vec::new();
        for (i, mode) in ["killed", "silent", "truncated", "oom"]
            .into_iter()
            .enumerate()
        {
            let claim = claim(&format!(": ({i} : ℕ) = {i}"), "rfl");
            std::fs::write(root.join("mode"), mode).unwrap();
            if let Ok(answer) = check_fresh(&project, std::slice::from_ref(&claim), Some(&cache)) {
                failures.push(format!(
                    "{mode}: expected a retryable error, got {answer:?}"
                ));
            }
            std::fs::write(root.join("mode"), "accepted").unwrap();
            let answer = check_fresh(&project, &[claim], Some(&cache)).unwrap();
            if answer.verdicts != [Verdict::Accepted] || answer.cached != 0 {
                failures.push(format!("{mode}: retry should reach Lean, got {answer:?}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
        return;
    }

    // Set PATH on the child only; other tests may run Lean concurrently.
    let (_, root) = scratch_cache("fresh-interruptions");
    std::fs::create_dir_all(&root).unwrap();
    let script = root.join("lean");
    std::fs::write(
        &script,
        r#"#!/bin/sh
name=$(/usr/bin/sed -n 's/^#print axioms //p' "$1")
case "$(/bin/cat mode)" in
  killed) kill -KILL $$ ;;
  silent) exit 0 ;;
  truncated) printf "'%s' depends on axioms: [propext" "$name"; exit 1 ;;
  oom) printf 'out of memory\n' >&2; exit 1 ;;
  accepted) printf "'%s' does not depend on any axioms\n" "$name" ;;
esac
"#,
    )
    .unwrap();
    std::fs::set_permissions(script, std::fs::Permissions::from_mode(0o700)).unwrap();
    let search_path =
        std::env::join_paths([root.as_path(), std::path::Path::new("/usr/bin")]).unwrap();
    let child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "unfinished_fresh_lean_answers_are_retryable_errors",
            "--ignored",
        ])
        .env(CHILD_ROOT, &root)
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

/// A minimal project shaped like Verin's (no packages; an empty Mathlib
/// build folder satisfies the check that Mathlib is built).
fn tiny_project(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("verin-lean-test-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join(".lake/packages/mathlib/.lake/build")).unwrap();
    std::fs::create_dir_all(root.join("Verin")).unwrap();
    let toolchain = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain");
    std::fs::copy(toolchain, root.join("lean-toolchain")).unwrap();
    let lakefile =
        "import Lake\nopen Lake DSL\n\npackage verin\n\n@[default_target]\nlean_lib Verin\n";
    std::fs::write(root.join("lakefile.lean"), lakefile).unwrap();
    std::fs::write(root.join("Verin/Basic.lean"), "def one : Nat := 1\n").unwrap();
    std::fs::write(root.join("Verin.lean"), "import Verin.Basic\n").unwrap();
    root
}

fn lake_build(root: &std::path::Path) {
    let status = std::process::Command::new("lake")
        .args(["build", "-q"])
        .current_dir(root)
        .status()
        .expect("run lake");
    assert!(status.success());
}

#[test]
#[ignore = "slow: runs Lake"]
fn a_project_whose_build_is_stale_is_refused() {
    let root = tiny_project("stale");
    let refused = |root: &std::path::Path| match LeanProject::at(root) {
        Err(error) => error.0.contains("not built up to date"),
        Ok(_) => false,
    };
    // Never built.
    assert!(refused(&root));
    lake_build(&root);
    assert!(LeanProject::at(&root).is_ok());
    // A source edit, in the library or in its root file, makes it stale.
    std::fs::write(root.join("Verin/Basic.lean"), "def one : Nat := 2\n").unwrap();
    assert!(refused(&root));
    lake_build(&root);
    assert!(LeanProject::at(&root).is_ok());
    std::fs::write(
        root.join("Verin.lean"),
        "import Verin.Basic\ndef two : Nat := 2\n",
    )
    .unwrap();
    assert!(refused(&root));
    let _ = std::fs::remove_dir_all(root);
}

#[cfg(unix)]
mod replay_project;
mod resident;
mod translation;
