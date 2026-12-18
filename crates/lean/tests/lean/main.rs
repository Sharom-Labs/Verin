//! Running Lean on claims: refusals (regular tier), and Lean's verdicts,
//! the axiom check, retries, and the cache (slow tier: needs
//! `CEDAR_LEAN_PROJECT`, a Lean project of this repository with Mathlib
//! built).

use std::path::PathBuf;

use cedar_lean::{LeanClaim, LeanProject, Verdict, VerdictCache, check};

fn claim(statement: &str, proof: &str) -> LeanClaim {
    LeanClaim {
        imports: vec!["Mathlib.Tactic.Ring".into()],
        statement: statement.into(),
        proof: format!("  {proof}\n"),
    }
}

#[test]
fn claims_that_could_change_their_meaning_are_refused() {
    let test = cedar_test_support::start();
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

/// The project named by `CEDAR_LEAN_PROJECT`, else this repository's
/// `lean/` when its Mathlib is built.
fn project() -> LeanProject {
    let root = std::env::var_os("CEDAR_LEAN_PROJECT")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean"));
    LeanProject::at(&root).expect("set CEDAR_LEAN_PROJECT to a built Lean project of Cedar")
}

fn scratch_cache(name: &str) -> (VerdictCache, PathBuf) {
    let folder =
        std::env::temp_dir().join(format!("cedar-lean-test-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    (VerdictCache::in_directory(&folder), folder)
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_accepts_true_claims_and_rejects_false_ones_and_extra_axioms() {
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
    let checked = check(&project, &claims, Some(&cache)).unwrap();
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
    let again = check(&project, &claims, Some(&cache)).unwrap();
    assert_eq!(again.verdicts, checked.verdicts);
    assert_eq!((again.cached, again.lean_runs), (3, 0));
    let _ = std::fs::remove_dir_all(folder);
}

mod translation;
