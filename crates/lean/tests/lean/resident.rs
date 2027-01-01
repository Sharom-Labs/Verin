//! The resident checker. Regular tier: reading its answers (forged ones
//! included) and the expected statements sent with each claim. Slow tier:
//! the process's life with a stand-in checker, and, with Angreal's
//! `angreal-check` (`ANGREAL_CHECK` or on `PATH`) and a built Lean project,
//! what the real checker accepts.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde_json::{Value, json};
use verin_lean::resident::{Judgement, Limits, checker, expected_type, judge};
use verin_lean::{LeanProject, ResidentChecker, Verdict, check_fresh, check_resident};

use super::{claim, project, scratch_cache};

const NAME: &str = "VerinCertificate.claim_0123456789abcdef";
const LINES: (usize, usize) = (10, 12);

fn declaration(name: &str, kind: &str, axioms: &[&str]) -> Value {
    json!({"name": name, "private": false, "kind": kind, "axioms": axioms})
}

fn answer(ok: bool, declarations: Vec<Value>, failures: &[&str], messages: Vec<Value>) -> Value {
    json!({
        "id": "1", "ok": ok, "failures": failures, "messages": messages,
        "declarations": declarations, "elaborate_ms": 1, "replay_ms": 1, "total_ms": 2,
    })
}

fn error_at(line: usize, text: &str) -> Value {
    json!({"severity": "error", "line": line, "column": 2, "text": text})
}

#[test]
fn only_a_clean_ok_with_the_named_theorem_on_standard_axioms_is_accepted() {
    let test = verin_test_support::start();
    let clean = declaration(
        NAME,
        "theorem",
        &["propext", "Classical.choice", "Quot.sound"],
    );
    assert_eq!(
        judge(&answer(true, vec![clean.clone()], &[], vec![]), NAME, LINES),
        Judgement::Accepted
    );
    let not_checked =
        |response: Value| matches!(judge(&response, NAME, LINES), Judgement::NotChecked(_));
    // An `ok` that contradicts its own details is never acceptance.
    let sorry = declaration(NAME, "theorem", &["propext", "sorryAx"]);
    assert!(not_checked(answer(true, vec![sorry], &[], vec![])));
    let native = declaration("VerinCertificate.helper", "theorem", &["Lean.ofReduceBool"]);
    assert!(not_checked(answer(
        true,
        vec![clean.clone(), native],
        &[],
        vec![]
    )));
    assert!(not_checked(answer(true, vec![], &[], vec![])));
    let other = declaration("VerinCertificate.claim_fedcba9876543210", "theorem", &[]);
    assert!(not_checked(answer(true, vec![other], &[], vec![])));
    assert!(not_checked(answer(
        true,
        vec![clean.clone(), clean.clone()],
        &[],
        vec![]
    )));
    let definition = declaration(NAME, "definition", &[]);
    assert!(not_checked(answer(true, vec![definition], &[], vec![])));
    assert!(not_checked(answer(
        true,
        vec![clean.clone()],
        &["something"],
        vec![]
    )));
    assert!(not_checked(answer(
        true,
        vec![clean.clone()],
        &[],
        vec![error_at(11, "unsolved goals")]
    )));
    let axioms_missing = json!({"name": NAME, "kind": "theorem"});
    assert!(not_checked(answer(true, vec![axioms_missing], &[], vec![])));
    test.finish();
}

#[test]
fn rejections_are_final_and_failures_of_the_checker_are_not() {
    let test = verin_test_support::start();
    let clean = declaration(NAME, "theorem", &["propext"]);
    // Lean's own verdict on the claim: final.
    let false_claim = answer(
        false,
        vec![clean.clone()],
        &["Lean reported errors"],
        vec![error_at(11, "ring failed")],
    );
    assert!(
        matches!(judge(&false_claim, NAME, LINES), Judgement::Rejected(r) if r.contains("ring failed"))
    );
    for failure in [
        "VerinCertificate.claim_0123456789abcdef uses [sorryAx]",
        "declares the axiom VerinCertificate.bad",
        "kernel replay failed: (kernel) type mismatch",
        "VerinCertificate.claim_0123456789abcdef does not have the expected type: mismatch",
        "expected theorem VerinCertificate.claim_0123456789abcdef was not added",
    ] {
        let response = answer(false, vec![clean.clone()], &[failure], vec![]);
        assert!(
            matches!(judge(&response, NAME, LINES), Judgement::Rejected(r) if r.contains(failure)),
            "{failure}"
        );
    }
    // The supervisor's failures carry no messages: no verdict on the claim.
    for failure in [
        "time limit of 900000 ms exceeded",
        "the worker exited without answering",
    ] {
        let response = json!({"id": "1", "ok": false, "failures": [failure]});
        assert!(matches!(
            judge(&response, NAME, LINES),
            Judgement::NotChecked(_)
        ));
    }
    let reload = json!({"id": "1", "ok": false, "reload": true, "messages": [],
                        "failures": ["an imported file changed"]});
    assert!(matches!(
        judge(&reload, NAME, LINES),
        Judgement::NotChecked(_)
    ));
    // Not an answer at all.
    assert!(matches!(
        judge(&json!({"id": "1"}), NAME, LINES),
        Judgement::NotChecked(_)
    ));
    assert!(matches!(
        judge(&json!([true]), NAME, LINES),
        Judgement::NotChecked(_)
    ));
    // An error outside the claim (an import) stops the whole check.
    let header = answer(
        false,
        vec![],
        &["Lean reported errors"],
        vec![error_at(2, "unknown module")],
    );
    assert!(matches!(judge(&header, NAME, LINES), Judgement::Setup(_)));
    test.finish();
}

#[test]
fn the_expected_statement_is_the_claims_statement_as_a_proposition() {
    let test = verin_test_support::start();
    let opens = "open scoped ComplexOrder Classical in";
    assert_eq!(
        expected_type("(x y : ℤ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2").unwrap(),
        format!("{opens} ∀ (x y : ℤ), (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2")
    );
    assert_eq!(
        expected_type(": (2 : ℕ) + 2 = 4").unwrap(),
        format!("{opens} (2 : ℕ) + 2 = 4")
    );
    assert_eq!(
        expected_type("{a : ℂ} [inst : Fact (0 < 1)] (h : a ≠ 0) : a / a = 1").unwrap(),
        format!("{opens} ∀ {{a : ℂ}} [inst : Fact (0 < 1)] (h : a ≠ 0), a / a = 1")
    );
    // Colons inside binders and after the split stay where they are.
    assert_eq!(
        expected_type("(l : List ℕ) : l = 1 :: l.tail → (l.head? : Option ℕ) = some 1").unwrap(),
        format!("{opens} ∀ (l : List ℕ), l = 1 :: l.tail → (l.head? : Option ℕ) = some 1")
    );
    // Nothing to split, unbalanced, or text the split does not understand.
    assert_eq!(expected_type("(x : ℤ) x = x"), None);
    assert_eq!(expected_type("(x : ℤ)) : x = x"), None);
    assert_eq!(expected_type("(x : ℤ) :"), None);
    assert_eq!(expected_type("(s : String) : s = \":\""), None);
    test.finish();
}

/// A stand-in for `angreal-check`, in Python: accepts every request with
/// the expected theorem on standard axioms, except that a file containing
/// `CRASH` makes it exit, `HANG` makes it stop answering, and `GARBAGE`
/// makes it answer with something other than JSON. Each start appends a
/// line to `starts` next to it.
fn stand_in(folder: &Path) -> PathBuf {
    std::fs::create_dir_all(folder).unwrap();
    let script = folder.join("angreal-check");
    let starts = folder.join("starts");
    std::fs::write(
        &script,
        format!(
            r#"#!/usr/bin/env python3
import json, sys, time
open({starts:?}, "a").write("start\n")
for line in sys.stdin:
    request = json.loads(line)
    text = request["text"]
    if "CRASH" in text:
        sys.exit(3)
    if "HANG" in text:
        time.sleep(60)
    if "GARBAGE" in text:
        print("garbage", flush=True)
        continue
    name = request["expect"][0]["name"]
    print(json.dumps({{"id": request["id"], "ok": True, "failures": [], "messages": [],
        "declarations": [{{"name": name, "private": False, "kind": "theorem",
                           "axioms": ["propext"]}}],
        "elaborate_ms": 1, "replay_ms": 1, "total_ms": 2}}), flush=True)
"#
        ),
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    script
}

fn starts(folder: &Path) -> usize {
    std::fs::read_to_string(folder.join("starts"))
        .unwrap_or_default()
        .lines()
        .count()
}

#[test]
#[ignore = "slow: starts processes"]
fn the_checker_is_reused_restarted_after_a_crash_and_stopped_when_idle() {
    let folder = std::env::temp_dir().join(format!("verin-resident-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let script = stand_in(&folder);
    let limits = Limits {
        request: Duration::from_secs(1),
        admission: Duration::ZERO,
        grace: Duration::from_millis(500),
        idle: Duration::from_millis(300),
    };
    let mut resident = ResidentChecker::with_command(vec![script.clone().into()], &script, limits);
    let project = LeanProject::unchecked(&folder, OsString::new(), "stand-in");
    let (cache, cache_folder) = scratch_cache("resident-life");
    let good = [
        claim("(x : ℤ) : x = x", "rfl"),
        claim("(x : ℤ) : x + 0 = x", "simp"),
        claim("(x : ℕ) : x = x", "rfl"),
    ];
    let checked = check_resident(&mut resident, &project, &good, Some(&cache)).unwrap();
    assert!(checked.verdicts.iter().all(|v| *v == Verdict::Accepted));
    assert_eq!((starts(&folder), resident.starts()), (1, 1));

    // A crash, a hang, and garbage: not checked, not stored, and the next
    // claim gets a new checker.
    for (n, word) in ["CRASH", "HANG", "GARBAGE"].into_iter().enumerate() {
        let bad = claim(&format!("({word} : ℤ) : {word} = {word}"), "rfl");
        let checked = check_resident(
            &mut resident,
            &project,
            std::slice::from_ref(&bad),
            Some(&cache),
        )
        .unwrap();
        assert!(
            matches!(&checked.verdicts[0], Verdict::Rejected(r) if r.starts_with("not checked")),
            "{word}: {:?}",
            checked.verdicts[0]
        );
        assert!(!resident.is_running(), "{word}");
        let again = check_resident(&mut resident, &project, &[bad], Some(&cache)).unwrap();
        assert_eq!(
            again.cached, 0,
            "{word}: a failure of the checker was stored"
        );
        assert_eq!(starts(&folder), 2 + 2 * n, "{word}");
    }
    let checked = check_resident(&mut resident, &project, &good[..1], None).unwrap();
    assert_eq!(checked.verdicts[0], Verdict::Accepted);
    assert!(resident.is_running());

    // Verdicts stored by the resident path never answer for the fresh path.
    let fresh = check_fresh(&project, &good, Some(&cache));
    assert!(!matches!(fresh, Ok(c) if c.cached > 0));
    let repeat = check_resident(&mut resident, &project, &good, Some(&cache)).unwrap();
    assert_eq!(repeat.cached, 3);

    // Idle: stopped, and started again when needed.
    std::thread::sleep(Duration::from_millis(400));
    assert!(resident.stop_if_idle());
    assert!(!resident.is_running());
    let before = starts(&folder);
    check_resident(&mut resident, &project, &good[1..2], None).unwrap();
    assert_eq!(starts(&folder), before + 1);
    resident.stop();
    assert!(!resident.is_running());
    let _ = std::fs::remove_dir_all(folder);
    let _ = std::fs::remove_dir_all(cache_folder);
}

#[cfg(unix)]
#[test]
#[ignore = "slow: starts processes"]
fn a_replaced_checker_does_not_answer_under_the_old_ones_identity() {
    const CHILD_FOLDER: &str = "VERIN_REPLACED_CHECKER_TEST_FOLDER";
    if let Some(folder) = std::env::var_os(CHILD_FOLDER) {
        let folder = PathBuf::from(folder);
        let project = LeanProject::unchecked(&folder, OsString::new(), "stand-in");
        let first = claim("(x : ℤ) : x = x", "rfl");
        verin_lean::check(&project, &[first], None).unwrap();
        let second = claim("(x : ℕ) : x = x", "rfl");
        verin_lean::check(&project, std::slice::from_ref(&second), None).unwrap();
        assert_eq!(starts(&folder), 1);
        // The same path, another program.
        let script = folder.join("angreal-check");
        let text = std::fs::read_to_string(&script).unwrap();
        std::fs::write(&script, format!("{text}# another build\n")).unwrap();
        verin_lean::check(&project, &[second], None).unwrap();
        assert_eq!(starts(&folder), 2);
        verin_lean::stop_resident_checker();
        return;
    }

    // The checker is named by the environment, so set it on a child only.
    let folder = std::env::temp_dir().join(format!("verin-replaced-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let script = stand_in(&folder);
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "resident::a_replaced_checker_does_not_answer_under_the_old_ones_identity",
            "--ignored",
        ])
        .env(CHILD_FOLDER, &folder)
        .env("ANGREAL_CHECK", &script)
        .output()
        .unwrap();
    std::fs::remove_dir_all(folder).unwrap();
    assert!(
        child.status.success(),
        "{}",
        String::from_utf8_lossy(&child.stdout)
    );
}

/// The real checker, or `None` (with a note) when there is none.
fn real_checker() -> Option<ResidentChecker> {
    match checker().expect("ANGREAL_CHECK") {
        Some(path) => Some(ResidentChecker::new(&path)),
        None => {
            eprintln!("skipped: no angreal-check (set ANGREAL_CHECK or put it on PATH)");
            None
        }
    }
}

/// A whole claim file, as Verin writes it, around `body` (lines 10 on).
fn file(body: &str) -> String {
    format!(
        "-- Generated by Verin: certificate claims to check. Do not edit.\n\
         import Mathlib.Analysis.Complex.Order\nimport Mathlib.Tactic.Ring\n\n\
         set_option linter.unusedSimpArgs false\nopen scoped ComplexOrder Classical\n\n\
         namespace VerinCertificate\n\n{body}\nend VerinCertificate\n"
    )
}

#[test]
#[ignore = "slow: runs the resident checker"]
fn the_resident_checker_accepts_only_what_lean_proves() {
    let Some(mut resident) = real_checker() else {
        return;
    };
    let project = project();
    let (cache, folder) = scratch_cache("resident-verdicts");
    let claims = [
        claim(
            "(x y : ℤ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2",
            "ring1",
        ),
        // False.
        claim("(x y : ℤ) : (x + y) ^ 2 = x ^ 2 + y ^ 2", "ring1"),
        // Compiled code (`Lean.ofReduceBool`).
        claim(": (2 : ℕ) + 2 = 4", "decide +native"),
        // `sorry` under another name, which the word filter lets through.
        claim("(x : ℤ) : x = x + 1", "exact sorryAx _ false"),
    ];
    let checked = check_resident(&mut resident, &project, &claims, Some(&cache)).unwrap();
    assert_eq!(checked.verdicts[0], Verdict::Accepted);
    // Each for its own reason: Lean's error, the compiled-code axiom, `sorry`.
    for (verdict, why) in checked.verdicts[1..]
        .iter()
        .zip(["ring failed", "_native", "sorryAx"])
    {
        assert!(
            matches!(verdict, Verdict::Rejected(r) if r.contains(why) && !r.starts_with("not checked")),
            "{why}: {verdict:?}"
        );
    }
    assert_eq!(resident.starts(), 1);
    // All final: the repeat comes from the cache.
    let again = check_resident(&mut resident, &project, &claims, Some(&cache)).unwrap();
    assert_eq!(
        (again.cached, again.verdicts),
        (claims.len(), checked.verdicts)
    );

    // Below the claim filter: files Verin would never write.
    let name = "VerinCertificate.claim_0123456789abcdef";
    let statement = "∀ (x : ℤ), x + 0 = x";
    let expected = format!("open scoped ComplexOrder Classical in {statement}");
    let mut judge_file = |body: &str, expected: &str| {
        let text = file(body);
        let lines = (10, text.lines().count());
        resident.check_text(&project, &text, name, expected, lines)
    };
    let proof = "theorem claim_0123456789abcdef (x : ℤ) : x + 0 = x := by simp\n";
    assert_eq!(judge_file(proof, &expected), Judgement::Accepted);
    let rejected = |judgement: Judgement, why: &str| {
        matches!(&judgement, Judgement::Rejected(r) if r.contains(why)) || {
            eprintln!("expected a rejection for {why}: {judgement:?}");
            false
        }
    };
    // A new axiom.
    assert!(rejected(
        judge_file(
            "axiom bad : ∀ (x : ℤ), x + 0 = x\n\
         theorem claim_0123456789abcdef (x : ℤ) : x + 0 = x := bad x\n",
            &expected
        ),
        "declares the axiom"
    ));
    // `sorry`.
    assert!(rejected(
        judge_file(
            "theorem claim_0123456789abcdef (x : ℤ) : x + 0 = x := by sorry\n",
            &expected
        ),
        "sorryAx"
    ));
    // `native_decide`.
    assert!(rejected(
        judge_file(
            "theorem claim_0123456789abcdef : (2 : ℕ) + 2 = 4 := by native_decide\n",
            "(2 : ℕ) + 2 = 4"
        ),
        "native_decide"
    ));
    // A true theorem under the right name, but not the statement expected:
    // a weaker one, and one that means something else through a definition
    // the file makes.
    assert!(rejected(
        judge_file(
            "theorem claim_0123456789abcdef : (0 : ℤ) + 0 = 0 := by simp\n",
            &expected
        ),
        "expected type"
    ));
    assert!(rejected(
        judge_file(
            "def P : Prop := True\ntheorem claim_0123456789abcdef : P := trivial\n",
            &expected
        ),
        "expected type"
    ));
    // The right statement under another name.
    assert!(rejected(
        judge_file("theorem other (x : ℤ) : x + 0 = x := by simp\n", &expected),
        "was not added"
    ));

    // Verdicts of the two paths never answer for each other.
    let fresh = check_fresh(&project, &claims[..1], Some(&cache)).unwrap();
    assert_eq!((fresh.cached, fresh.lean_runs), (0, 1));
    resident.stop();

    // A time limit: not checked, never rejected or accepted.
    let limits = Limits {
        request: Duration::from_millis(1),
        ..Limits::default()
    };
    let path = checker().unwrap().unwrap();
    let mut hurried = ResidentChecker::with_command(vec![path.clone().into()], &path, limits);
    let timed_out = check_resident(&mut hurried, &project, &claims[..1], None).unwrap();
    assert!(
        matches!(&timed_out.verdicts[0], Verdict::Rejected(r) if r.contains("not checked") && r.contains("time limit")),
        "{:?}",
        timed_out.verdicts[0]
    );
    let _ = std::fs::remove_dir_all(folder);
}
