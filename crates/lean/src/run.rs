//! Checking claims. Two ways, which the verdict cache keeps apart:
//!
//! - **Resident** ([`crate::resident`]): Angreal's `angreal-check` keeps
//!   Mathlib loaded between checks, and each claim is one request against
//!   that loaded environment. Used when the checker is found.
//! - **Fresh**: one Lean process per batch, many theorems per file (Lean and
//!   Mathlib take seconds to load; a theorem usually takes milliseconds). A
//!   claim is accepted only from a run in which Lean exited 0. When some
//!   claims of a batch fail, the others are checked again on their own in a
//!   second file, so a failing neighbour never lends or costs acceptance.

use std::collections::HashMap;
use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use crate::LeanError;
use crate::cache::VerdictCache;
use crate::claims::{LeanClaim, Verdict};
use crate::hash::{Hasher, hex};
use crate::output::{axiom_report, error_lines, has_unplaced_error, messages_in};
use crate::project::LeanProject;
use crate::resident::{self, ResidentChecker};

/// The longest one Lean run (or one resident request) may take.
pub(crate) const TIME_LIMIT: Duration = Duration::from_secs(900);

/// The namespace of generated theorems.
pub(crate) const NAMESPACE: &str = "VerinCertificate";

/// The verdicts of a [`check`], with what it cost.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    /// One verdict per claim, in order.
    pub verdicts: Vec<Verdict>,
    /// Claims answered from the cache.
    pub cached: usize,
    /// Lean runs: fresh Lean processes started, or 1 when the resident
    /// checker checked any claim.
    pub lean_runs: usize,
}

/// Checks `claims` in `project`, answering what it can from `cache` and
/// storing the new definitive verdicts there. Uses the resident checker
/// when one is found ([`resident::checker`]), else a fresh Lean process.
pub fn check(
    project: &LeanProject,
    claims: &[LeanClaim],
    cache: Option<&VerdictCache>,
) -> Result<Checked, LeanError> {
    match resident::checker()? {
        Some(checker) => resident::with_shared(&checker, |resident| {
            check_resident(resident, project, claims, cache)
        }),
        None => check_fresh(project, claims, cache),
    }
}

/// [`check`] through `resident`: one request per claim, each against the
/// loaded imports and nothing else.
pub fn check_resident(
    resident: &mut ResidentChecker,
    project: &LeanProject,
    claims: &[LeanClaim],
    cache: Option<&VerdictCache>,
) -> Result<Checked, LeanError> {
    let identity = format!("{}\nchecker {}", project.identity, resident.fingerprint());
    check_pending(project, &identity, claims, cache, |pending| {
        // Claims with the same imports one after another: the checker
        // imports again only when the header changes.
        let mut order: Vec<usize> = (0..pending.len()).collect();
        order.sort_by(|&a, &b| pending[a].imports.cmp(&pending[b].imports));
        let mut results = vec![(Verdict::Rejected(String::new()), false); pending.len()];
        for index in order {
            results[index] = resident.check_claim(project, pending[index])?;
        }
        Ok((results, 1))
    })
}

/// [`check`] in fresh Lean processes: one per batch, and one more when some
/// claims of the batch fail.
pub fn check_fresh(
    project: &LeanProject,
    claims: &[LeanClaim],
    cache: Option<&VerdictCache>,
) -> Result<Checked, LeanError> {
    // Old fresh verdicts cannot distinguish an incomplete axiom report
    // from a disallowed axiom. Do not invalidate resident verdicts.
    let identity = format!("{}\nfresh protocol 2", project.identity);
    check_pending(project, &identity, claims, cache, |batch| {
        let mut lean_runs = 0;
        let (first, definitive) = run_batch(project, batch)?;
        lean_runs += 1;
        // Each verdict with whether it is final (and goes in the cache):
        // acceptance only from a clean run; a rejection inside the claim
        // always.
        let mut results: Vec<(Verdict, bool)> = first
            .into_iter()
            .map(|verdict| {
                let store = definitive || verdict != Verdict::Accepted;
                (verdict, store)
            })
            .collect();
        // A failed run: check the claims that passed in it again, alone.
        let retry: Vec<usize> = if definitive {
            Vec::new()
        } else {
            (0..batch.len())
                .filter(|&i| results[i].0 == Verdict::Accepted)
                .collect()
        };
        if !retry.is_empty() {
            let again: Vec<&LeanClaim> = retry.iter().map(|&i| batch[i]).collect();
            let (second, clean) = run_batch(project, &again)?;
            lean_runs += 1;
            for (&i, verdict) in retry.iter().zip(second) {
                if !clean && verdict == Verdict::Accepted {
                    return Err(LeanError("Lean did not finish a clean retry".into()));
                }
                results[i] = (verdict, true);
            }
        }
        Ok((results, lean_runs))
    })
}

/// The part of every check around Lean: refusals, the cache under
/// `identity`, and repeated claims. `lean` checks the distinct claims left
/// and returns each verdict with whether it is final (and goes in the
/// cache), and the Lean runs it made.
fn check_pending(
    project: &LeanProject,
    identity: &str,
    claims: &[LeanClaim],
    cache: Option<&VerdictCache>,
    lean: impl FnOnce(&[&LeanClaim]) -> Result<(Vec<(Verdict, bool)>, usize), LeanError>,
) -> Result<Checked, LeanError> {
    let mut verdicts: Vec<Option<Verdict>> = vec![None; claims.len()];
    let mut cached = 0;
    // Distinct claims still to check, each with the positions asking for it.
    let mut pending: Vec<(&LeanClaim, Vec<usize>)> = Vec::new();
    let mut seen: HashMap<&LeanClaim, usize> = HashMap::new();
    for (index, claim) in claims.iter().enumerate() {
        if let Some(reason) = claim.refusal() {
            verdicts[index] = Some(Verdict::Rejected(reason));
        } else if !project.osr_replay && claim.imports.iter().any(|m| m == "VerinOSR.Replay") {
            verdicts[index] = Some(Verdict::Rejected(
                "Rubi replay needs the opt-in lean-osr project (VERIN_OSR_LEAN)".into(),
            ));
        } else if let Some(verdict) = cache.and_then(|cache| cache.get(identity, claim)) {
            verdicts[index] = Some(verdict);
            cached += 1;
        } else if let Some(&slot) = seen.get(claim) {
            pending[slot].1.push(index);
        } else {
            seen.insert(claim, pending.len());
            pending.push((claim, vec![index]));
        }
    }
    let mut lean_runs = 0;
    if !pending.is_empty() {
        let batch: Vec<&LeanClaim> = pending.iter().map(|(claim, _)| *claim).collect();
        let (results, runs) = lean(&batch)?;
        lean_runs = runs;
        for ((claim, positions), (verdict, store)) in pending.iter().zip(results) {
            if store && let Some(cache) = cache {
                cache.put(identity, claim, &verdict);
            }
            for &position in positions {
                verdicts[position] = Some(verdict.clone());
            }
        }
    }
    Ok(Checked {
        verdicts: verdicts
            .into_iter()
            .map(|verdict| verdict.unwrap_or(Verdict::Rejected(String::new())))
            .collect(),
        cached,
        lean_runs,
    })
}

/// The theorem name of a claim: from its content, so a file's text is a
/// function of its claims. The whole digest: two claims of one file with the
/// same name would both be rejected.
pub(crate) fn theorem_name(claim: &LeanClaim) -> String {
    let mut hasher = Hasher::new();
    for module in &claim.imports {
        hasher.text(module);
    }
    hasher.text(&claim.statement);
    hasher.text(&claim.proof);
    format!("claim_{}", hex(hasher.finish()))
}

/// The Lean file holding `claims`: its text, each claim's lines (1-based,
/// inclusive), and each theorem's full name. With `print_axioms`, each
/// theorem is followed by its `#print axioms` report.
pub(crate) fn claims_file(
    claims: &[&LeanClaim],
    print_axioms: bool,
) -> (String, Vec<(usize, usize)>, Vec<String>) {
    // `ComplexOrder` (opened below) is defined in Mathlib's complex order.
    let mut imports: Vec<&str> = claims
        .iter()
        .flat_map(|claim| claim.imports.iter().map(String::as_str))
        .chain(["Mathlib.Analysis.Complex.Order"])
        .collect();
    imports.sort_unstable();
    imports.dedup();
    let mut text =
        String::from("-- Generated by Verin: certificate claims to check. Do not edit.\n");
    for module in &imports {
        text.push_str(&format!("import {module}\n"));
    }
    text.push_str(&format!(
        "\nset_option linter.unusedSimpArgs false\n{OPENS}\n\nnamespace {NAMESPACE}\n"
    ));
    let mut ranges = Vec::new();
    let mut names = Vec::new();
    for claim in claims {
        let name = theorem_name(claim);
        text.push('\n');
        let first = text.lines().count() + 1;
        text.push_str(&format!(
            "theorem {name} {} := by\n{}",
            claim.statement, claim.proof
        ));
        if !claim.proof.ends_with('\n') {
            text.push('\n');
        }
        if print_axioms {
            text.push_str(&format!("#print axioms {NAMESPACE}.{name}\n"));
        }
        ranges.push((first, text.lines().count()));
        names.push(format!("{NAMESPACE}.{name}"));
    }
    text.push_str(&format!("\nend {NAMESPACE}\n"));
    (text, ranges, names)
}

/// What every claim may use without saying so.
pub(crate) const OPENS: &str = "open scoped ComplexOrder Classical";

/// Runs Lean once on `claims`. Each verdict is `Accepted` only if no error
/// fell inside the claim and its axioms are standard; the flag says the
/// run was clean (Lean exited 0 with nothing unexplained), so `Accepted`
/// verdicts are final.
fn run_batch(
    project: &LeanProject,
    claims: &[&LeanClaim],
) -> Result<(Vec<Verdict>, bool), LeanError> {
    let (text, ranges, names) = claims_file(claims, true);
    let file = scratch_file();
    std::fs::write(&file, &text)
        .map_err(|error| LeanError(format!("could not write {}: {error}", file.display())))?;
    let result = run_lean(project, &file);
    let _ = std::fs::remove_file(&file);
    let (success, output) = result?;
    let file_name = file.to_string_lossy();
    if has_unplaced_error(&output, &file_name) {
        return Err(LeanError(format!("Lean failed:\n{output}")));
    }
    let errors = error_lines(&output, &file_name);
    if errors
        .iter()
        .any(|&line| !ranges.iter().any(|&(a, b)| (a..=b).contains(&line)))
    {
        return Err(LeanError(format!(
            "Lean reported an error outside the claims (imports or setup):\n{output}"
        )));
    }
    if !success && errors.is_empty() {
        return Err(LeanError(format!(
            "Lean failed without a claim diagnostic:\n{output}"
        )));
    }
    let verdicts = ranges
        .iter()
        .zip(&names)
        .map(|(&(first, last), name)| {
            if errors.iter().any(|line| (first..=last).contains(line)) {
                return Ok(Verdict::Rejected(messages_in(
                    &output, &file_name, first, last,
                )));
            }
            match axiom_report(&output, name) {
                Some(true) => Ok(Verdict::Accepted),
                Some(false) => Ok(Verdict::Rejected(format!(
                    "'{name}' does not use only the standard axioms"
                ))),
                None => Err(LeanError(format!(
                    "Lean gave no complete, unique axiom report for '{name}'"
                ))),
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok((verdicts, success && errors.is_empty()))
}

fn scratch_file() -> std::path::PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.subsec_nanos());
    std::env::temp_dir().join(format!(
        "verin-lean-{}-{nanos}-{}.lean",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    ))
}

/// Runs `lean file`; whether it exited 0, and its output.
fn run_lean(project: &LeanProject, file: &Path) -> Result<(bool, String), LeanError> {
    let mut child = Command::new(&project.lean)
        .arg(file)
        .env("LEAN_PATH", &project.lean_path)
        .current_dir(&project.root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| LeanError(format!("could not start Lean: {error}")))?;
    let reader = |pipe: Option<Box<dyn Read + Send>>| {
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            if let Some(mut pipe) = pipe {
                pipe.read_to_end(&mut bytes)?;
            }
            Ok::<_, std::io::Error>(bytes)
        })
    };
    let stdout = reader(
        child
            .stdout
            .take()
            .map(|p| Box::new(p) as Box<dyn Read + Send>),
    );
    let stderr = reader(
        child
            .stderr
            .take()
            .map(|p| Box::new(p) as Box<dyn Read + Send>),
    );
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if start.elapsed() > TIME_LIMIT => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(LeanError(format!(
                    "Lean took longer than {} seconds",
                    TIME_LIMIT.as_secs()
                )));
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(error) => return Err(LeanError(format!("waiting for Lean failed: {error}"))),
        }
    };
    let mut output = String::new();
    for reader in [stdout, stderr] {
        let bytes = reader
            .join()
            .map_err(|_| LeanError("Lean output reader failed".into()))?
            .map_err(|e| LeanError(format!("reading Lean output failed: {e}")))?;
        output.push_str(&String::from_utf8_lossy(&bytes));
        output.push('\n');
    }
    // Lean uses status 1 for ordinary elaboration errors. A signal or
    // another exit code invalidates even a batch with earlier diagnostics.
    if !matches!(status.code(), Some(0 | 1))
        || output.lines().any(|line| {
            let line = line.trim().to_ascii_lowercase();
            line.contains("out of memory")
                || line.contains("stack overflow")
                || line.contains("bad_alloc")
        })
    {
        return Err(LeanError(format!(
            "Lean terminated abnormally ({status}):\n{output}"
        )));
    }
    Ok((status.success(), output))
}
