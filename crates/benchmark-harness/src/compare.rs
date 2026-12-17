//! `just bench --compare COMMIT`: a paired A/B of COMMIT's engine (A)
//! against this checkout (B).
//!
//! COMMIT's tree is exported (`git archive`) under
//! `target/benchmarks/compare/`, and this checkout's harness crates
//! (`benchmarks`, `benchmark-harness`, `test-counters`, `test-runner`) are
//! copied over it, so
//! both builds run the same programs and the same measurement code; only
//! the engine differs. When this checkout's programs need API COMMIT's
//! engine lacks, A falls back to COMMIT's own programs, then to its whole
//! harness (with a warning); workloads A doesn't have come out unmeasured.
//! Processes of the two builds alternate (A B, then B A, ...) so drift in
//! the machine hits both alike.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use cedar_test_runner::environment;
use cedar_test_runner::report::thousands;
use cedar_test_runner::statistics::median;
use serde_json::{Value, json};

use crate::definitions::{self, Workload};
use crate::measurement::{self, Aggregate, ChildRun};
use crate::options::Options;
use crate::runner::{dated_name, git, machine_quiet, short};

/// The harness crates copied over the exported tree.
const HARNESS_CRATES: &[&str] = &[
    "benchmarks",
    "benchmark-harness",
    "test-counters",
    "test-runner",
];

/// A change smaller than this is never called a difference, whatever the
/// noise of the run says: two A/A runs drifted by up to 2.1% on the largest
/// (allocation-heavy) workloads between processes.
const MINIMUM_CHANGE: f64 = 0.02;

/// Nor is a change of fewer instructions than this: separate builds of
/// identical code differ by up to about 200 instructions on the smallest
/// workloads (code layout; see the A/A run in
/// `docs/measurements/2026-12-17-first-benchmarks.md`).
const MINIMUM_INSTRUCTIONS: f64 = 300.0;

fn copy_directory(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|error| format!("{}: {error}", to.display()))?;
    for entry in std::fs::read_dir(from).map_err(|error| format!("{}: {error}", from.display()))? {
        let entry = entry.map_err(|error| error.to_string())?;
        let path = entry.path();
        let target = to.join(entry.file_name());
        if path.is_dir() {
            if entry.file_name() != "target" {
                copy_directory(&path, &target)?;
            }
        } else {
            std::fs::copy(&path, &target)
                .map_err(|error| format!("{}: {error}", path.display()))?;
        }
    }
    Ok(())
}

/// Extracts `paths` (or the whole tree when empty) of `commit` into
/// `directory`.
fn export(root: &Path, commit: &str, directory: &Path, paths: &[&str]) -> Result<(), String> {
    std::fs::create_dir_all(directory).map_err(|error| error.to_string())?;
    let mut archive = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["archive", "--format=tar", commit])
        .args(paths)
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|error| format!("cannot run git archive: {error}"))?;
    let stdout = archive.stdout.take().ok_or("git archive has no output")?;
    let extracted = Command::new("tar")
        .arg("-x")
        .arg("-C")
        .arg(directory)
        .stdin(stdout)
        .status()
        .map_err(|error| format!("cannot run tar: {error}"))?;
    let archived = archive.wait().map_err(|error| error.to_string())?;
    if !archived.success() || !extracted.success() {
        return Err(format!("could not export {commit} {paths:?}"));
    }
    Ok(())
}

/// How much of this checkout's harness goes over the exported tree.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Overlay {
    /// Every harness crate: same programs, same measurement code.
    Everything,
    /// The harness, but COMMIT's own programs, for when this checkout's
    /// programs use API the engine at COMMIT lacks.
    KeepTheirPrograms,
    /// None: COMMIT's harness as committed.
    Nothing,
}

/// The programs directory, relative to the tree root.
const PROGRAMS: &str = "crates/benchmarks/src/programs";

/// Exports `commit` to `directory` (once) and overlays this checkout's
/// harness crates as `overlay` says.
fn prepare(root: &Path, commit: &str, directory: &Path, overlay: Overlay) -> Result<(), String> {
    if !directory.join("Cargo.toml").exists()
        && let Err(error) = export(root, commit, directory, &[])
    {
        let _ = std::fs::remove_dir_all(directory);
        return Err(error);
    }
    for name in HARNESS_CRATES {
        let target = directory.join("crates").join(name);
        if target.exists() {
            std::fs::remove_dir_all(&target).map_err(|error| error.to_string())?;
        }
        if overlay == Overlay::Nothing {
            let path = format!("crates/{name}");
            // Older commits lack the crates split off since.
            if git(root, &["cat-file", "-e", &format!("{commit}:{path}")]).is_some() {
                export(root, commit, directory, &[&path])?;
            }
        } else {
            copy_directory(&root.join("crates").join(name), &target)?;
        }
    }
    if overlay == Overlay::KeepTheirPrograms {
        std::fs::remove_dir_all(directory.join(PROGRAMS)).map_err(|error| error.to_string())?;
        export(root, commit, directory, &[PROGRAMS])?;
    }
    Ok(())
}

/// Prepares and builds the A side, falling back to less of this
/// checkout's harness when it doesn't compile against COMMIT's engine
/// (new programs using new API). Workloads the fallback build doesn't
/// know come out unmeasured.
fn prepare_and_build(root: &Path, commit: &str, directory: &Path) -> Result<PathBuf, String> {
    let mut last = String::new();
    for overlay in [
        Overlay::Everything,
        Overlay::KeepTheirPrograms,
        Overlay::Nothing,
    ] {
        prepare(root, commit, directory, overlay)?;
        match build(directory) {
            Ok(binary) => {
                match overlay {
                    Overlay::Everything => {}
                    Overlay::KeepTheirPrograms => eprintln!(
                        "cedar-benchmarks: A uses its own programs (this checkout's need API it lacks); workloads it doesn't have are unmeasured"
                    ),
                    Overlay::Nothing => eprintln!(
                        "cedar-benchmarks: WARNING: A uses its own harness, so measurement code may differ between A and B; workloads it doesn't have are unmeasured"
                    ),
                }
                return Ok(binary);
            }
            Err(error) => last = error,
        }
    }
    Err(last)
}

/// Builds the harness in `directory` (release) and returns its binary.
fn build(directory: &Path) -> Result<PathBuf, String> {
    eprintln!(
        "cedar-benchmarks: building the comparison in {}",
        directory.display()
    );
    let status = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string()))
        .current_dir(directory)
        .args([
            "build",
            "--release",
            "--quiet",
            "--package",
            "cedar-benchmarks",
        ])
        .env("CARGO_TARGET_DIR", directory.join("target"))
        .status()
        .map_err(|error| format!("cannot run cargo: {error}"))?;
    if !status.success() {
        return Err(format!(
            "the comparison build failed in {} (does the engine at that commit have every API the programs use?)",
            directory.display()
        ));
    }
    let binary = directory
        .join("target")
        .join("release")
        .join(format!("cedar-benchmarks{}", std::env::consts::EXE_SUFFIX));
    Ok(binary)
}

/// The A/B verdict on one workload.
#[derive(Clone, Debug, PartialEq)]
pub struct Paired {
    pub ratio: Option<f64>,
    /// The larger relative spread of the two builds' process medians.
    pub noise: Option<f64>,
    pub verdict: &'static str,
}

/// Compares two aggregates: B over A, called a difference only beyond the
/// run's own noise.
pub fn pair(a: &Aggregate, b: &Aggregate) -> Paired {
    let ratio = match (a.instructions, b.instructions) {
        (Some(a), Some(b)) if a > 0 => Some(b as f64 / a as f64),
        _ => None,
    };
    let noise = match (a.process_spread(), b.process_spread()) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (x, y) => x.or(y),
    };
    let size = a.instructions.unwrap_or(0).max(1) as f64;
    let threshold = noise
        .unwrap_or(0.0)
        .max(MINIMUM_CHANGE)
        .max(MINIMUM_INSTRUCTIONS / size);
    let verdict = match ratio {
        None => "unmeasured",
        Some(ratio) if ratio > 1.0 + threshold => "slower",
        Some(ratio) if ratio < 1.0 - threshold => "faster",
        Some(_) => "same",
    };
    Paired {
        ratio,
        noise,
        verdict,
    }
}

pub fn run(
    options: &Options,
    root: &Path,
    selected: &[&Workload],
    commit: &str,
    threads: usize,
) -> Result<bool, String> {
    let full = git(
        root,
        &["rev-parse", "--verify", &format!("{commit}^{{commit}}")],
    )
    .ok_or_else(|| format!("{commit:?} is not a commit"))?;
    let current = git(root, &["rev-parse", "HEAD"]).unwrap_or_else(|| "unknown".to_string());
    let dirty = git(root, &["status", "--porcelain"]).is_some_and(|status| !status.is_empty());
    let directory = root
        .join("target")
        .join("benchmarks")
        .join("compare")
        .join(&full[..12]);
    let baseline_binary = prepare_and_build(root, &full, &directory)?;
    let current_binary = std::env::current_exe().map_err(|error| error.to_string())?;

    let ids: Vec<String> = selected.iter().map(|w| w.id.clone()).collect();
    let (mut a_runs, mut b_runs): (Vec<ChildRun>, Vec<ChildRun>) = (Vec::new(), Vec::new());
    let mut quiet = machine_quiet();
    for round in 0..options.rounds() {
        eprintln!(
            "cedar-benchmarks: round {} of {} (A = {}, B = this checkout)",
            round + 1,
            options.rounds(),
            &full[..12]
        );
        let a_first = round % 2 == 0;
        for side in [a_first, !a_first] {
            if side {
                a_runs.push(measurement::run_child(
                    &baseline_binary,
                    &ids,
                    options.repeats,
                    options.threads,
                )?);
            } else {
                b_runs.push(measurement::run_child(
                    &current_binary,
                    &ids,
                    options.repeats,
                    options.threads,
                )?);
            }
            quiet = quiet && machine_quiet();
        }
    }

    let mut failed = false;
    let mut rows = Vec::new();
    let mut log_ratios = Vec::new();
    println!("threads per workload: {threads}");
    println!(
        "{:<44} {:>13} {:>13} {:>7} {:>6}  verdict",
        "workload", "A", "B", "B/A", "noise"
    );
    for workload in selected {
        let a = measurement::aggregate(&workload.id, &a_runs);
        let b = measurement::aggregate(&workload.id, &b_runs);
        let correct = |aggregate: &Aggregate| {
            aggregate.error.is_none()
                && aggregate
                    .result
                    .as_deref()
                    .is_some_and(|result| workload.expected.matches(result))
        };
        let paired = pair(&a, &b);
        if !correct(&b) {
            failed = true;
        }
        if let Some(ratio) = paired.ratio {
            log_ratios.push(ratio.ln());
        }
        let new_in_b = a
            .error
            .as_deref()
            .is_some_and(|error| error.contains("no program with this id"));
        let verdict = match (correct(&a), correct(&b)) {
            (_, false) => "B WRONG RESULT".to_string(),
            (false, true) if new_in_b => "new (not in A)".to_string(),
            (false, true) => format!("{} (A gave a wrong result)", paired.verdict),
            _ => paired.verdict.to_string(),
        };
        println!(
            "{:<44} {:>13} {:>13} {:>7} {:>6}  {}",
            short(&workload.id),
            a.instructions.map_or("–".to_string(), thousands),
            b.instructions.map_or("–".to_string(), thousands),
            paired
                .ratio
                .map_or("–".to_string(), |ratio| format!("{ratio:.4}")),
            paired
                .noise
                .map_or("–".to_string(), |noise| format!("{:.2}%", noise * 100.0)),
            verdict
        );
        let measured = |side: &Aggregate| {
            json!({
                "instructions": side.instructions,
                "process_instructions": side.process_instructions,
                "cycles": side.cycles,
                "cpu_nanoseconds": side.cpu_nanoseconds,
                "wall_nanoseconds": side.wall_nanoseconds.filter(|_| quiet),
                "parallel_efficiency": side.parallel_efficiency(threads).filter(|_| quiet),
                "correct": correct(side),
            })
        };
        rows.push(json!({
            "id": workload.id,
            "a": measured(&a),
            "b": measured(&b),
            "ratio": paired.ratio,
            "noise": paired.noise,
            "verdict": paired.verdict,
        }));
    }
    let geometric_mean = (!log_ratios.is_empty())
        .then(|| (log_ratios.iter().sum::<f64>() / log_ratios.len() as f64).exp());
    let absolute: Vec<u64> = log_ratios
        .iter()
        .map(|value| (value.abs() * 1e6) as u64)
        .collect();
    let median_absolute = median(&absolute).map(|value| value as f64 / 1e6);
    println!(
        "\nB/A geometric mean {}; median |ln(B/A)| {} (an A/A run's value is the noise floor)",
        geometric_mean.map_or("–".to_string(), |mean| format!("{mean:.4}")),
        median_absolute.map_or("–".to_string(), |value| format!("{value:.4}"))
    );

    let machine = environment::machine_key();
    let result: Value = json!({
        "format": definitions::FORMAT,
        "kind": "cedar-benchmark-comparison",
        "a": full,
        "b": current,
        "b_uncommitted_changes": dirty,
        "machine": machine,
        "threads": threads,
        "processes_per_build": options.rounds(),
        "runs_per_process": options.repeats,
        "geometric_mean_ratio": geometric_mean,
        "median_absolute_log_ratio": median_absolute,
        "workloads": rows,
    });
    let directory = match git(
        root,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    ) {
        Some(common) => PathBuf::from(common).join("cedar-benchmark-results"),
        None => root.join("target").join("cedar-benchmark-results"),
    }
    .join(&machine);
    std::fs::create_dir_all(&directory).map_err(|error| error.to_string())?;
    let path = directory.join(format!(
        "{}-compare-{}.json",
        dated_name(&current),
        &full[..12]
    ));
    let text = serde_json::to_string_pretty(&result).map_err(|error| error.to_string())?;
    std::fs::write(&path, &text).map_err(|error| error.to_string())?;
    if let Some(extra) = &options.result {
        std::fs::write(extra, &text).map_err(|error| error.to_string())?;
    }
    println!("result {}", path.display());
    Ok(failed)
}
