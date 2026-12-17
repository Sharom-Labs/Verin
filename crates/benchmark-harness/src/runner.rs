//! `just bench`: run the selected workloads in child processes, check their
//! results, judge them against this machine's baselines with the test
//! runner's rules, compare them with the stored reference numbers, and
//! write a dated JSON result.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use cedar_test_runner::baselines::UpdateMode;
use cedar_test_runner::classification::{
    ContentionEstimate, Finding, Policy, classify_test, contention_factor, estimate_contention,
    neighbor_ratios, wall_ratio,
};
use cedar_test_runner::measurement::{Metrics, Observation, Tier};
use cedar_test_runner::report::{describe, thousands};
use cedar_test_runner::{calibration, environment};
use serde_json::{Value, json};

use crate::definitions::{self, Definitions, Workload};
use crate::measurement::{self, Aggregate, ChildRun};
use crate::options::Options;

/// The benchmark policy: the test runner's rules with tolerances sized to
/// the measured noise of whole-workload instruction counts (see
/// `docs/measurements/2026-12-17-first-benchmarks.md`), and regressions
/// always failing.
pub fn policy() -> Policy {
    Policy {
        instruction_tolerance: 0.05,
        instruction_slack: 300,
        fail_on_regression: true,
        ..Policy::default()
    }
}

/// The repository this harness was built from.
pub fn repository_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."))
}

pub(crate) fn git(root: &Path, arguments: &[&str]) -> Option<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(arguments)
        .output()
        .ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_string())
}

/// Wall time is only useful below a one-minute load of four and without
/// a gate. If either observation cannot be made, withhold it.
pub(crate) fn machine_quiet() -> bool {
    fn output(program: &str, arguments: &[&str]) -> Option<String> {
        let output = Command::new(program)
            .args(arguments)
            .env("LC_ALL", "C")
            .output()
            .ok()?;
        if output.status.success() {
            String::from_utf8(output.stdout).ok()
        } else {
            None
        }
    }
    let load = output("uptime", &[]).and_then(|text| {
        // macOS: "load averages: 1.00 ..."; Linux: "load average: 1.00, ...".
        text.rsplit_once(':')?
            .1
            .split_whitespace()
            .next()?
            .trim_end_matches(',')
            .parse::<f64>()
            .ok()
    });
    load.is_some_and(|load| load < 4.0)
        && output("ps", &["-ax", "-o", "command="]).is_some_and(|processes| {
            !processes.lines().any(|process| {
                process
                    .split_whitespace()
                    .any(|word| word == "gate.py" || word.ends_with("/gate.py"))
            })
        })
}

/// Where per-machine benchmark data lives: beside the test runner's
/// baselines in the git common directory (shared by every worktree, never
/// committed).
fn machine_directory(root: &Path, name: &str) -> PathBuf {
    match git(
        root,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    ) {
        Some(common) => PathBuf::from(common).join(name),
        None => root.join("target").join(name),
    }
}

/// Checks that definitions and programs (their ids) match one to one.
pub fn check_programs(definitions: &Definitions, programs: &[String]) -> Result<(), String> {
    let mut seen = std::collections::HashSet::new();
    let twice: Vec<&String> = programs.iter().filter(|id| !seen.insert(*id)).collect();
    if !twice.is_empty() {
        return Err(format!("programs listed twice: {twice:?}"));
    }
    let defined: Vec<&str> = definitions
        .workloads
        .iter()
        .map(|w| w.id.as_str())
        .collect();
    let missing: Vec<&str> = defined
        .iter()
        .copied()
        .filter(|id| !programs.iter().any(|program| program == id))
        .collect();
    let undefined: Vec<&String> = programs
        .iter()
        .filter(|id| !defined.contains(&id.as_str()))
        .collect();
    if !missing.is_empty() {
        return Err(format!("workloads without a program: {missing:?}"));
    }
    if !undefined.is_empty() {
        return Err(format!("programs without a definition: {undefined:?}"));
    }
    Ok(())
}

/// The calibration loop's median time, in nanoseconds.
fn calibrate() -> u64 {
    calibration::measure(15)
}

/// Everything known about one workload after a run.
#[derive(Clone, Debug)]
pub struct WorkloadReport<'a> {
    pub workload: &'a Workload,
    pub aggregate: Aggregate,
    pub correct: bool,
    pub findings: Vec<Finding>,
    pub baseline_instructions: Option<u64>,
}

/// Instructions of a reference with its harness floor subtracted.
pub fn reference_net(definitions: &Definitions, workload: &Workload, system: &str) -> Option<u64> {
    let reference = workload.references.get(system)?;
    let floor = definitions
        .reference_runs
        .get(&reference.run)
        .map_or(0, |run| run.floor_instructions);
    reference
        .instructions
        .map(|count| count.saturating_sub(floor))
}

/// Short label of a workload id for tables.
pub fn short(id: &str) -> &str {
    id.rsplit_once(':').map_or(id, |(_, tail)| tail)
}

fn ratio_text(numerator: Option<u64>, denominator: Option<u64>) -> String {
    match (numerator, denominator) {
        (Some(n), Some(d)) if d > 0 => format!("{:.3}", n as f64 / d as f64),
        _ => "–".to_string(),
    }
}

fn optional_thousands(value: Option<u64>) -> String {
    value.map_or_else(|| "–".to_string(), thousands)
}

/// A dated file name: `2026-12-17T153012Z-abcdef123456`.
pub fn dated_name(commit: &str) -> String {
    let seconds = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_secs());
    let (year, month, day) = civil_date(seconds / 86_400);
    let time = seconds % 86_400;
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}{:02}{:02}Z-{}",
        time / 3600,
        time / 60 % 60,
        time % 60,
        &commit[..commit.len().min(12)]
    )
}

/// Days since 1970-01-01 to (year, month, day), proleptic Gregorian.
pub fn civil_date(days: u64) -> (i64, u64, u64) {
    let z = days as i64 + 719_468;
    let era = z.div_euclid(146_097);
    let day_of_era = z.rem_euclid(146_097);
    let year_of_era =
        (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let shifted_month = (5 * day_of_year + 2) / 153;
    let day = (day_of_year - (153 * shifted_month + 2) / 5 + 1) as u64;
    let month = if shifted_month < 10 {
        shifted_month + 3
    } else {
        shifted_month - 9
    } as u64;
    let year = year_of_era + era * 400 + i64::from(month <= 2);
    (year, month, day)
}

/// Runs the plain benchmark (no comparison). Returns whether it failed.
/// `programs` are the ids of the workload programs in this build (the
/// current executable, which the runner starts as its children).
pub fn run(options: &Options, programs: &[String], default_threads: usize) -> Result<bool, String> {
    let root = repository_root();
    let definitions = definitions::load(&root)?;
    check_programs(&definitions, programs)?;
    let selected: Vec<&Workload> = definitions
        .workloads
        .iter()
        .filter(|workload| options.selects(&workload.id))
        .collect();
    if selected.is_empty() {
        return Err("no workload matches".to_string());
    }
    let selected = crate::data::available(selected);
    if selected.is_empty() {
        return Ok(true);
    }
    let threads = options.threads.unwrap_or(default_threads);
    if let Some(commit) = &options.compare {
        return crate::compare::run(options, &root, &selected, commit, threads);
    }
    let ids: Vec<String> = selected.iter().map(|w| w.id.clone()).collect();

    let machine = environment::machine_key();
    let filename = if threads == default_threads {
        format!("{machine}.json")
    } else {
        format!("{machine}-threads-{threads}.json")
    };
    let baselines_path = machine_directory(&root, "cedar-benchmark-baselines").join(filename);
    let mut store = environment::load_baselines(&baselines_path, &machine);

    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    let quiet_before = machine_quiet();
    let calibration_before = calibrate();
    let mut runs: Vec<ChildRun> = Vec::new();
    let mut quiet = quiet_before;
    for round in 0..options.rounds() {
        eprintln!(
            "cedar-benchmarks: process {} of {} ({} workloads, {} runs each)",
            round + 1,
            options.rounds(),
            ids.len(),
            options.repeats
        );
        runs.push(measurement::run_child(
            &executable,
            &ids,
            options.repeats,
            options.threads,
        )?);
        quiet = quiet && machine_quiet();
    }
    let calibration_after = calibrate();
    let calibration_reference = store
        .calibration_reference()
        .unwrap_or(calibration_before.min(calibration_after));
    let factors = [
        contention_factor(&[calibration_before], calibration_reference),
        contention_factor(&[calibration_after], calibration_reference),
    ];

    let quiet = quiet && machine_quiet();
    let mut policy = policy();
    let mut reports: Vec<WorkloadReport<'_>> = Vec::new();
    for workload in &selected {
        let aggregate = measurement::aggregate(&workload.id, &runs);
        let correct = aggregate.error.is_none()
            && aggregate
                .result
                .as_deref()
                .is_some_and(|result| workload.expected.matches(result));
        reports.push(WorkloadReport {
            workload,
            aggregate,
            correct,
            findings: Vec::new(),
            baseline_instructions: store
                .summary(&workload.id)
                .and_then(|summary| summary.instructions),
        });
    }

    // Wall times, calibrated by the run's contention factor, then judged
    // as the test runner judges tests.
    let contention_now = factors.iter().copied().fold(1.0, f64::max);
    let metrics: Vec<Metrics> = reports
        .iter()
        .map(|report| Metrics {
            wall_nanoseconds: report
                .aggregate
                .wall_nanoseconds
                .filter(|_| quiet)
                .map(|wall| cedar_test_runner::classification::calibrate(wall, contention_now)),
            instructions: report.aggregate.instructions,
            engine_peak_bytes: report.aggregate.engine_peak_bytes,
            ..Metrics::default()
        })
        .collect();
    let ratios: Vec<(usize, Option<f64>)> = reports
        .iter()
        .zip(&metrics)
        .map(|(report, metrics)| {
            let ratio = store
                .summary(&report.workload.id)
                .and_then(|baseline| wall_ratio(metrics, &baseline));
            (0, ratio)
        })
        .collect();
    let known_ratios: Vec<f64> = ratios.iter().filter_map(|&(_, ratio)| ratio).collect();
    let mut contention: ContentionEstimate = estimate_contention(&factors, &known_ratios, &policy);
    contention.contended |= !quiet;
    // Alternate thread budgets have their own instruction baselines;
    // a different schedule is not a wall-time regression.
    if threads != default_threads {
        policy.speed_fails = false;
    }
    if contention.contended {
        policy.speed_fails = false;
    }
    let neighbors = neighbor_ratios(&ratios, &policy);
    for ((report, metrics), neighbor) in reports.iter_mut().zip(&metrics).zip(neighbors) {
        let observation = Observation {
            tier: Tier::Slow,
            metrics: *metrics,
            raw_wall_nanoseconds: report.aggregate.wall_nanoseconds.unwrap_or(0),
            contention: contention_now,
            engine_leaked_bytes: None,
            measured: true,
        };
        let baseline = store.summary(&report.workload.id);
        report.findings = classify_test(&observation, baseline.as_ref(), neighbor, &policy);
    }

    let failed = reports
        .iter()
        .any(|report| !report.correct || report.findings.iter().any(|f| f.fails(&policy)));
    let branch = environment::current_branch();
    let mode = options
        .baselines
        .unwrap_or(if branch.as_deref() == Some("main") {
            UpdateMode::Rolling
        } else {
            UpdateMode::NewTestsOnly
        });
    if mode != UpdateMode::Never {
        let passing: Vec<(&str, &Metrics)> = reports
            .iter()
            .zip(&metrics)
            .filter(|(report, _)| {
                report.correct && !report.findings.iter().any(|f| f.fails(&policy))
            })
            .map(|(report, metrics)| (report.workload.id.as_str(), metrics))
            .collect();
        store.update(passing, mode);
        if !contention.contended {
            store.record_calibration(calibration_before.min(calibration_after));
        }
        environment::save_baselines(&baselines_path, &store)?;
    }

    let commit = git(&root, &["rev-parse", "HEAD"]).unwrap_or_else(|| "unknown".to_string());
    let dirty = git(&root, &["status", "--porcelain"]).is_some_and(|status| !status.is_empty());
    let result = result_json(
        &definitions,
        &reports,
        &contention,
        &[calibration_before, calibration_after],
        &commit,
        dirty,
        &machine,
        options,
        mode,
        threads,
    );
    let results_directory = machine_directory(&root, "cedar-benchmark-results").join(&machine);
    std::fs::create_dir_all(&results_directory).map_err(|error| error.to_string())?;
    let result_path = results_directory.join(format!("{}.json", dated_name(&commit)));
    let text = serde_json::to_string_pretty(&result).map_err(|error| error.to_string())?;
    std::fs::write(&result_path, &text).map_err(|error| error.to_string())?;
    if let Some(path) = &options.result {
        std::fs::write(path, &text).map_err(|error| error.to_string())?;
    }

    print!(
        "{}",
        table(&definitions, &reports, &contention, &policy, threads)
    );
    println!(
        "\ncommit {}{}; {} processes x {} runs; machine {}; result {}",
        &commit[..commit.len().min(12)],
        if dirty { " (uncommitted changes)" } else { "" },
        options.rounds(),
        options.repeats,
        machine,
        result_path.display()
    );
    Ok(failed)
}

/// The human table.
pub fn table(
    definitions: &Definitions,
    reports: &[WorkloadReport<'_>],
    contention: &ContentionEstimate,
    policy: &Policy,
    threads: usize,
) -> String {
    use std::fmt::Write;
    let quiet = !contention.contended;
    let mut out = format!("threads per workload: {threads}\n");
    let _ = writeln!(
        out,
        "{:<44} {:>12} {:>6} {:>5} {:>10} {:>10} {:>8} {:>8} {:>13} {:>8} {:>13} {:>8}  status",
        "workload",
        "instructions",
        "spread",
        "IPC",
        "wall",
        "CPU",
        "eff.",
        "vs base",
        "symrs",
        "÷symrs",
        "SymPy",
        "÷SymPy"
    );
    for report in reports {
        let aggregate = &report.aggregate;
        let symrs = reference_net(definitions, report.workload, "symrs");
        let sympy = reference_net(definitions, report.workload, "sympy");
        let status = if !report.correct {
            match &aggregate.error {
                Some(error) => format!("ERROR {error}"),
                None => "WRONG RESULT".to_string(),
            }
        } else if let Some(finding) = report.findings.iter().find(|f| f.fails(policy)) {
            format!("REGRESSION {}", describe(finding))
        } else if report.findings.contains(&Finding::NewTest) {
            "ok (new baseline)".to_string()
        } else {
            "ok".to_string()
        };
        let _ = writeln!(
            out,
            "{:<44} {:>12} {:>6} {:>5} {:>10} {:>10} {:>8} {:>8} {:>13} {:>8} {:>13} {:>8}  {}",
            short(&report.workload.id),
            optional_thousands(aggregate.instructions),
            aggregate
                .process_spread()
                .map_or("–".to_string(), |spread| format!(
                    "{:.1}%",
                    spread * 100.0
                )),
            aggregate
                .instructions_per_cycle()
                .map_or("–".to_string(), |ipc| format!("{ipc:.2}")),
            match (quiet, aggregate.wall_nanoseconds) {
                (true, Some(wall)) => cedar_test_runner::report::duration(wall),
                _ => "busy".to_string(),
            },
            aggregate
                .cpu_nanoseconds
                .map_or("–".to_string(), cedar_test_runner::report::duration),
            aggregate
                .parallel_efficiency(threads)
                .filter(|_| quiet)
                .map_or("–".to_string(), |efficiency| format!(
                    "{:.1}%",
                    100.0 * efficiency
                )),
            ratio_text(aggregate.instructions, report.baseline_instructions),
            optional_thousands(symrs),
            ratio_text(aggregate.instructions, symrs),
            optional_thousands(sympy),
            ratio_text(aggregate.instructions, sympy),
            status
        );
    }
    let _ = writeln!(
        out,
        "\ninstructions: median per workload, measurement floor subtracted; ÷symrs and ÷SymPy are\n\
         Cedar over the stored reference (below 1: Cedar does less work); references have their\n\
         harness floor subtracted. Machine {} (calibration {:.2}x){}.",
        if contention.contended {
            "busy"
        } else {
            "quiet"
        },
        contention.calibration_factor,
        if contention.contended {
            ": wall times withheld, nothing fails for speed except instructions"
        } else {
            ""
        }
    );
    out
}

#[allow(clippy::too_many_arguments)]
fn result_json(
    definitions: &Definitions,
    reports: &[WorkloadReport<'_>],
    contention: &ContentionEstimate,
    calibration: &[u64],
    commit: &str,
    dirty: bool,
    machine: &str,
    options: &Options,
    mode: UpdateMode,
    threads: usize,
) -> Value {
    let policy = policy();
    let workloads: Vec<Value> = reports
        .iter()
        .map(|report| {
            let aggregate = &report.aggregate;
            let mut references = BTreeMap::new();
            for (system, reference) in &report.workload.references {
                let net = reference_net(definitions, report.workload, system);
                references.insert(
                    system.clone(),
                    json!({
                        "run": reference.run,
                        "instructions_net": net,
                        "ratio": match (aggregate.instructions, net) {
                            (Some(n), Some(d)) if d > 0 => Some(n as f64 / d as f64),
                            _ => None,
                        },
                    }),
                );
            }
            json!({
                "id": report.workload.id,
                "instructions": aggregate.instructions,
                "process_instructions": aggregate.process_instructions,
                "cycles": aggregate.cycles,
                "cpu_nanoseconds": aggregate.cpu_nanoseconds,
                "parallel_efficiency": aggregate.parallel_efficiency(threads).filter(|_| !contention.contended),
                "wall_nanoseconds": if contention.contended { None } else { aggregate.wall_nanoseconds },
                "engine_peak_bytes": aggregate.engine_peak_bytes,
                "samples": aggregate.samples,
                "correct": report.correct,
                "error": aggregate.error,
                "baseline_instructions": report.baseline_instructions,
                "findings": report.findings.iter().map(|finding| json!({
                    "kind": finding.kind(),
                    "description": describe(finding),
                    "fails": finding.fails(&policy),
                })).collect::<Vec<_>>(),
                "references": references,
            })
        })
        .collect();
    json!({
        "format": definitions::FORMAT,
        "kind": "cedar-benchmark-result",
        "commit": commit,
        "uncommitted_changes": dirty,
        "machine": machine,
        "profile": "release",
        "cache": "off",
        "threads": threads,
        "processes": options.rounds(),
        "runs_per_process": options.repeats,
        "baselines": format!("{mode:?}"),
        "calibration_nanoseconds": calibration,
        "contention": {
            "contended": contention.contended,
            "calibration_factor": contention.calibration_factor,
            "mass_ratio": contention.mass_ratio,
        },
        "workloads": workloads,
    })
}
