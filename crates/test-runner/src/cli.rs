//! The `cedar-test-runner` command: options and the run itself.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use crate::baselines::UpdateMode;
use crate::cargo::{self, TestBinary};
use crate::classification::{
    Policy, calibrate, classify_test, contention_factor, edit_to_test_slide, estimate_contention,
    neighbor_ratios, wall_ratio,
};
use crate::environment;
use crate::execution::{self, Job, JobResult, RunContext, TestRun};
use crate::libtest::Outcome;
use crate::measurement::{Metrics, Observation, TestKey, Tier};
use crate::report::{RunReport, TestReport, bytes};
use crate::selection::{NoBehavioralDependents, PackageGraph, select};
use crate::statistics::{median, median_f64};

const USAGE: &str = "\
usage: cedar-test-runner [options]

  --tier regular|slow      which tier to run (default regular)
  --changed BASE           only crates changed since the merge base with BASE,
                           plus their dependents
  --package NAME, -p NAME  only this crate (repeatable)
  --workers N              test processes at once (default: all cores)
  --baselines MODE         auto (rolling on main, new tests elsewhere),
                           rolling, new, or never (default auto)
  --fail-on-regression     regressions fail the run, not only flag it
  --report PATH            JSON report (default target/test-runner/report.json)
  --timeout SECONDS        kill a test silent this long (default 60; slow 600)
";

/// Parsed command-line options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    pub tier: Tier,
    pub changed_since: Option<String>,
    pub packages: Vec<String>,
    pub workers: Option<usize>,
    /// `None` means automatic (by branch).
    pub baselines: Option<UpdateMode>,
    pub fail_on_regression: bool,
    pub report: Option<PathBuf>,
    /// `None`: 60 s for the regular tier, 600 s for slower tiers.
    pub timeout_seconds: Option<u64>,
}

impl Options {
    pub fn parse(arguments: impl IntoIterator<Item = String>) -> Result<Options, String> {
        let mut options = Options {
            tier: Tier::Regular,
            changed_since: None,
            packages: Vec::new(),
            workers: None,
            baselines: None,
            fail_on_regression: false,
            report: None,
            timeout_seconds: None,
        };
        let mut arguments = arguments.into_iter();
        while let Some(argument) = arguments.next() {
            let mut value = || {
                arguments
                    .next()
                    .ok_or_else(|| format!("{argument} needs a value"))
            };
            match argument.as_str() {
                "--tier" => {
                    options.tier = match value()?.as_str() {
                        "regular" => Tier::Regular,
                        "slow" => Tier::Slow,
                        other => {
                            return Err(format!(
                                "unknown tier {other:?} (expected regular or slow)"
                            ));
                        }
                    }
                }
                "--changed" => options.changed_since = Some(value()?),
                "--package" | "-p" => options.packages.push(value()?),
                "--workers" => {
                    let text = value()?;
                    let workers = text
                        .parse()
                        .map_err(|_| format!("--workers expects a number, not {text:?}"))?;
                    options.workers = Some(workers);
                }
                "--baselines" => {
                    options.baselines = match value()?.as_str() {
                        "auto" => None,
                        "rolling" => Some(UpdateMode::Rolling),
                        "new" => Some(UpdateMode::NewTestsOnly),
                        "never" => Some(UpdateMode::Never),
                        other => return Err(format!("unknown baselines mode {other:?}")),
                    }
                }
                "--fail-on-regression" => options.fail_on_regression = true,
                "--report" => options.report = Some(PathBuf::from(value()?)),
                "--timeout" => {
                    let text = value()?;
                    let seconds = text
                        .parse()
                        .map_err(|_| format!("--timeout expects seconds, not {text:?}"))?;
                    options.timeout_seconds = Some(seconds);
                }
                "--help" | "-h" => return Err(String::new()),
                other => return Err(format!("unknown option {other:?}")),
            }
        }
        Ok(options)
    }
}

/// Entry point of the binary.
pub fn main() -> ExitCode {
    let options = match Options::parse(std::env::args().skip(1)) {
        Ok(options) => options,
        Err(message) => {
            if !message.is_empty() {
                eprintln!("cedar-test-runner: {message}\n");
            }
            eprint!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match run(&options) {
        Ok(false) => ExitCode::SUCCESS,
        Ok(true) => ExitCode::FAILURE,
        Err(message) => {
            eprintln!("cedar-test-runner: {message}");
            ExitCode::from(2)
        }
    }
}

struct Listed {
    key: TestKey,
    binary: usize,
    tier: Option<Tier>,
    reason: Option<String>,
}

fn run(options: &Options) -> Result<bool, String> {
    let started = Instant::now();
    let metadata = cargo::metadata()?;
    let workspace_root = PathBuf::from(
        metadata["workspace_root"]
            .as_str()
            .ok_or("no workspace root")?,
    );
    let target_directory = PathBuf::from(
        metadata["target_directory"]
            .as_str()
            .ok_or("no target directory")?,
    );
    std::env::set_current_dir(&workspace_root).map_err(|error| error.to_string())?;
    let graph =
        PackageGraph::from_metadata(&metadata).ok_or("cannot read the workspace's packages")?;

    let (selected, scope): (Option<BTreeSet<String>>, String) = if !options.packages.is_empty() {
        for package in &options.packages {
            if !graph.directories.contains_key(package) {
                return Err(format!("no workspace crate named {package:?}"));
            }
        }
        (
            Some(options.packages.iter().cloned().collect()),
            "chosen crates".to_string(),
        )
    } else if let Some(base) = &options.changed_since {
        let files = environment::changed_files(&workspace_root, base)?;
        let selection = select(&graph, &workspace_root, &files, &NoBehavioralDependents);
        if selection.selected.is_empty() {
            println!("cedar-test-runner: no crate changed since {base}; nothing to test");
            return Ok(false);
        }
        let scope = if selection.everything {
            format!("changed since {base}: a workspace-wide file, so all crates")
        } else {
            format!(
                "changed since {base}: {}",
                selection
                    .changed
                    .iter()
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        (Some(selection.selected), scope)
    } else {
        (None, "all crates".to_string())
    };
    let packages: Vec<String> = selected
        .clone()
        .unwrap_or_else(|| graph.directories.keys().cloned().collect())
        .into_iter()
        .collect();

    let binaries = cargo::build(&graph, selected.as_ref())?;
    let build_milliseconds = milliseconds(started);

    let listed = list_all(&binaries)?;
    let mut jobs = Vec::new();
    let mut skipped = Vec::new();
    for (binary, _) in binaries.iter().enumerate() {
        let names: Vec<String> = listed
            .iter()
            .filter(|test| test.binary == binary && test.tier == Some(options.tier))
            .map(|test| test.key.name.clone())
            .collect();
        for chunk in execution::chunks(&names) {
            jobs.push(Job {
                binary,
                names: chunk,
                ignored: options.tier != Tier::Regular,
            });
        }
    }
    for test in listed
        .iter()
        .filter(|test| test.tier != Some(options.tier) && test.tier != Some(Tier::Regular))
    {
        skipped.push((test.key.id(), test.reason.clone()));
    }
    let tiers: BTreeMap<TestKey, Tier> = listed
        .iter()
        .filter_map(|test| Some((test.key.clone(), test.tier?)))
        .collect();

    let workers = options
        .workers
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, usize::from));
    let measurements_directory = target_directory.join("test-runner").join("measurements");
    std::fs::create_dir_all(&measurements_directory).map_err(|error| error.to_string())?;
    let mut library_directories: Vec<PathBuf> = binaries
        .first()
        .and_then(|binary| binary.executable.parent())
        .map(|deps| {
            [
                deps.to_path_buf(),
                deps.parent().unwrap_or(deps).to_path_buf(),
            ]
            .into()
        })
        .unwrap_or_default();
    library_directories.extend(environment::sysroot_library());
    let context = RunContext {
        measurements_directory,
        library_directories,
        workers,
        calibration_runs: 3,
        timeout: std::time::Duration::from_secs(
            options
                .timeout_seconds
                .unwrap_or(if options.tier == Tier::Regular {
                    60
                } else {
                    600
                })
                .max(1),
        ),
    };

    let mut policy = Policy {
        fail_on_regression: options.fail_on_regression,
        ..Policy::default()
    };
    let mut results = execution::run_jobs(&binaries, jobs, &context);

    // Repeat only tests over budget on their first run.
    let over_budget: Vec<(usize, String)> = results
        .iter()
        .flat_map(|result| result.runs.iter().map(move |run| (result.binary, run)))
        .filter(|(_, run)| {
            options.tier == Tier::Regular
                && run.outcome == Outcome::Passed
                && raw_wall(run).is_some_and(|wall| wall > policy.budget_nanoseconds)
        })
        .map(|(binary, run)| (binary, run.name.clone()))
        .collect();
    let repeats: Vec<Job> = over_budget
        .iter()
        .flat_map(|(binary, name)| {
            (0..policy.repeats_over_budget).map(|_| Job {
                binary: *binary,
                names: vec![name.clone()],
                ignored: false,
            })
        })
        .collect();
    // A crash later in the same process swallows the failure details of
    // earlier failed tests: run those alone once to capture them.
    let silent_failures: Vec<Job> = results
        .iter()
        .flat_map(|result| result.runs.iter().map(move |run| (result.binary, run)))
        .filter(|(_, run)| run.outcome == Outcome::Failed && run.failure_output.is_none())
        .map(|(binary, run)| Job {
            binary,
            names: vec![run.name.clone()],
            ignored: options.tier != Tier::Regular,
        })
        .collect();
    let details: BTreeMap<(usize, String), String> =
        execution::run_jobs(&binaries, silent_failures, &context)
            .into_iter()
            .flat_map(|result| {
                let binary = result.binary;
                result
                    .runs
                    .into_iter()
                    .filter_map(move |run| Some(((binary, run.name), run.failure_output?)))
            })
            .collect();
    for result in &mut results {
        for run in &mut result.runs {
            if run.failure_output.is_none() {
                run.failure_output = details.get(&(result.binary, run.name.clone())).cloned();
            }
        }
    }
    let first_pass_groups = results.len();
    let mut repeated = execution::run_jobs(&binaries, repeats, &context);
    for result in &mut repeated {
        result.group += first_pass_groups;
    }
    results.extend(repeated);

    let machine = environment::machine_key();
    let baselines_path = environment::baselines_path(&target_directory, &machine);
    let mut store = environment::load_baselines(&baselines_path, &machine);
    let run_calibration = results.iter().flat_map(|r| r.calibration_nanoseconds).min();
    let reference = [store.calibration_reference(), run_calibration]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(0);
    let factors: BTreeMap<usize, f64> = results
        .iter()
        .map(|r| {
            (
                r.group,
                contention_factor(&r.calibration_nanoseconds, reference),
            )
        })
        .collect();

    let mut tests = observe(&binaries, &results, &tiers, &factors, first_pass_groups);
    let summaries: Vec<Option<Metrics>> = tests
        .iter()
        .map(|(test, _)| store.summary(&test.key.id()))
        .collect();
    let ratios: Vec<(usize, Option<f64>)> = tests
        .iter()
        .zip(&summaries)
        .map(|((test, group), baseline)| {
            let ratio = baseline
                .as_ref()
                .and_then(|b| wall_ratio(&test.observation.metrics, b));
            (*group, ratio.filter(|_| test.outcome == Outcome::Passed))
        })
        .collect();
    let all_factors: Vec<f64> = factors.values().copied().collect();
    let contention = estimate_contention(
        &all_factors,
        &ratios
            .iter()
            .filter_map(|(_, ratio)| *ratio)
            .collect::<Vec<_>>(),
        &policy,
    );
    policy.speed_fails = !contention.contended;
    let neighbors = neighbor_ratios(&ratios, &policy);
    for (((test, _), baseline), neighbor) in tests.iter_mut().zip(&summaries).zip(neighbors) {
        if test.outcome == Outcome::Passed || test.outcome == Outcome::Failed {
            test.findings = classify_test(&test.observation, baseline.as_ref(), neighbor, &policy);
        }
    }

    let mode =
        options
            .baselines
            .unwrap_or_else(|| match environment::current_branch().as_deref() {
                Some("main") => UpdateMode::Rolling,
                _ => UpdateMode::NewTestsOnly,
            });
    let ids: Vec<String> = tests.iter().map(|(test, _)| test.key.id()).collect();
    store.update(
        tests
            .iter()
            .zip(&ids)
            .filter(|((test, _), _)| test.outcome == Outcome::Passed)
            .map(|((test, _), id)| (id.as_str(), &test.observation.metrics)),
        mode,
    );
    if mode == UpdateMode::Rolling {
        let built: BTreeSet<&str> = binaries
            .iter()
            .map(|binary| binary.package.as_str())
            .collect();
        let built: Vec<String> = built.into_iter().map(str::to_string).collect();
        let listed_ids: BTreeSet<String> = listed.iter().map(|test| test.key.id()).collect();
        store.forget_unlisted(&built, &listed_ids);
    }
    if let Some(best) = run_calibration {
        store.record_calibration(best);
    }

    let mut notes = Vec::new();
    for result in &results {
        if let Some(growth) = result
            .process_growth_bytes
            .filter(|&growth| growth > 1 << 20)
        {
            let binary = &binaries[result.binary];
            notes.push(format!(
                "process heap grew {} across one worker of {}/{}",
                bytes(growth as u64),
                binary.package,
                binary.target
            ));
        }
    }
    notes.push(format!(
        "baselines ({}): {}",
        mode_name(mode),
        baselines_path.display()
    ));

    // Edit-to-test history is kept for whole-workspace runs only: subsets
    // differ from run to run, so their times do not compare.
    let edit_to_test_milliseconds = milliseconds(started);
    let mut edit_to_test_slide_from = None;
    if selected.is_none() {
        let scope_key = format!("{}:all", options.tier.name());
        let history = store
            .edit_to_test_milliseconds
            .get(&scope_key)
            .cloned()
            .unwrap_or_default();
        edit_to_test_slide_from = edit_to_test_slide(edit_to_test_milliseconds, &history, &policy);
        store.record_edit_to_test(&scope_key, edit_to_test_milliseconds);
    }
    if let Err(error) = environment::save_baselines(&baselines_path, &store) {
        notes.push(format!("cannot save baselines: {error}"));
    }

    let report = RunReport {
        tier: options.tier,
        scope,
        packages,
        tests: tests.into_iter().map(|(test, _)| test).collect(),
        skipped,
        instruction_counts: cedar_test_counters::process_counters()
            .instructions
            .is_some(),
        contention,
        build_milliseconds,
        edit_to_test_milliseconds,
        edit_to_test_slide_from,
        notes,
    };
    let report_path = options
        .report
        .clone()
        .unwrap_or_else(|| target_directory.join("test-runner").join("report.json"));
    let json = serde_json::to_string_pretty(&report.to_json(&policy))
        .map_err(|error| error.to_string())?;
    if let Some(directory) = report_path.parent() {
        let _ = std::fs::create_dir_all(directory);
    }
    std::fs::write(&report_path, json)
        .map_err(|error| format!("cannot write {}: {error}", report_path.display()))?;
    print!("{}", report.summary(&policy));
    println!("report: {}", report_path.display());
    Ok(report.failed(&policy))
}

fn list_all(binaries: &[TestBinary]) -> Result<Vec<Listed>, String> {
    let listings: Vec<Result<Vec<Listed>, String>> = std::thread::scope(|scope| {
        let handles: Vec<_> = binaries
            .iter()
            .enumerate()
            .map(|(index, binary)| {
                scope.spawn(move || {
                    let (all, ignored) = execution::list_tests(binary)?;
                    let reasons = if ignored.is_empty() {
                        BTreeMap::new()
                    } else {
                        execution::ignore_reasons(binary, &ignored)
                    };
                    Ok(all
                        .into_iter()
                        .map(|name| {
                            let key = TestKey::new(&binary.package, &binary.target, &name);
                            match reasons.get(&name) {
                                None => Listed {
                                    key,
                                    binary: index,
                                    tier: Some(Tier::Regular),
                                    reason: None,
                                },
                                Some(reason) => Listed {
                                    key,
                                    binary: index,
                                    tier: Tier::of_ignored(reason.as_deref()),
                                    reason: reason.clone(),
                                },
                            }
                        })
                        .collect())
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|_| Err("listing panicked".into()))
            })
            .collect()
    });
    let mut listed = Vec::new();
    for listing in listings {
        listed.extend(listing?);
    }
    Ok(listed)
}

fn raw_wall(run: &TestRun) -> Option<u64> {
    run.record
        .as_ref()
        .map(|record| record.wall_nanoseconds)
        .or(run.progress_wall_nanoseconds)
}

/// Combines each test's runs into one report (findings filled in later),
/// with the group of its first run.
fn observe(
    binaries: &[TestBinary],
    results: &[JobResult],
    tiers: &BTreeMap<TestKey, Tier>,
    factors: &BTreeMap<usize, f64>,
    first_pass_groups: usize,
) -> Vec<(TestReport, usize)> {
    let mut runs: BTreeMap<TestKey, Vec<(&TestRun, usize)>> = BTreeMap::new();
    for result in results {
        let binary = &binaries[result.binary];
        for run in &result.runs {
            let key = TestKey::new(&binary.package, &binary.target, &run.name);
            runs.entry(key).or_default().push((run, result.group));
        }
    }
    runs.into_iter()
        .map(|(key, runs)| {
            let (first, first_group) = runs[0];
            let repeats: Vec<(&TestRun, usize)> = runs
                .iter()
                .copied()
                .filter(|(_, group)| *group >= first_pass_groups)
                .collect();
            let used = if repeats.is_empty() {
                vec![(first, first_group)]
            } else {
                repeats
            };
            let factor = |group: usize| factors.get(&group).copied().unwrap_or(1.0);
            let raw: Vec<u64> = used.iter().filter_map(|(run, _)| raw_wall(run)).collect();
            let calibrated: Vec<u64> = used
                .iter()
                .filter_map(|(run, group)| {
                    raw_wall(run).map(|wall| calibrate(wall, factor(*group)))
                })
                .collect();
            let instructions: Vec<u64> = used
                .iter()
                .filter_map(|(run, _)| run.record.as_ref()?.instructions)
                .collect();
            let record = first.record.as_ref();
            let outcome = runs
                .iter()
                .map(|(run, _)| run.outcome.clone())
                .find(|outcome| matches!(outcome, Outcome::Failed | Outcome::Crashed))
                .unwrap_or_else(|| first.outcome.clone());
            let metrics = Metrics {
                wall_nanoseconds: median(&calibrated),
                instructions: median(&instructions),
                allocations: record.map(|r| r.allocations),
                allocated_bytes: record.map(|r| r.allocated_bytes),
                peak_heap_bytes: record.map(|r| r.peak_heap_bytes),
                engine_peak_bytes: record.and_then(|r| r.engine_peak_bytes),
            };
            let observation = Observation {
                tier: tiers.get(&key).copied().unwrap_or(Tier::Regular),
                metrics,
                raw_wall_nanoseconds: median(&raw).unwrap_or(0),
                contention: median_f64(
                    &used
                        .iter()
                        .map(|(_, group)| factor(*group))
                        .collect::<Vec<_>>(),
                )
                .unwrap_or(1.0),
                engine_leaked_bytes: record.and_then(|r| r.engine_leaked_bytes),
                measured: record.is_some(),
            };
            let failure_output = runs.iter().find_map(|(run, _)| run.failure_output.clone());
            let report = TestReport {
                key,
                outcome,
                observation,
                runs: used.len(),
                findings: Vec::new(),
                failure_output,
            };
            (report, first_group)
        })
        .collect()
}

fn milliseconds(since: Instant) -> u64 {
    u64::try_from(since.elapsed().as_millis()).unwrap_or(u64::MAX)
}

fn mode_name(mode: UpdateMode) -> &'static str {
    match mode {
        UpdateMode::Rolling => "rolling update",
        UpdateMode::NewTestsOnly => "new tests only",
        UpdateMode::Never => "not updated",
    }
}
