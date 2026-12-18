//! The `verin-test-runner` command: options and the run itself.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use crate::aggregation::{observe, raw_wall, take_cheapest_instructions};
use crate::baselines::UpdateMode;
use crate::cargo::{self, TestBinary};
use crate::classification::{
    Finding, Policy, classify_test, contention_factor, edit_to_test_slide, estimate_contention,
    neighbor_ratios, wall_ratio,
};
use crate::environment;
use crate::execution::{self, Job, RunContext};
use crate::libtest::Outcome;
use crate::measurement::{Metrics, TestKey, Tier};
use crate::options::{Options, USAGE};
use crate::report::{RunReport, TestReport, bytes};
use crate::selection::{NoBehavioralDependents, PackageGraph, select};

/// Entry point of the binary.
pub fn main() -> ExitCode {
    let options = match Options::parse(std::env::args().skip(1)) {
        Ok(options) => options,
        Err(message) => {
            if !message.is_empty() {
                eprintln!("verin-test-runner: {message}\n");
            }
            eprint!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match run(&options) {
        Ok(false) => ExitCode::SUCCESS,
        Ok(true) => ExitCode::FAILURE,
        Err(message) => {
            eprintln!("verin-test-runner: {message}");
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
            println!("verin-test-runner: no crate changed since {base}; nothing to test");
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
    let ignored = options.tier != Tier::Regular;
    let tier_names: Vec<Vec<String>> = (0..binaries.len())
        .map(|binary| {
            listed
                .iter()
                .filter(|test| test.binary == binary && test.tier == Some(options.tier))
                .map(|test| test.key.name.clone())
                .collect()
        })
        .collect();
    let jobs: Vec<Job> = tier_names
        .iter()
        .enumerate()
        .flat_map(|(binary, names)| execution::plan_jobs(binary, names, ignored))
        .collect();
    let mut skipped = Vec::new();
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
            (0..policy.repeats_over_budget)
                .map(|_| execution::solo_job(*binary, &tier_names[*binary], name, false))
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
            ignored,
            whole_binary: false,
            warm_up: None,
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
    let baselines_path = options
        .baselines_file
        .clone()
        .unwrap_or_else(|| environment::baselines_path(&target_directory, &machine));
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
    let classify_all = |tests: &mut Vec<(TestReport, usize)>| {
        for (((test, _), baseline), neighbor) in tests.iter_mut().zip(&summaries).zip(&neighbors) {
            if test.outcome == Outcome::Passed || test.outcome == Outcome::Failed {
                test.findings =
                    classify_test(&test.observation, baseline.as_ref(), *neighbor, &policy);
            }
        }
    };
    classify_all(&mut tests);

    // An instruction count includes kernel work that only adds (page faults
    // under memory pressure, preemption, other threads of a multi-threaded
    // test): before flagging, run the binaries of flagged tests again and
    // judge each test's cheapest count.
    let confirmations: Vec<Job> = tests
        .iter()
        .filter(|(test, _)| has_instruction_regression(test))
        .filter_map(|(test, _)| {
            let binary = binaries.iter().position(|binary| {
                binary.package == test.key.package && binary.target == test.key.target
            })?;
            Some((binary, test.key.name.clone()))
        })
        .flat_map(|(binary, name)| match options.tier {
            Tier::Regular => execution::plan_jobs(binary, &tier_names[binary], ignored),
            Tier::Slow => vec![execution::solo_job(
                binary,
                &tier_names[binary],
                &name,
                ignored,
            )],
        })
        .collect::<BTreeSet<Job>>()
        .into_iter()
        .flat_map(|job| std::iter::repeat_n(job, policy.confirmation_runs))
        .collect();
    let mut notes = Vec::new();
    if !confirmations.is_empty() {
        let flagged = |tests: &[(TestReport, usize)]| {
            tests
                .iter()
                .filter(|(test, _)| has_instruction_regression(test))
                .count()
        };
        let before = flagged(&tests);
        let processes = confirmations.len();
        let confirmed = execution::run_jobs(&binaries, confirmations, &context);
        take_cheapest_instructions(&mut tests, &binaries, &confirmed);
        classify_all(&mut tests);
        notes.push(format!(
            "{before} instruction increases rerun to confirm ({processes} processes): {} confirmed",
            flagged(&tests)
        ));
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
    if matches!(mode, UpdateMode::Rolling | UpdateMode::Restart) {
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
        instruction_counts: verin_test_counters::process_counters()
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

fn has_instruction_regression(test: &TestReport) -> bool {
    test.findings
        .iter()
        .any(|finding| matches!(finding, Finding::InstructionRegression { .. }))
}

fn milliseconds(since: Instant) -> u64 {
    u64::try_from(since.elapsed().as_millis()).unwrap_or(u64::MAX)
}

fn mode_name(mode: UpdateMode) -> &'static str {
    match mode {
        UpdateMode::Rolling => "rolling update",
        UpdateMode::Restart => "restarted",
        UpdateMode::NewTestsOnly => "new tests only",
        UpdateMode::Never => "not updated",
    }
}
