//! Combining each test's runs (first pass and repeats) into one
//! observation per test: wall time is the median of the repeats (if any),
//! the deterministic metrics (instructions, allocations) are the first pass's.

use std::collections::BTreeMap;

use crate::baselines::BaselineStore;
use crate::cargo::TestBinary;
use crate::classification::{Policy, calibrate, contention_factor};
use crate::execution::{JobResult, TestRun};
use crate::libtest::Outcome;
use crate::measurement::{Metrics, Observation, TestKey, Tier};
use crate::report::TestReport;
use crate::statistics::{median, median_f64};

/// A run's raw wall time: the guard's measurement if the test had one, else
/// the harness's progress output.
pub fn raw_wall(run: &TestRun) -> Option<u64> {
    run.record
        .as_ref()
        .map(|record| record.wall_nanoseconds)
        .or(run.progress_wall_nanoseconds)
}

/// The regular-tier tests of a first pass to run again, alone: those over
/// budget, and unmeasured tests (wall time is all that is known of them)
/// that look slower than their baseline, since one sub-millisecond wall time
/// read from the harness's output is too noisy to flag on. Many unmeasured
/// tests slow at once is contention, which fails nothing: those are not
/// repeated. `reference` is the quiet machine's calibration time.
pub fn tests_to_repeat(
    binaries: &[TestBinary],
    results: &[JobResult],
    baselines: &BaselineStore,
    reference: u64,
    policy: &Policy,
) -> Vec<(usize, String)> {
    let mut over_budget = Vec::new();
    let mut suspects = Vec::new();
    for result in results {
        let binary = &binaries[result.binary];
        let factor = contention_factor(&result.calibration_nanoseconds, reference);
        for run in result
            .runs
            .iter()
            .filter(|run| run.outcome == Outcome::Passed)
        {
            let Some(wall) = raw_wall(run) else { continue };
            let entry = (result.binary, run.name.clone());
            if wall > policy.budget_nanoseconds {
                over_budget.push(entry);
            } else if run.record.is_none()
                && baselines
                    .summary(&TestKey::new(&binary.package, &binary.target, &run.name).id())
                    .and_then(|baseline| baseline.wall_nanoseconds)
                    .is_some_and(|before| policy.wall_grew(calibrate(wall, factor), before))
            {
                suspects.push(entry);
            }
        }
    }
    if suspects.len() <= policy.maximum_confirmations {
        over_budget.extend(suspects);
    }
    over_budget
}

/// Combines each test's runs into one report (findings filled in later),
/// with the group of its first run.
pub fn observe(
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
            let record = first.record.as_ref();
            let outcome = runs
                .iter()
                .map(|(run, _)| run.outcome.clone())
                .find(|outcome| matches!(outcome, Outcome::Failed | Outcome::Crashed))
                .unwrap_or_else(|| first.outcome.clone());
            let metrics = Metrics {
                wall_nanoseconds: median(&calibrated),
                // Deterministic metrics come from the first pass, where every
                // baseline sample was taken; repeats exist for wall time.
                instructions: record.and_then(|r| r.instructions),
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
