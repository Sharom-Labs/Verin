//! Combining each test's runs (first pass and repeats) into one
//! observation per test: wall time is the median of the repeats (if any),
//! the deterministic metrics (instructions, allocations) are the first pass's.

use std::collections::BTreeMap;

use crate::cargo::TestBinary;
use crate::classification::calibrate;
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

/// Lowers each test's instruction count to the cheapest count `confirmations`
/// (reruns in the same position) recorded for it. Kernel work counted with
/// the process (page faults, preemption) only ever adds instructions, so the
/// cheapest count is the test's own cost.
pub fn take_cheapest_instructions(
    tests: &mut [(TestReport, usize)],
    binaries: &[TestBinary],
    confirmations: &[JobResult],
) {
    let mut cheapest: BTreeMap<TestKey, u64> = BTreeMap::new();
    for result in confirmations {
        let binary = &binaries[result.binary];
        for run in &result.runs {
            let Some(instructions) = run.record.as_ref().and_then(|r| r.instructions) else {
                continue;
            };
            let key = TestKey::new(&binary.package, &binary.target, &run.name);
            let entry = cheapest.entry(key).or_insert(instructions);
            *entry = (*entry).min(instructions);
        }
    }
    for (test, _) in tests {
        let metrics = &mut test.observation.metrics;
        if let (Some(current), Some(&rerun)) = (metrics.instructions, cheapest.get(&test.key)) {
            metrics.instructions = Some(current.min(rerun));
        }
    }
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
