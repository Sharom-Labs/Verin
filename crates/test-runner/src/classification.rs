//! Deciding what a run's measurements mean: over budget, regression,
//! contention, or fine. Pure functions over recorded numbers.

use crate::measurement::{Metric, Metrics, Observation, Tier};
use crate::statistics::median_f64;

/// Limits and tolerances.
#[derive(Clone, Debug, PartialEq)]
pub struct Policy {
    /// A regular-tier test whose calibrated median exceeds this fails.
    pub budget_nanoseconds: u64,
    /// Repeats for a test over budget on its first run.
    pub repeats_over_budget: usize,
    /// Reruns of a binary with an instruction regression; each test is
    /// judged on its cheapest count.
    pub confirmation_runs: usize,
    /// Relative instruction growth tolerated before it is a regression.
    pub instruction_tolerance: f64,
    /// Absolute instruction growth always tolerated (guard overhead, noise).
    pub instruction_slack: u64,
    /// Relative wall-time growth tolerated before anything is noted.
    pub wall_tolerance: f64,
    /// Absolute wall-time growth always tolerated.
    pub wall_slack_nanoseconds: u64,
    /// Relative growth of deterministic memory metrics tolerated.
    pub memory_tolerance: f64,
    /// Absolute growth tolerated: allocations, then bytes.
    pub allocation_slack: u64,
    pub byte_slack: u64,
    /// Regular-tier ceilings.
    pub heap_ceiling_bytes: u64,
    pub engine_ceiling_bytes: u64,
    /// A run is contended when calibration is this much slower than the
    /// reference, or when at least `mass_fraction` of tests with baselines
    /// slowed beyond `wall_tolerance` together.
    pub contention_threshold: f64,
    pub mass_fraction: f64,
    pub mass_minimum_tests: usize,
    /// Fewer neighbors than this in a group: compare against the whole run.
    pub minimum_neighbors: usize,
    /// Whether regressions (as opposed to budget, ceiling, and leak
    /// violations) fail the run.
    pub fail_on_regression: bool,
    /// Whether speed findings (over budget, lone slowdown) fail. The runner
    /// turns this off for a contended run: nothing fails for speed then.
    pub speed_fails: bool,
    /// Edit-to-test time this much above its recent median is flagged.
    pub edit_to_test_tolerance: f64,
}

impl Default for Policy {
    fn default() -> Policy {
        Policy {
            budget_nanoseconds: 1_000_000,
            repeats_over_budget: 5,
            confirmation_runs: 2,
            instruction_tolerance: 0.10,
            instruction_slack: 50_000,
            wall_tolerance: 0.5,
            wall_slack_nanoseconds: 100_000,
            memory_tolerance: 0.05,
            allocation_slack: 16,
            byte_slack: 4_096,
            heap_ceiling_bytes: 16 << 20,
            engine_ceiling_bytes: 16 << 20,
            contention_threshold: 0.25,
            mass_fraction: 0.3,
            mass_minimum_tests: 5,
            minimum_neighbors: 3,
            fail_on_regression: false,
            speed_fails: true,
            edit_to_test_tolerance: 0.5,
        }
    }
}

/// Something the runner found about one test.
#[derive(Clone, Debug, PartialEq)]
pub enum Finding {
    /// Regular tier, calibrated median above the budget.
    OverBudget {
        calibrated_nanoseconds: u64,
        budget_nanoseconds: u64,
    },
    /// The wall median missed the budget, but local or run-wide calibration
    /// shows contention. It is not evidence that the test belongs in slow.
    ContendedBudget {
        calibrated_nanoseconds: u64,
        budget_nanoseconds: u64,
    },
    /// Regular tier, a memory metric above its ceiling.
    OverCeiling {
        metric: Metric,
        value: u64,
        ceiling: u64,
    },
    /// The test kept engine-accounted bytes (the guard fails such a test).
    EngineLeak { bytes: u64 },
    /// More instructions than its baseline: a regression in this test.
    InstructionRegression { baseline: u64, current: u64 },
    /// Slower than its baseline while its neighbors were not (tests with a
    /// measurement guard only: an unmeasured test's wall time, read from the
    /// harness's output as it reaches the runner, swings several times over
    /// between runs of an unchanged tree, so only the budget judges it).
    LoneSlowdown { ratio: f64, neighbor_ratio: f64 },
    /// Slower than its baseline but explained by contention (instructions
    /// flat, or neighbors slowed alike). Never fails.
    Contended { ratio: f64 },
    /// A deterministic memory metric grew beyond tolerance.
    MemoryRegression {
        metric: Metric,
        baseline: u64,
        current: u64,
    },
    /// No baseline yet: this run records one.
    NewTest,
    /// No measurement guard: wall time only, from the harness output.
    Unmeasured,
}

impl Finding {
    pub fn kind(&self) -> &'static str {
        match self {
            Finding::OverBudget { .. } => "over_budget",
            Finding::ContendedBudget { .. } => "contended_budget",
            Finding::OverCeiling { .. } => "over_ceiling",
            Finding::EngineLeak { .. } => "engine_leak",
            Finding::InstructionRegression { .. } => "instruction_regression",
            Finding::LoneSlowdown { .. } => "lone_slowdown",
            Finding::Contended { .. } => "contended",
            Finding::MemoryRegression { .. } => "memory_regression",
            Finding::NewTest => "new_test",
            Finding::Unmeasured => "unmeasured",
        }
    }

    pub fn is_regression(&self) -> bool {
        matches!(
            self,
            Finding::InstructionRegression { .. }
                | Finding::LoneSlowdown { .. }
                | Finding::MemoryRegression { .. }
        )
    }

    /// Whether this finding fails the run under `policy`.
    pub fn fails(&self, policy: &Policy) -> bool {
        match self {
            Finding::OverBudget { .. } => policy.speed_fails,
            Finding::OverCeiling { .. } => true,
            // The guard already fails a leaking test (unless it expected to
            // panic), so the finding itself only reports.
            Finding::EngineLeak { .. } => false,
            Finding::LoneSlowdown { .. } => policy.fail_on_regression && policy.speed_fails,
            finding if finding.is_regression() => policy.fail_on_regression,
            _ => false,
        }
    }
}

/// The contention factor for wall times measured between two calibration
/// runs: how much slower the calibration workload ran than the reference
/// (never below 1).
pub fn contention_factor(calibration_nanoseconds: &[u64], reference_nanoseconds: u64) -> f64 {
    let samples: Vec<f64> = calibration_nanoseconds.iter().map(|&n| n as f64).collect();
    match median_f64(&samples) {
        Some(median) if reference_nanoseconds > 0 => {
            (median / reference_nanoseconds as f64).max(1.0)
        }
        _ => 1.0,
    }
}

/// Divides a raw wall time by the contention factor.
pub fn calibrate(raw_nanoseconds: u64, contention: f64) -> u64 {
    (raw_nanoseconds as f64 / contention.max(1.0)).round() as u64
}

/// Current wall time over baseline wall time, if both are known.
pub fn wall_ratio(current: &Metrics, baseline: &Metrics) -> Option<f64> {
    match (current.wall_nanoseconds, baseline.wall_nanoseconds) {
        (Some(now), Some(before)) if before > 0 => Some(now as f64 / before as f64),
        _ => None,
    }
}

/// For each test, the median wall ratio of the *other* tests in its group
/// (tests that ran in the same worker process, close in time). Groups with
/// fewer than `policy.minimum_neighbors` others fall back to the whole run.
/// `None` when nothing comparable exists.
pub fn neighbor_ratios(tests: &[(usize, Option<f64>)], policy: &Policy) -> Vec<Option<f64>> {
    (0..tests.len())
        .map(|index| {
            let (group, _) = tests[index];
            let others = |same_group: bool| -> Vec<f64> {
                tests
                    .iter()
                    .enumerate()
                    .filter(|&(other, &(other_group, _))| {
                        other != index && (!same_group || other_group == group)
                    })
                    .filter_map(|(_, &(_, ratio))| ratio)
                    .collect()
            };
            let group_ratios = others(true);
            if group_ratios.len() >= policy.minimum_neighbors {
                median_f64(&group_ratios)
            } else {
                median_f64(&others(false))
            }
        })
        .collect()
}

/// Everything found about one test.
pub fn classify_test(
    observation: &Observation,
    baseline: Option<&Metrics>,
    neighbor_ratio: Option<f64>,
    policy: &Policy,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let current = &observation.metrics;
    let locally_contended = observation.contention > 1.0 + policy.contention_threshold;
    if observation.tier == Tier::Regular {
        if let Some(calibrated) = current
            .wall_nanoseconds
            .filter(|&n| n > policy.budget_nanoseconds)
            .filter(|_| !budget_miss_is_contention(current, baseline, policy))
        {
            // Run-wide calibration can look quiet while this test's own
            // worker (or its repeat workers) was slow. In particular, hard
            // wall-only failures cannot distinguish this from actual work.
            let contended =
                !policy.speed_fails || observation.contention > 1.0 + policy.contention_threshold;
            findings.push(if contended {
                Finding::ContendedBudget {
                    calibrated_nanoseconds: calibrated,
                    budget_nanoseconds: policy.budget_nanoseconds,
                }
            } else {
                Finding::OverBudget {
                    calibrated_nanoseconds: calibrated,
                    budget_nanoseconds: policy.budget_nanoseconds,
                }
            });
        }
        for (metric, ceiling) in [
            (Metric::PeakHeapBytes, policy.heap_ceiling_bytes),
            (Metric::EnginePeakBytes, policy.engine_ceiling_bytes),
        ] {
            if let Some(value) = metric.of(current).filter(|&value| value > ceiling) {
                findings.push(Finding::OverCeiling {
                    metric,
                    value,
                    ceiling,
                });
            }
        }
    }
    if let Some(bytes) = observation.engine_leaked_bytes.filter(|&bytes| bytes > 0) {
        findings.push(Finding::EngineLeak { bytes });
    }
    if !observation.measured {
        findings.push(Finding::Unmeasured);
    }
    let Some(baseline) = baseline else {
        findings.push(Finding::NewTest);
        return findings;
    };
    if observation.measured {
        findings.extend(classify_speed(
            current,
            baseline,
            neighbor_ratio,
            locally_contended,
            policy,
        ));
    }
    for metric in Metric::MEMORY {
        if let (Some(now), Some(before)) = (metric.of(current), metric.of(baseline)) {
            let slack = if metric == Metric::Allocations {
                policy.allocation_slack
            } else {
                policy.byte_slack
            };
            if grew(now, before, policy.memory_tolerance, slack) {
                findings.push(Finding::MemoryRegression {
                    metric,
                    baseline: before,
                    current: now,
                });
            }
        }
    }
    findings
}

fn classify_speed(
    current: &Metrics,
    baseline: &Metrics,
    neighbor_ratio: Option<f64>,
    locally_contended: bool,
    policy: &Policy,
) -> Option<Finding> {
    if let (Some(now), Some(before)) = (current.instructions, baseline.instructions)
        && grew(
            now,
            before,
            policy.instruction_tolerance,
            policy.instruction_slack,
        )
    {
        return Some(Finding::InstructionRegression {
            baseline: before,
            current: now,
        });
    }
    let ratio = wall_ratio(current, baseline)?;
    let (now, before) = (current.wall_nanoseconds?, baseline.wall_nanoseconds?);
    if !grew(
        now,
        before,
        policy.wall_tolerance,
        policy.wall_slack_nanoseconds,
    ) {
        return None;
    }
    // Measured worker contention or a flat instruction count explains
    // the wall slowdown even when this test's neighbors were faster.
    if locally_contended || (current.instructions.is_some() && baseline.instructions.is_some()) {
        return Some(Finding::Contended { ratio });
    }
    let neighbor_ratio = neighbor_ratio.unwrap_or(1.0).max(1.0);
    if ratio / neighbor_ratio > 1.0 + policy.wall_tolerance {
        Some(Finding::LoneSlowdown {
            ratio,
            neighbor_ratio,
        })
    } else {
        Some(Finding::Contended { ratio })
    }
}

/// A budget miss is contention, not a slower test, when the test was within
/// budget at its baseline and does no more work now (instruction counts on
/// both sides, not grown). Loaded machines push sub-millisecond tests over
/// the budget; their instruction counts do not move.
fn budget_miss_is_contention(
    current: &Metrics,
    baseline: Option<&Metrics>,
    policy: &Policy,
) -> bool {
    let Some(baseline) = baseline else {
        return false;
    };
    let within_before = baseline
        .wall_nanoseconds
        .is_some_and(|before| before <= policy.budget_nanoseconds);
    let same_work = match (current.instructions, baseline.instructions) {
        (Some(now), Some(before)) => !grew(
            now,
            before,
            policy.instruction_tolerance,
            policy.instruction_slack,
        ),
        _ => false,
    };
    within_before && same_work
}

fn grew(now: u64, before: u64, tolerance: f64, slack: u64) -> bool {
    now > before.saturating_add(slack) && now as f64 > before as f64 * (1.0 + tolerance)
}

/// How contended the whole run was.
#[derive(Clone, Debug, PartialEq)]
pub struct ContentionEstimate {
    /// Median calibration slowdown across workers (1 = quiet).
    pub calibration_factor: f64,
    /// Median calibrated wall ratio of tests with baselines, if any.
    pub mass_ratio: Option<f64>,
    /// Fraction of tests with baselines that slowed beyond tolerance.
    pub slowed_fraction: f64,
    pub contended: bool,
}

impl ContentionEstimate {
    /// The estimated overall slowdown: calibration times residual mass
    /// slowdown.
    pub fn slowdown(&self) -> f64 {
        self.calibration_factor * self.mass_ratio.unwrap_or(1.0).max(1.0)
    }
}

/// Estimates contention from per-chunk calibration factors and the
/// calibrated wall ratios of tests that have baselines.
pub fn estimate_contention(
    calibration_factors: &[f64],
    wall_ratios: &[f64],
    policy: &Policy,
) -> ContentionEstimate {
    let calibration_factor = median_f64(calibration_factors).unwrap_or(1.0).max(1.0);
    let mass_ratio = median_f64(wall_ratios);
    let slowed = wall_ratios
        .iter()
        .filter(|&&ratio| ratio > 1.0 + policy.wall_tolerance)
        .count();
    let slowed_fraction = if wall_ratios.is_empty() {
        0.0
    } else {
        slowed as f64 / wall_ratios.len() as f64
    };
    let mass =
        wall_ratios.len() >= policy.mass_minimum_tests && slowed_fraction >= policy.mass_fraction;
    ContentionEstimate {
        calibration_factor,
        mass_ratio,
        slowed_fraction,
        contended: calibration_factor > 1.0 + policy.contention_threshold || mass,
    }
}

/// Whether an edit-to-test time rose beyond tolerance over the median of
/// recent runs: returns that median when it did.
pub fn edit_to_test_slide(
    current_milliseconds: u64,
    history: &[u64],
    policy: &Policy,
) -> Option<u64> {
    let typical = crate::statistics::median(history)?;
    (history.len() >= 3
        && current_milliseconds as f64 > typical as f64 * (1.0 + policy.edit_to_test_tolerance))
        .then_some(typical)
}
