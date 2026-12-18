use verin_test_runner::classification::{
    Finding, Policy, calibrate, classify_test, contention_factor, edit_to_test_slide,
    estimate_contention, neighbor_ratios,
};
use verin_test_runner::measurement::{Metric, Metrics, Observation, Tier};
use verin_test_support::start;

fn metrics(wall: u64, instructions: Option<u64>, allocations: u64) -> Metrics {
    Metrics {
        wall_nanoseconds: Some(wall),
        instructions,
        allocations: Some(allocations),
        allocated_bytes: Some(allocations * 64),
        peak_heap_bytes: Some(allocations * 64),
        engine_peak_bytes: None,
    }
}

fn observed(tier: Tier, metrics: Metrics) -> Observation {
    Observation {
        tier,
        raw_wall_nanoseconds: metrics.wall_nanoseconds.unwrap_or(0),
        metrics,
        contention: 1.0,
        engine_leaked_bytes: None,
        measured: true,
    }
}

fn kinds(findings: &[Finding]) -> Vec<&'static str> {
    findings.iter().map(Finding::kind).collect()
}

#[test]
fn a_regular_test_over_one_millisecond_fails() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(1_100_000, None, 10);
    let findings = classify_test(
        &observed(Tier::Regular, baseline),
        Some(&baseline),
        None,
        &policy,
    );
    assert_eq!(kinds(&findings), ["over_budget"]);
    assert!(findings[0].fails(&policy));
    let under = metrics(999_000, None, 10);
    assert!(classify_test(&observed(Tier::Regular, under), Some(&under), None, &policy).is_empty());
}

#[test]
fn a_budget_miss_with_unchanged_work_is_contention() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(500_000, Some(1_000_000), 10);
    let loaded = metrics(3_000_000, Some(1_000_000), 10);
    let findings = classify_test(
        &observed(Tier::Regular, loaded),
        Some(&baseline),
        None,
        &policy,
    );
    assert_eq!(kinds(&findings), ["contended"]);
    assert!(!findings.iter().any(|finding| finding.fails(&policy)));
    // More work, or a baseline already over budget, still fails the budget.
    let more_work = metrics(3_000_000, Some(1_500_000), 10);
    let findings = classify_test(
        &observed(Tier::Regular, more_work),
        Some(&baseline),
        None,
        &policy,
    );
    assert!(kinds(&findings).contains(&"over_budget"));
    let slow_before = metrics(1_200_000, Some(1_000_000), 10);
    let findings = classify_test(
        &observed(Tier::Regular, loaded),
        Some(&slow_before),
        None,
        &policy,
    );
    assert!(kinds(&findings).contains(&"over_budget"));
}

#[test]
fn slow_tier_tests_have_no_budget_or_ceiling() {
    let _test = start();
    let policy = Policy::default();
    let heavy = metrics(50_000_000, None, 1 << 20);
    assert!(classify_test(&observed(Tier::Slow, heavy), Some(&heavy), None, &policy).is_empty());
}

#[test]
fn nothing_fails_for_speed_on_a_contended_run() {
    let _test = start();
    let policy = Policy {
        speed_fails: false,
        fail_on_regression: true,
        ..Policy::default()
    };
    let over = Finding::OverBudget {
        calibrated_nanoseconds: 2_000_000,
        budget_nanoseconds: 1_000_000,
    };
    let lone = Finding::LoneSlowdown {
        ratio: 3.0,
        neighbor_ratio: 1.0,
    };
    assert!(!over.fails(&policy));
    assert!(!lone.fails(&policy));
    let instructions = Finding::InstructionRegression {
        baseline: 100_000,
        current: 200_000,
    };
    assert!(
        instructions.fails(&policy),
        "instruction counts do not depend on contention"
    );
}

#[test]
fn more_instructions_is_a_regression_in_that_test() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(100_000, Some(1_000_000), 10);
    let current = metrics(100_000, Some(1_200_000), 10);
    let findings = classify_test(
        &observed(Tier::Regular, current),
        Some(&baseline),
        None,
        &policy,
    );
    assert_eq!(
        findings,
        [Finding::InstructionRegression {
            baseline: 1_000_000,
            current: 1_200_000
        }]
    );
    assert!(
        !findings[0].fails(&policy),
        "regressions are flagged unless --fail-on-regression"
    );
    assert!(findings[0].fails(&Policy {
        fail_on_regression: true,
        ..Policy::default()
    }));
}

#[test]
fn instruction_noise_within_tolerance_is_ignored() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(100_000, Some(1_000_000), 10);
    let current = metrics(100_000, Some(1_040_000), 10);
    assert!(
        classify_test(
            &observed(Tier::Regular, current),
            Some(&baseline),
            None,
            &policy
        )
        .is_empty()
    );
    // Small tests: growth under the absolute slack is ignored even if large
    // in relative terms (the guard's own overhead varies).
    let tiny = metrics(1_000, Some(8_000), 1);
    let tiny_now = metrics(1_000, Some(30_000), 1);
    assert!(
        classify_test(
            &observed(Tier::Regular, tiny_now),
            Some(&tiny),
            None,
            &policy
        )
        .is_empty()
    );
}

#[test]
fn slower_with_flat_instructions_is_contention() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(400_000, Some(1_000_000), 10);
    let current = metrics(900_000, Some(1_000_000), 10);
    let findings = classify_test(
        &observed(Tier::Regular, current),
        Some(&baseline),
        Some(1.0),
        &policy,
    );
    assert_eq!(kinds(&findings), ["contended"]);
    assert!(!findings[0].fails(&Policy {
        fail_on_regression: true,
        ..Policy::default()
    }));
}

#[test]
fn without_counters_a_lone_slowdown_is_a_regression() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(300_000, None, 10);
    let current = metrics(900_000, None, 10);
    let findings = classify_test(
        &observed(Tier::Regular, current),
        Some(&baseline),
        Some(1.05),
        &policy,
    );
    assert_eq!(kinds(&findings), ["lone_slowdown"]);

    let busy_worker = Observation {
        contention: 1.4,
        ..observed(Tier::Regular, current)
    };
    let findings = classify_test(&busy_worker, Some(&baseline), Some(1.05), &policy);
    assert_eq!(kinds(&findings), ["contended"]);
}

#[test]
fn a_wall_only_test_has_a_budget_only_when_its_worker_is_quiet() {
    let _test = start();
    let policy = Policy::default();
    let unmeasured = |wall| Observation {
        measured: false,
        ..observed(Tier::Regular, metrics(wall, None, 0))
    };
    let baseline = metrics(30_000, None, 0);
    // Harness-reported wall times of unmeasured tests swing like this on an
    // unchanged tree: no finding but the missing guard.
    let findings = classify_test(&unmeasured(400_000), Some(&baseline), Some(1.0), &policy);
    assert_eq!(kinds(&findings), ["unmeasured"]);
    let findings = classify_test(&unmeasured(1_200_000), Some(&baseline), Some(1.0), &policy);
    assert_eq!(kinds(&findings), ["over_budget", "unmeasured"]);
    assert!(findings.iter().any(|finding| finding.fails(&policy)));

    // The rest of the run can look quiet even if this worker is loaded.
    let loaded = Observation {
        contention: 1.4,
        ..unmeasured(1_200_000)
    };
    let findings = classify_test(&loaded, Some(&baseline), Some(1.0), &policy);
    assert_eq!(kinds(&findings), ["contended_budget", "unmeasured"]);
    assert!(!findings.iter().any(|finding| finding.fails(&policy)));
}

#[test]
fn without_counters_a_shared_slowdown_is_contention() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(300_000, None, 10);
    let current = metrics(900_000, None, 10);
    let findings = classify_test(
        &observed(Tier::Regular, current),
        Some(&baseline),
        Some(2.8),
        &policy,
    );
    assert_eq!(kinds(&findings), ["contended"]);
}

#[test]
fn small_wall_time_jitter_is_ignored() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(5_000, None, 10);
    let current = metrics(40_000, None, 10);
    assert!(
        classify_test(
            &observed(Tier::Regular, current),
            Some(&baseline),
            None,
            &policy
        )
        .is_empty()
    );
}

#[test]
fn deterministic_memory_growth_is_a_regression() {
    let _test = start();
    let policy = Policy::default();
    let baseline = metrics(10_000, None, 100);
    let current = metrics(10_000, None, 200);
    let findings = classify_test(
        &observed(Tier::Regular, current),
        Some(&baseline),
        None,
        &policy,
    );
    assert_eq!(
        findings,
        [
            Finding::MemoryRegression {
                metric: Metric::Allocations,
                baseline: 100,
                current: 200
            },
            Finding::MemoryRegression {
                metric: Metric::AllocatedBytes,
                baseline: 6_400,
                current: 12_800
            },
            Finding::MemoryRegression {
                metric: Metric::PeakHeapBytes,
                baseline: 6_400,
                current: 12_800
            },
        ]
    );
    let slightly = metrics(10_000, None, 103);
    assert!(
        classify_test(
            &observed(Tier::Regular, slightly),
            Some(&baseline),
            None,
            &policy
        )
        .is_empty()
    );
}

#[test]
fn regular_tests_have_memory_ceilings() {
    let _test = start();
    let policy = Policy::default();
    let mut current = metrics(10_000, None, 1);
    current.engine_peak_bytes = Some(policy.engine_ceiling_bytes + 1);
    let findings = classify_test(
        &observed(Tier::Regular, current),
        Some(&current),
        None,
        &policy,
    );
    assert_eq!(
        findings,
        [Finding::OverCeiling {
            metric: Metric::EnginePeakBytes,
            value: policy.engine_ceiling_bytes + 1,
            ceiling: policy.engine_ceiling_bytes
        }]
    );
    assert!(findings[0].fails(&policy));
}

#[test]
fn leaks_are_reported_and_the_guard_fails_the_test() {
    let _test = start();
    let policy = Policy::default();
    let current = metrics(10_000, None, 1);
    let observation = Observation {
        engine_leaked_bytes: Some(24),
        ..observed(Tier::Regular, current)
    };
    let findings = classify_test(&observation, Some(&current), None, &policy);
    assert_eq!(findings, [Finding::EngineLeak { bytes: 24 }]);
    assert!(!findings[0].fails(&policy));
}

#[test]
fn tests_without_baselines_or_guards_are_noted() {
    let _test = start();
    let policy = Policy::default();
    let observation = Observation {
        measured: false,
        ..observed(Tier::Regular, metrics(10_000, None, 1))
    };
    assert_eq!(
        kinds(&classify_test(&observation, None, None, &policy)),
        ["unmeasured", "new_test"]
    );
}

#[test]
fn neighbors_are_the_same_group_or_else_the_whole_run() {
    let _test = start();
    let policy = Policy::default();
    let tests = [
        (0, Some(1.0)),
        (0, Some(1.2)),
        (0, Some(1.4)),
        (0, Some(5.0)),
        (1, Some(3.0)),
        (1, None),
    ];
    let neighbors = neighbor_ratios(&tests, &policy);
    assert_eq!(
        neighbors[3],
        Some(1.2),
        "the median of its own group, excluding itself"
    );
    let whole_run = neighbors[4].unwrap();
    assert!(
        (whole_run - 1.3).abs() < 1e-9,
        "a group with too few others uses the whole run: {whole_run}"
    );
    assert_eq!(neighbors[5], Some(1.4));
    assert_eq!(neighbor_ratios(&[(0, Some(2.0))], &policy), [None]);
}

#[test]
fn calibration_gives_a_contention_factor_of_at_least_one() {
    let _test = start();
    assert_eq!(contention_factor(&[200, 300], 100), 2.5);
    assert_eq!(contention_factor(&[90, 95], 100), 1.0);
    assert_eq!(contention_factor(&[], 100), 1.0);
    assert_eq!(contention_factor(&[500], 0), 1.0);
    assert_eq!(calibrate(1_000, 2.0), 500);
    assert_eq!(calibrate(1_000, 0.5), 1_000);
}

#[test]
fn a_mass_slowdown_or_slow_calibration_means_contention() {
    let _test = start();
    let policy = Policy::default();
    let quiet = estimate_contention(&[1.0, 1.1], &[1.0, 0.9, 1.1, 1.0, 1.2, 1.0], &policy);
    assert!(!quiet.contended);
    let busy_calibration = estimate_contention(&[1.6, 1.8, 1.7], &[1.0; 6], &policy);
    assert!(busy_calibration.contended);
    assert_eq!(busy_calibration.calibration_factor, 1.7);
    let mass = estimate_contention(&[1.0], &[2.0, 2.1, 1.9, 2.2, 1.0, 1.0], &policy);
    assert!(mass.contended);
    assert!((mass.slowdown() - 1.95).abs() < 1e-9);
    let too_few = estimate_contention(&[1.0], &[3.0, 3.0], &policy);
    assert!(!too_few.contended, "two slow tests are not a mass slowdown");
}

#[test]
fn a_sliding_edit_to_test_time_is_caught() {
    let _test = start();
    let policy = Policy::default();
    assert_eq!(
        edit_to_test_slide(15_000, &[8_500, 8_400, 8_700, 8_600], &policy),
        Some(8_500)
    );
    assert_eq!(
        edit_to_test_slide(9_000, &[8_500, 8_400, 8_700], &policy),
        None
    );
    assert_eq!(
        edit_to_test_slide(30_000, &[8_500], &policy),
        None,
        "too little history"
    );
}
