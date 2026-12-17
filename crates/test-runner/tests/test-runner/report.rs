use cedar_test_runner::classification::{ContentionEstimate, Finding, Policy};
use cedar_test_runner::libtest::Outcome;
use cedar_test_runner::measurement::{Metrics, Observation, TestKey, Tier};
use cedar_test_runner::report::{RunReport, TestReport, bytes, duration, thousands};
use cedar_test_support::start;

fn test(name: &str, wall: u64, outcome: Outcome, findings: Vec<Finding>) -> TestReport {
    TestReport {
        key: TestKey::new("cedar-x", "x", name),
        outcome,
        observation: Observation {
            tier: Tier::Regular,
            metrics: Metrics {
                wall_nanoseconds: Some(wall),
                peak_heap_bytes: Some(wall / 10),
                ..Metrics::default()
            },
            raw_wall_nanoseconds: wall,
            contention: 1.0,
            engine_leaked_bytes: None,
            measured: true,
        },
        runs: 1,
        findings,
        failure_output: None,
    }
}

fn run(tests: Vec<TestReport>) -> RunReport {
    RunReport {
        tier: Tier::Regular,
        scope: "all crates".into(),
        packages: vec!["cedar-x".into()],
        tests,
        skipped: vec![(
            "cedar-x/x::later".into(),
            Some("kernel not implemented yet".into()),
        )],
        contention: ContentionEstimate {
            calibration_factor: 1.0,
            mass_ratio: Some(1.0),
            slowed_fraction: 0.0,
            contended: false,
        },
        instruction_counts: true,
        build_milliseconds: 1_200,
        edit_to_test_milliseconds: 3_400,
        edit_to_test_slide_from: None,
        notes: vec![],
    }
}

#[test]
fn the_summary_lists_slowest_tests_and_failures() {
    let _test = start();
    let policy = Policy::default();
    let over = Finding::OverBudget {
        calibrated_nanoseconds: 2_500_000,
        budget_nanoseconds: 1_000_000,
    };
    let report = run(vec![
        test("quick", 20_000, Outcome::Passed, vec![]),
        test("heavy", 2_500_000, Outcome::Passed, vec![over]),
        test("broken", 5_000, Outcome::Failed, vec![]),
    ]);
    let summary = report.summary(&policy);
    assert!(
        summary.contains("2 passed, 1 failed, 0 crashed, 1 skipped"),
        "{summary}"
    );
    assert!(
        summary.contains("edit-to-test 3.4 s (build 1.2 s)"),
        "{summary}"
    );
    let heavy = summary
        .find("2.50 ms  cedar-x/x::heavy")
        .expect("slowest listed");
    let quick = summary.find("20.0 us  cedar-x/x::quick").expect("listed");
    assert!(heavy < quick, "slowest first");
    assert!(
        summary.contains("cedar-x/x::heavy: median 2.50 ms over the 1.00 ms budget"),
        "{summary}"
    );
    assert!(summary.contains("cedar-x/x::broken: failed"), "{summary}");
    assert!(summary.trim_end().ends_with("FAILED"));
    assert!(report.failed(&policy));
}

#[test]
fn contention_and_flagged_regressions_do_not_fail_the_run() {
    let _test = start();
    let policy = Policy::default();
    let report = run(vec![
        test(
            "a",
            300_000,
            Outcome::Passed,
            vec![Finding::Contended { ratio: 2.0 }],
        ),
        test(
            "b",
            300_000,
            Outcome::Passed,
            vec![Finding::InstructionRegression {
                baseline: 100_000,
                current: 200_000,
            }],
        ),
    ]);
    let summary = report.summary(&policy);
    assert!(
        summary.contains(
            "regressions (flagged):\n  cedar-x/x::b: instructions 100,000 -> 200,000 (+100.0%)"
        ),
        "{summary}"
    );
    assert!(
        summary.contains("slower but explained by contention:\n  cedar-x/x::a: 2.00x slower"),
        "{summary}"
    );
    assert!(summary.trim_end().ends_with("ok"));
    assert!(!report.failed(&policy));
}

#[test]
fn the_json_report_carries_every_test_and_finding() {
    let _test = start();
    let policy = Policy::default();
    let report = run(vec![test(
        "a",
        300_000,
        Outcome::Passed,
        vec![Finding::NewTest],
    )]);
    let json = report.to_json(&policy);
    assert_eq!(json["tier"], "regular");
    assert_eq!(json["failed"], false);
    assert_eq!(json["counts"]["passed"], 1);
    assert_eq!(json["edit_to_test_milliseconds"], 3_400);
    assert_eq!(json["tests"][0]["id"], "cedar-x/x::a");
    assert_eq!(json["tests"][0]["metrics"]["wall_nanoseconds"], 300_000);
    assert_eq!(json["tests"][0]["findings"][0]["kind"], "new_test");
    assert_eq!(json["skipped"][0]["reason"], "kernel not implemented yet");
}

#[test]
fn numbers_read_easily() {
    let _test = start();
    assert_eq!(thousands(0), "0");
    assert_eq!(thousands(1_234_567), "1,234,567");
    assert_eq!(duration(950), "950 ns");
    assert_eq!(duration(812_300), "812.3 us");
    assert_eq!(duration(1_420_000), "1.42 ms");
    assert_eq!(bytes(512), "512 B");
    assert_eq!(bytes(3 << 20), "3.0 MiB");
}
