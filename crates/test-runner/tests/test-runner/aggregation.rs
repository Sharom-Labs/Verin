use std::collections::BTreeMap;
use std::path::PathBuf;

use cedar_test_runner::aggregation::observe;
use cedar_test_runner::cargo::TestBinary;
use cedar_test_runner::execution::{JobResult, TestRun};
use cedar_test_runner::libtest::Outcome;
use cedar_test_runner::measurement::GuardRecord;
use cedar_test_support::start;

fn run(wall: u64, instructions: u64) -> TestRun {
    TestRun {
        name: "area::case".into(),
        outcome: Outcome::Passed,
        progress_wall_nanoseconds: None,
        record: Some(GuardRecord {
            test: "area::case".into(),
            wall_nanoseconds: wall,
            instructions: Some(instructions),
            allocations: 4,
            ..GuardRecord::default()
        }),
        failure_output: None,
    }
}

fn result(group: usize, run: TestRun) -> JobResult {
    JobResult {
        group,
        binary: 0,
        runs: vec![run],
        calibration_nanoseconds: [1_000, 1_000],
        unfinished: Vec::new(),
        retry_warm_up: None,
        process_growth_bytes: None,
    }
}

#[test]
fn repeats_set_wall_time_and_the_first_pass_sets_instructions() {
    let _test = start();
    let binaries = [TestBinary {
        package: "cedar-area".into(),
        target: "area".into(),
        executable: PathBuf::new(),
        directory: PathBuf::new(),
    }];
    // The first pass ran the test inside its chunk; the repeats (each a
    // fresh process) counted more instructions and took longer. Baselines
    // hold first-pass instructions only, so the first pass's count is the
    // one compared; wall time is the repeats' median.
    let results = [
        result(0, run(2_000_000, 1_000_000)),
        result(1, run(1_500_000, 1_300_000)),
        result(2, run(1_400_000, 1_400_000)),
        result(3, run(1_600_000, 1_200_000)),
    ];
    let factors: BTreeMap<usize, f64> = (0..4).map(|group| (group, 1.0)).collect();
    let observed = observe(&binaries, &results, &BTreeMap::new(), &factors, 1);
    let (report, group) = &observed[0];
    assert_eq!(*group, 0);
    assert_eq!(report.runs, 3);
    assert_eq!(report.observation.metrics.instructions, Some(1_000_000));
    assert_eq!(report.observation.metrics.allocations, Some(4));
    assert_eq!(report.observation.metrics.wall_nanoseconds, Some(1_500_000));
}
