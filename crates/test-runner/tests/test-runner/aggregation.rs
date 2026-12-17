use std::collections::BTreeMap;
use std::path::PathBuf;

use cedar_test_runner::aggregation::{observe, take_cheapest_instructions};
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

fn binary() -> TestBinary {
    TestBinary {
        package: "cedar-area".into(),
        target: "area".into(),
        executable: PathBuf::new(),
        directory: PathBuf::new(),
    }
}

#[test]
fn a_flagged_count_is_judged_on_its_cheapest_rerun() {
    let _test = start();
    let factors: BTreeMap<usize, f64> = [(0, 1.0)].into();
    let first_pass = [result(0, run(100_000, 1_300_000))];
    let mut tests = observe(&[binary()], &first_pass, &BTreeMap::new(), &factors, 1);
    // Kernel work only adds to a count: the cheapest rerun is the cost.
    let reruns = [
        result(0, run(100_000, 1_010_000)),
        result(1, run(100_000, 1_150_000)),
    ];
    take_cheapest_instructions(&mut tests, &[binary()], &reruns);
    assert_eq!(tests[0].0.observation.metrics.instructions, Some(1_010_000));
    // A real regression stays: no rerun is cheaper than the first pass.
    let mut tests = observe(&[binary()], &reruns[..1], &BTreeMap::new(), &factors, 1);
    take_cheapest_instructions(&mut tests, &[binary()], &first_pass);
    assert_eq!(tests[0].0.observation.metrics.instructions, Some(1_010_000));
}

#[test]
fn repeats_set_wall_time_and_the_first_pass_sets_instructions() {
    let _test = start();
    let binaries = [binary()];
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
