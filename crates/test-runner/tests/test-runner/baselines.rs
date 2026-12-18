use std::collections::BTreeSet;

use verin_test_runner::baselines::{BaselineStore, HISTORY, UpdateMode, WINDOW};
use verin_test_runner::measurement::{Metric, Metrics};
use verin_test_support::start;

fn wall(nanoseconds: u64) -> Metrics {
    Metrics {
        wall_nanoseconds: Some(nanoseconds),
        allocations: Some(3),
        ..Metrics::default()
    }
}

#[test]
fn baselines_are_rolling_medians_of_recent_runs() {
    let _test = start();
    let mut store = BaselineStore::new("machine");
    for nanoseconds in [100, 900, 120, 110, 105] {
        store.update([("p/t::a", &wall(nanoseconds))], UpdateMode::Rolling);
    }
    assert_eq!(store.summary("p/t::a").unwrap().wall_nanoseconds, Some(110));
    assert_eq!(store.summary("p/t::a").unwrap().instructions, None);
    for _ in 0..WINDOW {
        store.update([("p/t::a", &wall(500))], UpdateMode::Rolling);
    }
    assert_eq!(
        store.tests["p/t::a"].samples(Metric::WallNanoseconds).len(),
        WINDOW
    );
    assert_eq!(
        store.summary("p/t::a").unwrap().wall_nanoseconds,
        Some(500),
        "intentional changes are absorbed"
    );
}

#[test]
fn a_change_landed_on_main_is_the_baseline_within_two_runs() {
    let _test = start();
    let mut store = BaselineStore::new("machine");
    let run = |instructions, allocations| Metrics {
        instructions: Some(instructions),
        allocations: Some(allocations),
        ..Metrics::default()
    };
    for instructions in [1_000_000, 1_020_000, 990_000, 1_010_000, 1_000_000] {
        store.update([("p/t::a", &run(instructions, 500))], UpdateMode::Rolling);
    }
    // A merge makes the test cost more. Allocation counts reproduce
    // exactly, so the next run already compares against the new count;
    // instruction counts carry a few percent of noise, so one stray sample
    // never becomes the baseline, but two do.
    store.update([("p/t::a", &run(1_300_000, 560))], UpdateMode::Rolling);
    let baseline = store.summary("p/t::a").unwrap();
    assert_eq!(baseline.allocations, Some(560));
    assert_eq!(baseline.instructions, Some(1_010_000));
    store.update([("p/t::a", &run(1_310_000, 560))], UpdateMode::Rolling);
    assert_eq!(
        store.summary("p/t::a").unwrap().instructions,
        Some(1_300_000)
    );
}

#[test]
fn a_restart_makes_one_run_the_whole_baseline() {
    let _test = start();
    let mut store = BaselineStore::new("machine");
    for nanoseconds in [100, 110, 105] {
        store.update([("p/t::a", &wall(nanoseconds))], UpdateMode::Rolling);
    }
    store.update([("p/t::a", &wall(60))], UpdateMode::Restart);
    assert_eq!(store.tests["p/t::a"].samples(Metric::WallNanoseconds), [60]);
    assert_eq!(store.summary("p/t::a").unwrap().wall_nanoseconds, Some(60));
}

#[test]
fn branches_only_record_missing_baselines() {
    let _test = start();
    let mut store = BaselineStore::new("machine");
    store.update([("p/t::old", &wall(100))], UpdateMode::Rolling);
    let guarded = |instructions| Metrics {
        instructions: Some(instructions),
        ..wall(900)
    };
    store.update(
        [("p/t::old", &guarded(1_000)), ("p/t::new", &wall(50))],
        UpdateMode::NewTestsOnly,
    );
    store.update([("p/t::old", &guarded(9_000))], UpdateMode::NewTestsOnly);
    assert_eq!(store.summary("p/t::old").unwrap().instructions, Some(1_000));
    assert_eq!(
        store.summary("p/t::old").unwrap().wall_nanoseconds,
        Some(100)
    );
    assert_eq!(
        store.summary("p/t::new").unwrap().wall_nanoseconds,
        Some(50)
    );
    store.update([("p/t::other", &wall(1))], UpdateMode::Never);
    assert!(store.summary("p/t::other").is_none());
}

#[test]
fn baselines_survive_a_round_trip_through_json() {
    let _test = start();
    let mut store = BaselineStore::new("host-macos-aarch64");
    store.update([("p/t::a", &wall(100))], UpdateMode::Rolling);
    store.record_calibration(700_000);
    store.record_edit_to_test("regular:all", 8_500);
    assert_eq!(BaselineStore::from_json(&store.to_json()), Some(store));
}

#[test]
fn the_calibration_reference_is_the_quietest_recent_run() {
    let _test = start();
    let mut store = BaselineStore::new("machine");
    assert_eq!(store.calibration_reference(), None);
    for nanoseconds in [720, 700, 950] {
        store.record_calibration(nanoseconds);
    }
    assert_eq!(store.calibration_reference(), Some(700));
    for _ in 0..HISTORY {
        store.record_calibration(800);
    }
    assert_eq!(
        store.calibration_reference(),
        Some(800),
        "old samples age out"
    );
}

#[test]
fn deleted_tests_are_forgotten_only_in_crates_that_ran() {
    let _test = start();
    let mut store = BaselineStore::new("machine");
    for id in ["a/t::kept", "a/t::deleted", "b/t::untouched"] {
        store.update([(id, &wall(1))], UpdateMode::Rolling);
    }
    let listed: BTreeSet<String> = ["a/t::kept".to_string()].into();
    store.forget_unlisted(&["a".to_string()], &listed);
    assert_eq!(
        store.tests.keys().collect::<Vec<_>>(),
        ["a/t::kept", "b/t::untouched"]
    );
}
