use cedar_test_runner::execution::{
    MEASUREMENTS_VARIABLE, chunks, plan_jobs, read_records, solo_job,
};
use cedar_test_support::{Measurement, start};

#[test]
fn the_measurements_variable_matches_test_support() {
    let _test = start();
    assert_eq!(
        MEASUREMENTS_VARIABLE,
        cedar_test_support::MEASUREMENTS_VARIABLE
    );
}

#[test]
fn chunks_bound_test_count_and_command_length() {
    let _test = start();
    let names: Vec<String> = (0..150).map(|i| format!("module::test_{i}")).collect();
    let split = chunks(&names);
    assert_eq!(split.iter().map(Vec::len).collect::<Vec<_>>(), [64, 64, 22]);
    assert_eq!(split.concat(), names);
    let long: Vec<String> = (0..10)
        .map(|i| format!("{i}{}", "x".repeat(2_000)))
        .collect();
    assert!(
        chunks(&long)
            .iter()
            .all(|chunk| chunk.iter().map(|n| n.len() + 1).sum::<usize>() <= 6_000)
    );
    assert!(chunks(&[]).is_empty());
}

#[test]
fn the_regular_tier_runs_each_binary_whole() {
    let _test = start();
    let names: Vec<String> = (0..150).map(|i| format!("module::test_{i:03}")).collect();
    // One process per binary, without name filters: every test runs after
    // the same tests every run, so one-time costs never move between tests.
    let jobs = plan_jobs(7, &names, false);
    assert_eq!(jobs.len(), 1);
    assert!(jobs[0].whole_binary && !jobs[0].ignored);
    assert_eq!(jobs[0].names, names);
    assert!(plan_jobs(7, &[], false).is_empty());
}

#[test]
fn ignored_tiers_run_in_chunks_each_warmed_up_by_the_test_before_it() {
    let _test = start();
    let names: Vec<String> = (0..150).map(|i| format!("module::test_{i:03}")).collect();
    let jobs = plan_jobs(7, &names, true);
    let warm_ups: Vec<Option<&str>> = jobs.iter().map(|job| job.warm_up.as_deref()).collect();
    assert_eq!(
        warm_ups,
        [None, Some("module::test_063"), Some("module::test_127")]
    );
    assert!(
        jobs.iter()
            .all(|job| job.binary == 7 && job.ignored && !job.whole_binary)
    );
    assert_eq!(
        jobs.iter()
            .flat_map(|job| job.names.clone())
            .collect::<Vec<_>>(),
        names
    );
    // A test run alone (a repeat) is warmed up by the test before it.
    let repeat = solo_job(7, &names, "module::test_100", false);
    assert_eq!(repeat.names, ["module::test_100"]);
    assert_eq!(repeat.warm_up.as_deref(), Some("module::test_099"));
    assert_eq!(solo_job(7, &names, "module::test_000", false).warm_up, None);
}

#[test]
fn several_guards_in_one_test_add_up() {
    let _test = start();
    let line = |wall, allocations, peak| {
        Measurement {
            test: "a::case".into(),
            wall_nanoseconds: wall,
            instructions: Some(1_000),
            allocations,
            peak_heap_bytes: peak,
            ..Measurement::default()
        }
        .to_json_line()
    };
    let path = std::env::temp_dir().join(format!(
        "cedar-test-runner-records-{}.jsonl",
        std::process::id()
    ));
    std::fs::write(
        &path,
        format!("{}\n{}\ngarbage\n", line(100, 2, 64), line(50, 3, 32)),
    )
    .unwrap();
    let records = read_records(&path);
    let _ = std::fs::remove_file(&path);
    let record = &records["a::case"];
    assert_eq!(
        (
            record.wall_nanoseconds,
            record.allocations,
            record.peak_heap_bytes
        ),
        (150, 5, 64)
    );
    assert_eq!(record.instructions, Some(2_000));
}
