use verin_benchmark_harness::measurement::{aggregate, parse_child_output};

const CHILD: &str = r#"{"floor":[{"instructions":100,"cycles":50,"wall_nanoseconds":10,"engine_peak_bytes":0},{"instructions":100,"cycles":50,"wall_nanoseconds":10,"engine_peak_bytes":0}]}
{"id":"w","samples":[{"instructions":1100,"cycles":350,"wall_nanoseconds":110,"engine_peak_bytes":64},{"instructions":1300,"cycles":450,"wall_nanoseconds":130,"engine_peak_bytes":64}],"result":"x + y","error":null}
"#;

#[test]
fn the_measurement_floor_is_subtracted_per_process() {
    let _test = verin_test_support::start();
    let run = parse_child_output(CHILD).unwrap();
    let combined = aggregate("w", &[run.clone(), run]);
    assert_eq!(combined.instructions, Some(1000));
    assert_eq!(combined.process_instructions, vec![1000, 1000]);
    assert_eq!(combined.cycles, Some(300));
    assert_eq!(combined.result.as_deref(), Some("x + y"));
    assert_eq!(combined.error, None);
    assert_eq!(combined.process_spread(), Some(0.0));
}

#[test]
fn processes_that_disagree_on_the_result_are_an_error() {
    let _test = verin_test_support::start();
    let first = parse_child_output(CHILD).unwrap();
    let second = parse_child_output(&CHILD.replace("x + y", "y + x")).unwrap();
    assert!(aggregate("w", &[first, second]).error.is_some());
}

#[test]
fn a_workload_a_process_did_not_run_is_an_error() {
    let _test = verin_test_support::start();
    let run = parse_child_output(CHILD).unwrap();
    assert!(aggregate("missing", &[run]).error.is_some());
}

#[test]
fn efficiency_uses_process_cpu_time_after_subtracting_its_floor() {
    let _test = verin_test_support::start();
    let run = parse_child_output(
        r#"
        {"threads":4,"floor":[{"cpu_nanoseconds":10,"wall_nanoseconds":20}]}
        {"id":"w","samples":[{"cpu_nanoseconds":310,"wall_nanoseconds":120}],"result":"x"}
    "#,
    )
    .unwrap();
    let threads = run.threads.unwrap();
    let workload = aggregate("w", &[run]);
    assert_eq!(workload.cpu_nanoseconds, Some(300));
    assert_eq!(workload.parallel_efficiency(threads), Some(0.75));
    assert_eq!(
        aggregate("w", &[parse_child_output(CHILD).unwrap()]).parallel_efficiency(threads),
        None
    );
}
