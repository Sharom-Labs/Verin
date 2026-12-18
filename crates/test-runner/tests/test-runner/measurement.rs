use verin_test_runner::measurement::{GuardRecord, Metric, Metrics, TestKey, Tier};
use verin_test_support::{Measurement, start};

#[test]
fn ignore_reasons_choose_the_tier() {
    let _test = start();
    assert_eq!(Tier::of_ignored(Some("slow")), Some(Tier::Slow));
    assert_eq!(
        Tier::of_ignored(Some("slow: walks every prime below 10^7")),
        Some(Tier::Slow)
    );
    assert_eq!(Tier::of_ignored(Some("kernel not implemented yet")), None);
    assert_eq!(Tier::of_ignored(Some("slower than it should be")), None);
    assert_eq!(Tier::of_ignored(None), None);
}

#[test]
fn keys_name_package_target_and_test() {
    let _test = start();
    assert_eq!(
        TestKey::new("verin-kernel", "kernel", "guards::a").id(),
        "verin-kernel/kernel::guards::a"
    );
}

#[test]
fn guard_lines_written_by_test_support_parse_back() {
    let _test = start();
    let written = Measurement {
        test: "area::case".to_string(),
        wall_nanoseconds: 1_234,
        instructions: Some(56_789),
        allocations: 3,
        allocated_bytes: 300,
        peak_heap_bytes: 200,
        retained_heap_bytes: -8,
        engine_peak_bytes: Some(4_096),
        engine_leaked_bytes: Some(0),
        process_live_bytes: 10_000,
        panicked: false,
    };
    let parsed = GuardRecord::parse(&written.to_json_line()).expect("parses");
    assert_eq!(
        parsed,
        GuardRecord {
            test: "area::case".to_string(),
            wall_nanoseconds: 1_234,
            instructions: Some(56_789),
            allocations: 3,
            allocated_bytes: 300,
            peak_heap_bytes: 200,
            engine_peak_bytes: Some(4_096),
            engine_leaked_bytes: Some(0),
            process_live_bytes: 10_000,
        }
    );
    assert_eq!(GuardRecord::parse("not json"), None);
}

#[test]
fn metrics_are_addressable_by_name() {
    let _test = start();
    let mut metrics = Metrics::default();
    for (index, metric) in Metric::ALL.into_iter().enumerate() {
        metric.set(&mut metrics, Some(index as u64));
    }
    for (index, metric) in Metric::ALL.into_iter().enumerate() {
        assert_eq!(metric.of(&metrics), Some(index as u64), "{}", metric.name());
    }
}
