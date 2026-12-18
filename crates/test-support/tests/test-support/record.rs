use verin_test_support::{Measurement, start};

#[test]
fn measurements_serialize_as_one_json_line() {
    let _test = start();
    let measurement = Measurement {
        test: "area::quote\"and\\slash".to_string(),
        wall_nanoseconds: 1_500,
        instructions: None,
        allocations: 3,
        engine_peak_bytes: Some(64),
        ..Measurement::default()
    };
    let line = measurement.to_json_line();
    assert!(!line.contains('\n'));
    assert!(line.starts_with(r#"{"test":"area::quote\"and\\slash","wall_nanoseconds":1500,"instructions":null,"allocations":3,"#));
    assert!(line.contains(r#""engine_peak_bytes":64,"engine_leaked_bytes":null,"#));
}
