use cedar_execution::process_resident_memory;

#[test]
fn reports_where_the_platform_allows() {
    let measured = process_resident_memory();
    if cfg!(any(target_os = "linux", target_os = "macos")) {
        // A running test binary uses at least a few hundred kilobytes.
        assert!(measured.unwrap() > 100_000);
    } else {
        assert_eq!(measured, None);
    }
}
