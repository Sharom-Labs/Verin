use cedar_benchmark_harness::runner::{civil_date, short};

#[test]
fn civil_dates() {
    let _test = cedar_test_support::start();
    assert_eq!(civil_date(0), (1970, 1, 1));
    assert_eq!(civil_date(11_016), (2000, 2, 29));
    assert_eq!(civil_date(20_804), (2026, 12, 17));
}

#[test]
fn short_names_drop_the_module() {
    let _test = cedar_test_support::start();
    assert_eq!(
        short("sympy-bench:benchmarks.core.arit:Time_Arit.time_neg[0]"),
        "Time_Arit.time_neg[0]"
    );
}
