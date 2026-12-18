use verin_benchmark_harness::options::Options;

fn parse(arguments: &[&str]) -> Result<Options, String> {
    Options::parse(arguments.iter().map(|a| a.to_string()))
}

#[test]
fn defaults_and_comparison_rounds() {
    let _test = verin_test_support::start();
    let plain = parse(&[]).unwrap();
    assert_eq!((plain.rounds(), plain.repeats), (3, 9));
    assert_eq!(plain.threads, None);
    let compare = parse(&["--compare", "main", "--threads", "4", "--only", "Printing"]).unwrap();
    assert_eq!(compare.threads, Some(4));
    assert_eq!(compare.rounds(), 5);
    assert!(compare.selects("sympy-bench:benchmarks.printing:TimePolyPrinting"));
    assert!(!compare.selects("sympy-bench:benchmarks.core.arit:Time_Arit.time_neg[0]"));
}

#[test]
fn bad_options_are_refused() {
    let _test = verin_test_support::start();
    assert!(parse(&["--rounds", "0"]).is_err());
    assert!(parse(&["--threads", "0"]).is_err());
    assert!(parse(&["--threads"]).is_err());
    assert!(parse(&["--baselines", "sometimes"]).is_err());
    assert!(parse(&["--frobnicate"]).is_err());
}
