use std::path::PathBuf;

use cedar_test_runner::baselines::UpdateMode;
use cedar_test_runner::measurement::Tier;
use cedar_test_runner::options::Options;
use cedar_test_support::start;

fn parse(arguments: &[&str]) -> Result<Options, String> {
    Options::parse(arguments.iter().map(|a| a.to_string()))
}

#[test]
fn defaults_run_the_regular_tier_of_everything() {
    let _test = start();
    let options = parse(&[]).unwrap();
    assert_eq!(options.tier, Tier::Regular);
    assert_eq!(options.changed_since, None);
    assert!(options.packages.is_empty());
    assert_eq!(options.baselines, None);
    assert_eq!(options.baselines_file, None);
    assert!(!options.fail_on_regression);
}

#[test]
fn every_option_is_understood() {
    let _test = start();
    let options = parse(&[
        "--tier",
        "slow",
        "--changed",
        "main",
        "-p",
        "a",
        "--package",
        "b",
        "--workers",
        "3",
        "--baselines",
        "never",
        "--baselines-file",
        "baselines.json",
        "--fail-on-regression",
        "--report",
        "out.json",
        "--timeout",
        "5",
    ])
    .unwrap();
    assert_eq!(options.tier, Tier::Slow);
    assert_eq!(options.changed_since.as_deref(), Some("main"));
    assert_eq!(options.packages, ["a", "b"]);
    assert_eq!(options.workers, Some(3));
    assert_eq!(options.baselines, Some(UpdateMode::Never));
    assert_eq!(
        options.baselines_file,
        Some(PathBuf::from("baselines.json"))
    );
    assert!(options.fail_on_regression);
    assert_eq!(options.report, Some(PathBuf::from("out.json")));
    assert_eq!(options.timeout_seconds, Some(5));
}

#[test]
fn mistakes_are_errors() {
    let _test = start();
    assert!(parse(&["--tier", "slwo"]).unwrap_err().contains("slwo"));
    assert!(parse(&["--workers"]).unwrap_err().contains("needs a value"));
    assert!(parse(&["--workers", "many"]).is_err());
    assert!(parse(&["--verbose"]).unwrap_err().contains("--verbose"));
}
