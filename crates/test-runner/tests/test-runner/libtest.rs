use std::time::{Duration, Instant};

use verin_test_runner::libtest::{Outcome, Progress, ProgressParser, failure_output, parse_list};
use verin_test_support::start;

#[test]
fn lists_keep_tests_and_drop_benchmarks() {
    let _test = start();
    let listed = parse_list("a::one: test\nb::two: test\nc::bench: benchmark\n\n");
    assert_eq!(listed, ["a::one", "b::two"]);
}

#[test]
fn progress_is_timed_from_the_flushed_test_name() {
    let _test = start();
    let mut parser = ProgressParser::new();
    let t0 = Instant::now();
    let t1 = t0 + Duration::from_micros(250);
    assert!(parser.feed(b"\nrunning 2 tests\n", t0).is_empty());
    assert_eq!(
        parser.feed(b"test a::one ... ", t0),
        [Progress::Started {
            name: "a::one".into(),
            at: t0
        }]
    );
    assert_eq!(parser.running(), Some("a::one"));
    assert_eq!(
        parser.feed(b"ok\n", t1),
        [Progress::Finished {
            name: "a::one".into(),
            outcome: Outcome::Passed,
            at: t1
        }]
    );
    assert_eq!(parser.running(), None);
}

#[test]
fn every_result_form_is_understood() {
    let _test = start();
    let mut parser = ProgressParser::new();
    let now = Instant::now();
    let text = "test a ... FAILED\ntest b - should panic ... ok\ntest c ... ignored\n\
                test d ... ignored, kernel not implemented yet\ntest result: ok. 1 passed\n";
    let outcomes: Vec<(String, Outcome)> = parser
        .feed(text.as_bytes(), now)
        .into_iter()
        .filter_map(|event| match event {
            Progress::Finished { name, outcome, .. } => Some((name, outcome)),
            Progress::Started { .. } => None,
        })
        .collect();
    assert_eq!(
        outcomes,
        [
            ("a".to_string(), Outcome::Failed),
            ("b".to_string(), Outcome::Passed),
            ("c".to_string(), Outcome::Ignored { reason: None }),
            (
                "d".to_string(),
                Outcome::Ignored {
                    reason: Some("kernel not implemented yet".to_string())
                }
            ),
        ]
    );
}

#[test]
fn bytes_may_arrive_in_any_pieces() {
    let _test = start();
    let text = "running 1 test\ntest area::case ... ok\n";
    let now = Instant::now();
    let mut parser = ProgressParser::new();
    let events: Vec<Progress> = text
        .as_bytes()
        .chunks(3)
        .flat_map(|piece| parser.feed(piece, now))
        .collect();
    assert_eq!(events.len(), 2);
    assert!(
        matches!(&events[1], Progress::Finished { name, outcome: Outcome::Passed, .. } if name == "area::case")
    );
    assert_eq!(parser.output(), text);
}

#[test]
fn failure_details_are_cut_per_test() {
    let _test = start();
    let output = "failures:\n\n---- a::one stdout ----\nthread 'a::one' panicked\nleft: 1\n\n\
                  ---- a::two stdout ----\nboom\n\nfailures:\n    a::one\n    a::two\n";
    assert_eq!(
        failure_output(output, "a::one").as_deref(),
        Some("thread 'a::one' panicked\nleft: 1")
    );
    assert_eq!(failure_output(output, "a::two").as_deref(), Some("boom"));
    assert_eq!(failure_output(output, "a::three"), None);
}
