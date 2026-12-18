use verin_benchmark_harness::compare::pair;
use verin_benchmark_harness::measurement::Aggregate;

fn measured(medians: &[u64]) -> Aggregate {
    let mut sorted = medians.to_vec();
    sorted.sort_unstable();
    Aggregate {
        instructions: Some(sorted[(sorted.len() - 1) / 2]),
        process_instructions: medians.to_vec(),
        ..Aggregate::default()
    }
}

#[test]
fn a_change_within_the_noise_is_the_same() {
    let _test = verin_test_support::start();
    let paired = pair(
        &measured(&[1000, 1020, 1010]),
        &measured(&[1015, 1025, 1012]),
    );
    assert_eq!(paired.verdict, "same");
}

#[test]
fn a_change_beyond_the_noise_is_reported() {
    let _test = verin_test_support::start();
    let a = measured(&[100_000, 100_100, 100_200]);
    assert_eq!(
        pair(&a, &measured(&[110_000, 110_100, 110_200])).verdict,
        "slower"
    );
    assert_eq!(
        pair(&a, &measured(&[90_000, 90_100, 90_200])).verdict,
        "faster"
    );
}

#[test]
fn two_percent_is_never_called_a_difference() {
    let _test = verin_test_support::start();
    let paired = pair(&measured(&[100_000; 3]), &measured(&[101_900; 3]));
    assert_eq!(paired.verdict, "same");
}

#[test]
fn a_few_hundred_instructions_on_a_small_workload_are_never_a_difference() {
    let _test = verin_test_support::start();
    let paired = pair(&measured(&[4_458; 3]), &measured(&[4_629; 3]));
    assert_eq!(paired.verdict, "same");
}
