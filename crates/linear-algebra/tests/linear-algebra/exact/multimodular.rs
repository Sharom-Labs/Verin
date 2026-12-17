use std::time::Duration;

use cedar_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
use cedar_kernel::{ErrorKind, Integer};
use cedar_linear_algebra::exact::integer;
use cedar_linear_algebra::exact::multimodular::{
    determinant, determinant_with_threshold, primes, primes_needed,
};

use super::{integer_entries, run};

/// A small deterministic generator (xorshift).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// An integer of up to `limbs` 64-bit limbs, either sign.
    fn integer(&mut self, limbs: usize) -> Integer {
        let mut value = Integer::ZERO;
        for _ in 0..limbs {
            value = value.shift_left(64).add(&Integer::from_u64(self.next()));
        }
        if self.next().is_multiple_of(2) {
            value.negate()
        } else {
            value
        }
    }

    fn matrix(&mut self, size: usize, limbs: usize) -> Vec<Integer> {
        (0..size * size).map(|_| self.integer(limbs)).collect()
    }
}

fn run_with_threads(threads: usize) -> Run {
    Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        threads,
    )
}

#[test]
fn known_determinants() {
    let _test = cedar_test_support::start();
    let run = run();
    assert_eq!(determinant(0, &[], &run).unwrap(), Integer::ONE);
    assert_eq!(
        determinant(1, &integer_entries(&[-7]), &run).unwrap(),
        Integer::from_i64(-7)
    );
    assert_eq!(
        determinant(3, &integer_entries(&[0, 2, 1, 1, 1, 1, 2, 0, 3]), &run).unwrap(),
        Integer::from_i64(-4)
    );
    assert_eq!(
        determinant(3, &integer_entries(&[1, 2, 3, 4, 5, 6, 7, 8, 9]), &run).unwrap(),
        Integer::ZERO
    );
}

#[test]
fn enough_primes_for_twice_the_hadamard_bound() {
    let _test = cedar_test_support::start();
    let run = run();
    // One 62-bit prime covers small matrices.
    assert_eq!(
        primes_needed(2, &integer_entries(&[1, 2, 3, 4]), &run).unwrap(),
        1
    );
    // det [[2^62, 0], [0, 2^62]] = 2^124 needs more than two 62-bit primes.
    let big = 1i64 << 62;
    assert_eq!(
        primes_needed(2, &integer_entries(&[big, 0, 0, big]), &run).unwrap(),
        3
    );
    let found = primes(3);
    assert!(found.windows(2).all(|pair| pair[0] > pair[1]));
    assert!(found.iter().all(|&prime| prime > 1 << 62));
}

#[test]
fn agrees_with_bareiss() {
    let _test = cedar_test_support::start();
    let run = run();
    let mut random = Random(0x5eed_0101);
    for size in 1..5 {
        let entries = random.matrix(size, 2);
        let expected = integer::determinant(size, entries.clone(), &run).unwrap();
        assert_eq!(
            determinant(size, &entries, &run).unwrap(),
            expected,
            "size {size}"
        );
    }
}

#[test]
#[ignore = "slow: property test, spawns threads"]
fn identical_on_one_two_and_four_threads() {
    let mut random = Random(0x5eed_0102);
    for size in 0..9 {
        for limbs in [1, 2, 5] {
            let entries = random.matrix(size, limbs);
            let expected = integer::determinant(size, entries.clone(), &run()).unwrap();
            for threads in [1, 2, 4] {
                // Threshold 0: the parallel path whenever there are threads.
                let found =
                    determinant_with_threshold(size, &entries, &run_with_threads(threads), 0)
                        .unwrap();
                assert_eq!(
                    found, expected,
                    "size {size}, {limbs} limbs, {threads} threads"
                );
            }
        }
    }
    // A singular matrix: two equal rows.
    let mut entries = random.matrix(6, 3);
    let (first, second) = entries.split_at_mut(6);
    second[..6].clone_from_slice(first);
    for threads in [1, 2, 4] {
        let found = determinant_with_threshold(6, &entries, &run_with_threads(threads), 0).unwrap();
        assert_eq!(found, Integer::ZERO);
    }
}

#[test]
#[ignore = "slow: spawns threads"]
fn cancelled_on_every_thread_count() {
    let entries = Random(0x5eed_0103).matrix(8, 4);
    for threads in [1, 2, 4] {
        let cancel = CancelToken::new();
        cancel.cancel();
        let run = Run::new(
            Limits {
                time_limit: Some(Duration::from_secs(60)),
                ..Limits::default()
            },
            Clock::system(),
            cancel,
            EngineMemory::new(),
            threads,
        );
        let error = determinant_with_threshold(8, &entries, &run, 0).unwrap_err();
        assert!(
            matches!(error.kind, ErrorKind::LimitReached { .. }),
            "{threads} threads: {error}"
        );
    }
}
