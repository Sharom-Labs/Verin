use std::time::Duration;

use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
use verin_kernel::{ErrorKind, Integer, Rational};
use verin_linear_algebra::exact::integer;
use verin_linear_algebra::exact::multimodular::{
    determinant, determinant_with_threshold, primes, primes_needed,
};

use verin_linear_algebra::exact::rational::{
    RationalMatrix, inverse, rank_multimodular, row_reduce, solve_multimodular,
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
    let _test = verin_test_support::start();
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
    let _test = verin_test_support::start();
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
    let _test = verin_test_support::start();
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
fn reconstructs_with_boundary_residues_and_a_singular_image() {
    let _test = verin_test_support::start();
    let run = run();
    let prime = Integer::from_u64(primes(1)[0]);
    let radix = Integer::ONE.shift_left(64);
    for entries in [
        // The first modular image has residues at both ends of the range.
        [
            prime.add(&Integer::ONE),
            prime.subtract(&Integer::ONE),
            prime.subtract(&Integer::from_i64(2)),
            Integer::ONE,
        ],
        // The first image is singular but the integer determinant isn't.
        [
            prime.clone(),
            Integer::ONE,
            Integer::ZERO,
            Integer::from_i64(3),
        ],
        // Signed multi-limb entries and the boundary of the inline range.
        [
            radix.shift_left(64).add(&prime).negate(),
            radix.add(&Integer::ONE),
            Integer::from_i64(i64::MIN),
            Integer::from_i64(i64::MAX),
        ],
    ] {
        let expected = integer::determinant(2, entries.to_vec(), &run).unwrap();
        assert_eq!(determinant(2, &entries, &run).unwrap(), expected);
    }
}

#[test]
#[ignore = "slow: exercises row swaps across multiple dense panels"]
fn dense_determinant_with_zero_pivots() {
    let _test = verin_test_support::start();
    // The leading principal minors of I + uvᵀ alternate between zero
    // and one for the first 33 rows. The full determinant is 1 + vᵀu.
    let n = 79;
    let mut entries = Vec::new();
    for i in 0..n {
        let sign = if i <= 32 && i % 2 == 0 { -1 } else { 1 };
        for j in 0..n {
            entries.push(Integer::from_i64(i64::from(i == j) + sign));
        }
    }
    assert_eq!(
        determinant(n, &entries, &run()).unwrap(),
        Integer::from_i64(46)
    );
}

#[test]
fn inverse_reconstructs_signed_numerators_across_many_primes() {
    let _test = verin_test_support::start();
    let run = run();
    let n = 6;
    let scale = 1_i64 << 34;
    let denominators = [3, 5, 7, 11, 13, 17];
    let mut matrix = RationalMatrix::zeros(n, n);
    for (i, &denominator) in denominators.iter().enumerate() {
        let sign = if i == 0 { -1 } else { 1 };
        for j in 0..n {
            let entry = Rational::new(
                Integer::from_i64(scale * (i64::from(i == j) + sign)),
                Integer::from_i64(denominator),
                &run,
            )
            .unwrap();
            matrix.set(i, j, entry);
        }
    }
    let got = inverse(&matrix, &run).unwrap().unwrap();
    // Undo the row scaling on the right of the inverse. Since
    // vᵀu = 4, (I + uvᵀ)⁻¹ = I − uvᵀ/5.
    for i in 0..n {
        let sign = if i == 0 { -1 } else { 1 };
        for (j, &denominator) in denominators.iter().enumerate() {
            let numerator = (5 * i64::from(i == j) - sign) * denominator;
            let expected = Rational::new(
                Integer::from_i64(numerator),
                Integer::from_i64(5 * scale),
                &run,
            )
            .unwrap();
            assert_eq!(*got.get(i, j), expected);
        }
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
            matches!(error.kind, ErrorKind::Interrupted { .. }),
            "{threads} threads: {error}"
        );
    }
}

/// Dense, strictly diagonally dominant, then row-scaled and permuted. The
/// wide entries need multiple primes and give each modular task real work.
fn nonsingular(size: usize, seed: u64, fractional: bool) -> RationalMatrix {
    let run = run();
    let mut random = Random(seed);
    let mut matrix = RationalMatrix::zeros(size, size);
    let diagonal = Integer::ONE.shift_left(131);
    for row in 0..size {
        let denominator = Integer::from_u64(if fractional { 2 + row as u64 % 7 } else { 1 });
        for column in 0..size {
            let mut number = random.integer(2);
            if row == column {
                number = number.add(&diagonal);
            }
            matrix.set(
                (row + 1) % size,
                column,
                Rational::new(number, denominator.clone(), &run).unwrap(),
            );
        }
    }
    matrix
}

#[test]
#[ignore = "slow: multi-prime solve, inverse and rank across thread counts"]
fn exact_linear_algebra_is_independent_of_thread_count() {
    let size = 14;
    let one = run_with_threads(1);
    for seed in [0x5eed_0104, 0x5eed_0105] {
        for fractional in [false, true] {
            let matrix = nonsingular(size, seed, fractional);
            let mut expected = RationalMatrix::zeros(size, 3);
            let mut random = Random(seed + 1);
            for entry in &mut expected.entries {
                *entry = Rational::new(random.integer(1), Integer::from_u64(3), &one).unwrap();
            }
            let right = matrix.multiply(&expected, &one).unwrap();
            let identity = RationalMatrix::identity(size);
            let reference_inverse = inverse(&matrix, &one).unwrap().unwrap();
            assert_eq!(matrix.multiply(&reference_inverse, &one).unwrap(), identity);

            // Two duplicate rows, independent of all remaining rows since
            // the original matrix is nonsingular.
            let mut deficient = matrix.clone();
            for row in [size - 2, size - 1] {
                for column in 0..size {
                    deficient.set(row, column, matrix.get(0, column).clone());
                }
            }
            for threads in [1, 2, 4] {
                let run = run_with_threads(threads);
                assert_eq!(
                    solve_multimodular(&matrix, &right, &run).unwrap(),
                    Some(expected.clone())
                );
                assert_eq!(
                    inverse(&matrix, &run).unwrap().as_ref(),
                    Some(&reference_inverse)
                );
                assert_eq!(rank_multimodular(&matrix, &run).unwrap(), size);
                assert_eq!(rank_multimodular(&deficient, &run).unwrap(), size - 2);
                assert_eq!(inverse(&deficient, &run).unwrap(), None);
                assert_eq!(solve_multimodular(&deficient, &right, &run).unwrap(), None);
            }
        }
    }
}

#[test]
fn primes_dividing_a_pivot_minor_do_not_decide_rank_or_solve() {
    let _test = verin_test_support::start();
    let run = run_with_threads(1);
    let first_prime = Integer::from_u64(9_223_372_036_854_775_783);
    let mut matrix = RationalMatrix::identity(2);
    matrix.set(0, 0, Rational::from_integer(first_prime.negate()));
    let expected = RationalMatrix::identity(2);
    assert_eq!(rank_multimodular(&matrix, &run).unwrap(), 2);
    assert_eq!(
        solve_multimodular(&matrix, &matrix, &run).unwrap(),
        Some(expected)
    );
}

#[test]
#[ignore = "slow: certify rectangular rank with modular pivot gaps"]
fn rank_certifies_a_rectangular_deficiency_after_an_unlucky_image() {
    let run = run_with_threads(1);
    let bad_prime = Integer::from_u64(9_223_372_036_854_775_783);
    let wide = bad_prime.multiply(&Integer::from_i64(7), &run).unwrap();
    for transposed in [false, true] {
        let (rows, columns) = if transposed { (99, 96) } else { (96, 99) };
        let mut matrix = RationalMatrix::zeros(rows, columns);
        let mut set = |row, column, value| {
            let (i, j) = if transposed {
                (column, row)
            } else {
                (row, column)
            };
            matrix.set(i, j, Rational::from_integer(value));
        };
        // Distinct leading positions, in reversed row order, interrupted
        // by zero columns. The largest prime hides every one of them.
        for (i, j) in (0..99).filter(|j| j % 7 != 0).enumerate() {
            set(95 - i, j, wide.clone());
            if j < 96 {
                set(95 - i, j + 3, wide.negate());
            }
        }
        // Give the extra row the sum of the other rows, including tails.
        for j in 0..99 {
            let a = i64::from(j % 7 != 0);
            let b = i64::from(j >= 3 && (j - 3) % 7 != 0);
            set(
                0,
                j,
                wide.multiply(&Integer::from_i64(a - b), &run).unwrap(),
            );
        }
        // The nonmodular reduction sees all the pivots hidden by the first
        // prime and does not depend on the image-rank certificate.
        let exact_rank = row_reduce(&matrix, false, &run).unwrap().pivots.len();
        assert_eq!(exact_rank, 84);
        assert_eq!(rank_multimodular(&matrix, &run).unwrap(), exact_rank);
    }
}

#[test]
#[ignore = "slow: cancellation across thread counts"]
fn solve_inverse_and_rank_observe_cancellation() {
    let matrix = nonsingular(20, 0x5eed_0107, true);
    let right = RationalMatrix::identity(20);
    for threads in [1, 2, 4] {
        let cancel = CancelToken::new();
        let run = Run::new(
            Limits::default(),
            Clock::system(),
            cancel.clone(),
            EngineMemory::new(),
            threads,
        );
        cancel.cancel();
        for error in [
            solve_multimodular(&matrix, &right, &run).unwrap_err(),
            inverse(&matrix, &run).unwrap_err(),
            rank_multimodular(&matrix, &run).unwrap_err(),
        ] {
            assert!(
                matches!(error.kind, ErrorKind::Interrupted { .. }),
                "{threads} threads: {error}"
            );
        }
    }
}

#[test]
#[ignore = "slow: exact large dense determinants and a singular first modular image"]
fn dense_determinants_preserve_the_quotient_and_lifting_fallback() {
    let run = run();
    let n = 128;
    for (diagonal, common) in [(12345_i64, 1_i64), (89, 1_048_575)] {
        // A = diagonal*I + common*J. Its eigenvalues are diagonal
        // (multiplicity n−1) and diagonal + n*common. In the second case
        // the latter equals the lifting prime, but det(A) is nonzero.
        let mut entries = vec![Integer::from_i64(common); n * n];
        for i in 0..n {
            entries[i * n + i] = Integer::from_i64(diagonal + common);
        }
        let (first, rest) = entries.split_at_mut(n);
        first.swap_with_slice(&mut rest[..n]);
        let diagonal_factor = Integer::from_i64(diagonal);
        let mut expected = Integer::from_i64(-(diagonal + n as i64 * common));
        for _ in 1..n {
            expected = expected.multiply(&diagonal_factor, &run).unwrap();
        }
        assert_eq!(determinant(n, &entries, &run).unwrap(), expected);
    }
}
