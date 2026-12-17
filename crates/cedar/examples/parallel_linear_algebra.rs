//! Instruction crossover for exact solve, inverse and rank. Run with:
//! `just bench-linear-algebra` (or pass a list of sizes). Wall time is not
//! reported here; use the workload harness on a quiet machine for speedups.

use std::hint::black_box;

use cedar::{CancelToken, Clock, EngineMemory, Integer, Limits, Rational, Run};
use cedar_linear_algebra::exact::rational::{
    RationalMatrix, rank_multimodular, row_reduce, solve_multimodular,
};
use cedar_test_counters::process_counters;

struct Random(u64);

impl Random {
    fn digit(&mut self) -> i64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % 19) as i64 - 9
    }
}

fn with_threads(threads: usize) -> Run {
    Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        threads,
    )
}

fn measure<T>(mut body: impl FnMut() -> T) -> (u64, T) {
    let mut result = black_box(body()); // warm up
    let mut counts = [0; 5];
    for count in &mut counts {
        let before = process_counters()
            .instructions
            .expect("instruction counter");
        let next = black_box(body());
        let after = process_counters()
            .instructions
            .expect("instruction counter");
        *count = after.saturating_sub(before);
        result = next;
    }
    counts.sort_unstable();
    (counts[2], result)
}

fn matrix(rows: usize, columns: usize, mut entry: impl FnMut(usize) -> Rational) -> RationalMatrix {
    RationalMatrix {
        rows,
        columns,
        entries: (0..rows * columns).map(&mut entry).collect(),
    }
}

fn compare<T: PartialEq>(
    size: usize,
    kind: &str,
    operation: &str,
    gauss_jordan: impl FnOnce() -> (u64, T),
    modular: impl Fn(&Run) -> (u64, T),
) {
    let (baseline, expected) = gauss_jordan();
    let mut counts = [0; 2];
    for (index, threads) in [1, 2].into_iter().enumerate() {
        let (count, actual) = modular(&with_threads(threads));
        assert!(
            actual == expected,
            "{operation}: {size}, {kind}, {threads} threads"
        );
        counts[index] = count;
    }
    println!(
        "{size},{kind},{operation},{baseline},{},{}",
        counts[0], counts[1]
    );
}

fn compare_size(size: usize, fractions: bool) {
    let one = with_threads(1);
    let kind = if fractions { "rational" } else { "integer" };
    let mut random = Random(0x5eed_1a00 + size as u64);
    let a = matrix(size, size, |index| {
        // Dense, with exact row scaling in the rational case. A diagonal
        // shift guarantees nonsingularity even at the smallest size.
        let diagonal = if index / size == index % size {
            9 * size as i64 + 1
        } else {
            0
        };
        let denominator = if fractions {
            2 + (index / size % 7) as i64
        } else {
            1
        };
        Rational::new(
            Integer::from_i64(random.digit() + diagonal),
            Integer::from_i64(denominator),
            &one,
        )
        .unwrap()
    });
    let identity = RationalMatrix::identity(size);
    compare(
        size,
        kind,
        "inverse",
        || measure(|| row_reduce(&a, true, &one).unwrap().transform.unwrap()),
        |run| measure(|| solve_multimodular(&a, &identity, run).unwrap().unwrap()),
    );

    let width = 2;
    let rhs = matrix(size, width, |index| {
        let denominator = if fractions { 3 + (index % 5) as i64 } else { 1 };
        Rational::new(
            Integer::from_i64(random.digit()),
            Integer::from_i64(denominator),
            &one,
        )
        .unwrap()
    });
    let joined = matrix(size, size + width, |index| {
        let row = index / (size + width);
        let column = index % (size + width);
        if column < size {
            a.get(row, column)
        } else {
            rhs.get(row, column - size)
        }
        .clone()
    });
    compare(
        size,
        kind,
        "solve",
        || {
            measure(|| {
                let reduced = row_reduce(&joined, false, &one).unwrap().reduced;
                matrix(size, width, |index| {
                    reduced.get(index / width, size + index % width).clone()
                })
            })
        },
        |run| measure(|| solve_multimodular(&a, &rhs, run).unwrap().unwrap()),
    );

    // Use a product U·V for a dense non-full-rank matrix, where the
    // existing one-prime full-rank proof cannot improve Gauss-Jordan.
    let half = size / 2;
    let left: Vec<_> = (0..size * half).map(|_| random.digit()).collect();
    let right: Vec<_> = (0..half * size).map(|_| random.digit()).collect();
    let deficient = matrix(size, size, |index| {
        let row = index / size;
        let column = index % size;
        let value = (0..half)
            .map(|k| left[row * half + k] * right[k * size + column])
            .sum();
        let denominator = if fractions { 2 + (row % 7) as i64 } else { 1 };
        Rational::new(
            Integer::from_i64(value),
            Integer::from_i64(denominator),
            &one,
        )
        .unwrap()
    });
    compare(
        size,
        kind,
        "rank (deficient)",
        || measure(|| row_reduce(&deficient, false, &one).unwrap().pivots.len()),
        |run| measure(|| rank_multimodular(&deficient, run).unwrap()),
    );
}

fn main() {
    let sizes: Vec<usize> = std::env::args()
        .skip(1)
        .map(|size| size.parse().expect("matrix size"))
        .collect();
    let sizes = if sizes.is_empty() {
        vec![2, 3, 4, 6, 8, 12, 16, 24, 32]
    } else {
        sizes
    };
    println!("size,entries,operation,gauss-jordan,modular (1 thread),modular (2 threads)");
    for size in sizes {
        for fractions in [false, true] {
            compare_size(size, fractions);
        }
    }
}
