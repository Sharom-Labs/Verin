//! Instruction crossover for exact solve, inverse and rank. Run with:
//! `just bench-linear-algebra` (or pass a list of sizes). Add `--wall` to
//! get median wall time and speedups if the machine is quiet before and
//! after the run.

use std::hint::black_box;
use std::process::Command;
use std::time::Instant;

use verin::{CancelToken, Clock, EngineMemory, Integer, Limits, Rational, Run};
use verin_linear_algebra::exact::rational::{
    RationalMatrix, rank_multimodular, row_reduce, solve_multimodular,
};
use verin_test_counters::process_counters;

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

fn measure<T>(mut body: impl FnMut() -> T) -> (Cost, T) {
    let mut result = black_box(body()); // warm up
    let mut counts = [0; 5];
    let mut walls = [0; 5];
    for (count, wall) in counts.iter_mut().zip(&mut walls) {
        let before = process_counters()
            .instructions
            .expect("instruction counter");
        let started = Instant::now();
        let next = black_box(body());
        *wall = started.elapsed().as_nanos();
        let after = process_counters()
            .instructions
            .expect("instruction counter");
        *count = after.saturating_sub(before);
        result = next;
    }
    counts.sort_unstable();
    walls.sort_unstable();
    (
        Cost {
            instructions: counts[2],
            wall_nanoseconds: walls[2],
        },
        result,
    )
}

fn matrix(rows: usize, columns: usize, mut entry: impl FnMut(usize) -> Rational) -> RationalMatrix {
    RationalMatrix {
        rows,
        columns,
        entries: (0..rows * columns).map(&mut entry).collect(),
    }
}

#[derive(Clone, Copy, Default)]
struct Cost {
    instructions: u64,
    wall_nanoseconds: u128,
}

struct Row {
    size: usize,
    kind: &'static str,
    operation: &'static str,
    baseline: Cost,
    modular: [Cost; 2],
}

fn compare<T: PartialEq>(
    size: usize,
    kind: &'static str,
    operation: &'static str,
    gauss_jordan: impl FnOnce() -> (Cost, T),
    modular: impl Fn(&Run) -> (Cost, T),
) -> Row {
    let (baseline, expected) = gauss_jordan();
    let mut costs = [Cost::default(); 2];
    for (cost, threads) in costs.iter_mut().zip([1, 2]) {
        let (checked, actual) = modular(&with_threads(threads));
        assert!(
            actual == expected,
            "{operation}: {size}, {kind}, {threads} threads"
        );
        *cost = checked;
    }
    Row {
        size,
        kind,
        operation,
        baseline,
        modular: costs,
    }
}

fn compare_size(size: usize, fractions: bool) -> [Row; 3] {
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
    let inverse = compare(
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
    let solve = compare(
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
    let rank = compare(
        size,
        kind,
        "rank (deficient)",
        || measure(|| row_reduce(&deficient, false, &one).unwrap().pivots.len()),
        |run| measure(|| rank_multimodular(&deficient, run).unwrap()),
    );
    [inverse, solve, rank]
}

fn quiet() -> bool {
    let output = |program: &str, arguments: &[&str]| {
        let output = Command::new(program)
            .args(arguments)
            .env("LC_ALL", "C")
            .output()
            .ok()?;
        if output.status.success() {
            String::from_utf8(output.stdout).ok()
        } else {
            None
        }
    };
    let load = output("uptime", &[]).and_then(|text| {
        text.rsplit_once(':')?
            .1
            .split_whitespace()
            .next()?
            .trim_end_matches(',')
            .parse::<f64>()
            .ok()
    });
    load.is_some_and(|load| load < 4.0)
        && output("ps", &["-ax", "-o", "command="]).is_some_and(|processes| {
            !processes.lines().any(|line| {
                line.split_whitespace()
                    .any(|word| word == "gate.py" || word.ends_with("/gate.py"))
            })
        })
}

fn main() {
    let mut wall = false;
    let mut sizes = Vec::new();
    for argument in std::env::args().skip(1) {
        if argument == "--wall" {
            wall = true;
        } else {
            let size: usize = argument.parse().expect("matrix size");
            assert!(size > 0, "matrix size must be positive");
            sizes.push(size);
        }
    }
    if sizes.is_empty() {
        sizes = vec![2, 3, 4, 6, 8, 12, 16, 24, 32];
    }
    let mut quiet_run = wall && quiet();
    let mut rows = Vec::new();
    for size in sizes {
        for fractions in [false, true] {
            rows.extend(compare_size(size, fractions));
            quiet_run = quiet_run && quiet();
        }
    }
    if wall && !quiet_run {
        eprintln!("Wall-time speedups pending: machine not quiet.");
    }
    print!("size,entries,operation,gauss-jordan,modular (1 thread),modular (2 threads)");
    if quiet_run {
        print!(",gauss-jordan (ns),modular 1 (ns),modular 2 (ns),modular speedup (1/2)");
    }
    println!();
    for Row {
        size,
        kind,
        operation,
        baseline,
        modular: [one, two],
    } in rows
    {
        print!(
            "{size},{kind},{operation},{},{},{}",
            baseline.instructions, one.instructions, two.instructions
        );
        if quiet_run {
            print!(
                ",{},{},{},{:.3}",
                baseline.wall_nanoseconds,
                one.wall_nanoseconds,
                two.wall_nanoseconds,
                one.wall_nanoseconds as f64 / two.wall_nanoseconds as f64
            );
        }
        println!();
    }
}
