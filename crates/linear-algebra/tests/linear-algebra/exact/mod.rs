mod berkowitz;
mod integer;
mod modular;
mod multimodular;
mod rational;

use crate::engine::{Integer, Rational, Run};
use cedar_linear_algebra::exact::rational::RationalMatrix;

pub fn run() -> Run {
    Run::unlimited()
}

pub fn integer_entries(entries: &[i64]) -> Vec<Integer> {
    entries
        .iter()
        .map(|&value| Integer::from_i64(value))
        .collect()
}

pub fn rational(numerator: i64, denominator: i64) -> Rational {
    Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        &run(),
    )
    .unwrap()
}

pub fn rational_matrix(rows: usize, columns: usize, entries: &[(i64, i64)]) -> RationalMatrix {
    RationalMatrix {
        rows,
        columns,
        entries: entries.iter().map(|&(n, d)| rational(n, d)).collect(),
    }
}

pub fn integer_matrix(rows: usize, columns: usize, entries: &[i64]) -> RationalMatrix {
    let pairs: Vec<(i64, i64)> = entries.iter().map(|&value| (value, 1)).collect();
    rational_matrix(rows, columns, &pairs)
}
