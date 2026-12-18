//! Compute an exact prime power past the recombination bound.

use cedar_arithmetic::{ArithmeticError, Integer};
use cedar_execution::Run;

fn coefficient_norm(coefficients: &[Integer]) -> Integer {
    let mut norm = Integer::ZERO;
    let mut i = 0;
    while i < coefficients.len() {
        norm = norm.add(&coefficients[i].abs());
        i += 1;
    }
    norm
}

fn bound(mut norm: Integer, mut half: usize) -> Integer {
    norm = norm.add(&norm);
    while half > 0 {
        norm = norm.add(&norm);
        half -= 1;
    }
    norm
}

pub(crate) fn lift_modulus(
    coefficients: &[Integer],
    characteristic: u64,
    half: usize,
    run: &Run,
) -> Result<Option<Integer>, ArithmeticError> {
    if characteristic < 2 {
        return Ok(None);
    }
    let prime = Integer::from_u64(characteristic);
    let target = bound(coefficient_norm(coefficients), half);
    let mut m = prime.clone();
    while m <= target {
        m = m.multiply(&prime, run)?;
    }
    Ok(Some(m))
}
