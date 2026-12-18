//! Coefficient transforms for Descartes' rule of signs on `(0, 1)`.
//!
//! For `q` of degree `n`, the roots of `q` in `(0, 1)` correspond to the
//! positive roots of `(x + 1)^n q(1 / (x + 1))`, whose number is at most
//! its coefficients' sign variations and has the same parity. Zero and one
//! variations are exact counts.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use crate::PolynomialError;

/// Sign changes between consecutive nonzero coefficients.
pub(super) fn sign_variations(coefficients: &[Integer]) -> usize {
    let mut count = 0;
    let mut previous = 0;
    for coefficient in coefficients {
        let sign = coefficient.signum();
        if sign != 0 {
            if previous != 0 && sign != previous {
                count += 1;
            }
            previous = sign;
        }
    }
    count
}

/// `q(x + 1)`, by repeated synthetic additions.
pub(super) fn shift_by_one(coefficients: &[Integer], run: &Run) -> Result<Vec<Integer>, Interrupt> {
    let mut result = coefficients.to_vec();
    let length = result.len();
    for outer in 0..length {
        run.check()?;
        let mut index = length - 1;
        while index > outer {
            let sum = result[index - 1].add(&result[index]);
            result[index - 1] = sum;
            index -= 1;
        }
    }
    Ok(result)
}

/// The sign variations bounding the number of roots of `q` in `(0, 1)`.
pub(super) fn unit_interval_variations(
    coefficients: &[Integer],
    run: &Run,
) -> Result<usize, Interrupt> {
    let mut reversed = coefficients.to_vec();
    reversed.reverse();
    Ok(sign_variations(&shift_by_one(&reversed, run)?))
}

/// `2^n q(x / 2)` for `q` of degree `n`: the left half of `(0, 1)` becomes
/// `(0, 1)`.
pub(super) fn halve_variable(coefficients: &[Integer]) -> Vec<Integer> {
    let degree = coefficients.len().saturating_sub(1);
    coefficients
        .iter()
        .enumerate()
        .map(|(index, coefficient)| coefficient.shift_left((degree - index) as u64))
        .collect()
}

/// `q(2^k x)`.
pub(super) fn scale_variable(coefficients: &[Integer], bits: u64) -> Vec<Integer> {
    coefficients
        .iter()
        .enumerate()
        .map(|(index, coefficient)| coefficient.shift_left(bits * index as u64))
        .collect()
}

/// `q(-x)`.
pub(super) fn reflect(coefficients: &[Integer]) -> Vec<Integer> {
    coefficients
        .iter()
        .enumerate()
        .map(|(index, coefficient)| {
            if index % 2 == 1 {
                coefficient.negate()
            } else {
                coefficient.clone()
            }
        })
        .collect()
}

/// Divides by the positive content, keeping signs.
pub(super) fn primitive(
    coefficients: Vec<Integer>,
    run: &Run,
) -> Result<Vec<Integer>, PolynomialError> {
    let mut content = Integer::ZERO;
    for coefficient in &coefficients {
        content = content.gcd(coefficient, run)?;
        if content == Integer::ONE {
            return Ok(coefficients);
        }
    }
    if content.is_zero() {
        return Ok(coefficients);
    }
    let mut result = Vec::with_capacity(coefficients.len());
    for coefficient in &coefficients {
        let (quotient, _) = coefficient.divide_floor(&content, run)?;
        result.push(quotient);
    }
    Ok(result)
}

/// `q / (x - 1)` for `q(1) = 0`, by synthetic division.
pub(super) fn divide_by_x_minus_one(coefficients: &[Integer]) -> Vec<Integer> {
    let degree = coefficients.len() - 1;
    let mut quotient = vec![Integer::ZERO; degree];
    let mut carry = Integer::ZERO;
    let mut index = degree;
    while index > 0 {
        carry = carry.add(&coefficients[index]);
        quotient[index - 1] = carry.clone();
        index -= 1;
    }
    quotient
}

/// The bit count `k` with every root of magnitude below `2^k` (Cauchy's
/// bound `1 + max |c_i| / |c_n|`).
pub(super) fn root_bound_bits(coefficients: &[Integer]) -> u64 {
    let degree = coefficients.len() - 1;
    let mut largest = 0;
    for coefficient in &coefficients[..degree] {
        largest = largest.max(coefficient.bit_length());
    }
    let leading = coefficients[degree].bit_length();
    // max |c_i| / |c_n| < 2^(largest - leading + 1).
    let exponent = largest as i64 - leading as i64 + 1;
    (exponent + 1).max(1) as u64
}

/// The sum of the coefficients: `q(1)`.
pub(super) fn value_at_one(coefficients: &[Integer]) -> Integer {
    let mut total = Integer::ZERO;
    for coefficient in coefficients {
        total = total.add(coefficient);
    }
    total
}
