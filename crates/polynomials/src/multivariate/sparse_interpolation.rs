//! Coefficients of sparse polynomials with known monomials from their
//! values at the powers `β, β², β³, ...` of one point (Zippel 1979).
//!
//! A monomial `t` takes the value `t(β)^j` at `β^j`, so the coefficients
//! solve a transposed Vandermonde system with nodes `t(β)`, which needs
//! quadratic time and linear memory (Zippel, "Interpolating polynomials
//! from their values", 1990, section 3).

use verin_execution::Run;
use verin_number_theory::Modulus;

use super::modular::ModularMultivariate;
use crate::{ModularPolynomial, PolynomialError};

/// Node pairs between two cancellation checks.
const PAIRS_PER_CHECK: usize = 4096;

/// The value of the monomial `exponents`, leaving out `x_0`, where
/// `x_i = point[i - 1]` (one for any variables beyond the point).
pub(super) fn monomial_value(exponents: &[u32], point: &[u64], modulus: Modulus) -> u64 {
    let mut value = 1;
    for (&coordinate, &exponent) in point.iter().zip(&exponents[1..]) {
        if exponent > 0 {
            value = modulus.multiply(value, modulus.power(coordinate, u64::from(exponent)));
        }
    }
    value
}

/// Each term's monomial without `x_0` at `point`.
pub(super) fn term_values(
    polynomial: &ModularMultivariate,
    point: &[u64],
    modulus: Modulus,
) -> Vec<u64> {
    polynomial
        .terms
        .iter()
        .map(|(exponents, _)| monomial_value(exponents, point, modulus))
        .collect()
}

/// From the values at `β^j` to those at `β^(j + 1)`.
pub(super) fn advance(values: &mut [u64], base: &[u64], modulus: Modulus) {
    for (value, step) in values.iter_mut().zip(base) {
        *value = modulus.multiply(*value, *step);
    }
}

/// `polynomial` in `x_0`, each term's other variables already evaluated.
pub(super) fn univariate_image(
    polynomial: &ModularMultivariate,
    values: &[u64],
    modulus: Modulus,
) -> ModularPolynomial {
    let mut coefficients = vec![0u64; polynomial.degree_in(0) as usize + 1];
    for ((exponents, coefficient), value) in polynomial.terms.iter().zip(values) {
        let slot = &mut coefficients[exponents[0] as usize];
        *slot = modulus.add(*slot, modulus.multiply(*coefficient, *value));
    }
    ModularPolynomial::new(modulus, coefficients)
}

/// The `c` with `Σ_l c_l nodes[l]^j = sums[j - 1]` for `j = 1, 2, ...`, or
/// `None` when two nodes agree, a node is zero, or the sums beyond the
/// number of nodes, which must not be fewer, contradict the others. The
/// modulus is a prime.
pub(super) fn solve_power_sums(
    nodes: &[u64],
    sums: &[u64],
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let count = nodes.len();
    debug_assert!(sums.len() >= count);
    // The product of z - node over all nodes, lowest coefficient first.
    let mut master = Vec::with_capacity(count + 1);
    master.push(1u64);
    let mut since_check = PAIRS_PER_CHECK;
    for &node in nodes {
        since_check += master.len();
        if since_check >= PAIRS_PER_CHECK {
            run.check()?;
            since_check = 0;
        }
        master.push(0);
        for index in (0..master.len()).rev() {
            let lower = if index > 0 { master[index - 1] } else { 0 };
            master[index] = modulus.subtract(lower, modulus.multiply(node, master[index]));
        }
    }
    // With q_l = master / (z - node_l), which vanishes at the other nodes,
    // the sums combined with its coefficients leave c_l node_l q_l(node_l).
    let mut solution = Vec::with_capacity(count);
    for &node in nodes {
        since_check += count;
        if since_check >= PAIRS_PER_CHECK {
            run.check()?;
            since_check = 0;
        }
        let mut coefficient = 0;
        let mut combination = 0;
        let mut value = 0;
        for index in (0..count).rev() {
            coefficient = modulus.add(master[index + 1], modulus.multiply(node, coefficient));
            combination = modulus.add(combination, modulus.multiply(coefficient, sums[index]));
            value = modulus.add(modulus.multiply(value, node), coefficient);
        }
        let Some(inverse) = modulus.inverse(modulus.multiply(node, value)) else {
            return Ok(None);
        };
        solution.push(modulus.multiply(combination, inverse));
    }
    let mut weighted = Vec::with_capacity(count);
    for (&node, &coefficient) in nodes.iter().zip(&solution) {
        let power = modulus.power(node, count as u64 + 1);
        weighted.push(modulus.multiply(coefficient, power));
    }
    for &sum in &sums[count..] {
        run.check()?;
        let total = weighted
            .iter()
            .fold(0, |total, &value| modulus.add(total, value));
        if total != sum {
            return Ok(None);
        }
        advance(&mut weighted, nodes, modulus);
    }
    Ok(Some(solution))
}
