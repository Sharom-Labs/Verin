//! A cheap proof that two polynomials have no common factor of positive
//! degree, tried before computing a gcd.
//!
//! Let `g = gcd(a, b)` and, for a variable `v`, let `φ` substitute values
//! modulo a prime for every other variable. With `a = g a'`,
//! `φ(a) = φ(g) φ(a')`; when `φ(a)` keeps the degree of `a` in `v`, so does
//! `φ(g)` (degrees only drop under `φ` and add up under products). `φ(g)`
//! divides both images, so `deg_v g ≤ deg gcd(φ(a), φ(b))`. When that gcd
//! is constant for every variable both use (a variable one of them lacks
//! cannot occur in `g`), `g` has degree zero in every variable: it is an
//! integer. One univariate gcd per variable instead of a multivariate one,
//! which with several variables and high degrees is far slower, and pairs
//! with nothing in common are common (cancelling fractions whose numerator
//! and denominator are already coprime).

use std::sync::OnceLock;

use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use crate::ModularPolynomial;
use crate::multivariate::variables::degrees;
use crate::primes::{FIRST_PRIME_CANDIDATE, previous_prime};
use crate::{MultivariateIntegerPolynomial, PolynomialError};

/// Whether `a` and `b` are proved to share no factor of positive degree.
/// `false` when they may (a common factor, or an evaluation point that
/// lowers a degree).
pub(crate) fn coprime(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let left_degrees = degrees(a);
    let right_degrees = degrees(b);
    // Finding the prime is a primality search: do it once.
    static PRIME: OnceLock<u64> = OnceLock::new();
    let prime = *PRIME.get_or_init(|| {
        let mut candidate = FIRST_PRIME_CANDIDATE;
        previous_prime(&mut candidate)
    });
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let points = points(modulus, a.variable_count());
    let maximum = left_degrees
        .iter()
        .chain(&right_degrees)
        .copied()
        .max()
        .unwrap_or(0) as usize;
    let powers: Vec<Vec<u64>> = points
        .iter()
        .map(|&point| {
            let mut row = Vec::with_capacity(maximum + 1);
            let mut value = 1;
            for _ in 0..=maximum {
                row.push(value);
                value = modulus.multiply(value, point);
            }
            row
        })
        .collect();
    for variable in 0..a.variable_count() {
        run.check()?;
        let degree = left_degrees[variable].min(right_degrees[variable]);
        if degree == 0 {
            continue;
        }
        let left = image(a, variable, left_degrees[variable], &powers, modulus);
        let right = image(b, variable, right_degrees[variable], &powers, modulus);
        let kept = left.degree() == Some(left_degrees[variable] as usize)
            || right.degree() == Some(right_degrees[variable] as usize);
        if !kept || left.gcd_only(&right, run)?.degree() != Some(0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `p` in `x_variable` alone, every other variable at its point.
fn image(
    p: &MultivariateIntegerPolynomial,
    variable: usize,
    degree: u32,
    powers: &[Vec<u64>],
    modulus: Modulus,
) -> ModularPolynomial {
    let mut coefficients = vec![0; degree as usize + 1];
    for (monomial, coefficient) in p.terms() {
        let mut value = remainder_u64(coefficient, modulus.value());
        for (index, &exponent) in monomial.exponents().iter().enumerate() {
            if index != variable {
                value = modulus.multiply(value, powers[index][exponent as usize]);
            }
        }
        let slot = &mut coefficients[monomial.exponents()[variable] as usize];
        *slot = modulus.add(*slot, value);
    }
    ModularPolynomial::new(modulus, coefficients)
}

/// Fixed pseudo-random points: any point not making a leading coefficient
/// vanish proves the same thing, and one that does only gives up.
fn points(modulus: Modulus, count: usize) -> Vec<u64> {
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    (0..count)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            modulus.reduce(state >> 1)
        })
        .collect()
}
