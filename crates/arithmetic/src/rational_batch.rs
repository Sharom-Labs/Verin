//! Normalize fractions that share a denominator. The scalar constructor
//! and its verified normalization remain the fallback for a small batch.

use verin_execution::Run;

use crate::{ArithmeticError, Integer, Rational};

impl Rational {
    /// Reduce each `numerators[i] / denominator` to lowest terms.
    ///
    /// For a batch, compute `g = gcd(denominator, product of the nonzero
    /// numerators)` with the product taken modulo the denominator. Each
    /// numerator's gcd with the denominator divides `g`, and `g` itself
    /// divides the denominator. Thus per-entry gcds need only use `g`,
    /// which can be much smaller than the original denominator.
    pub fn with_common_denominator(
        numerators: Vec<Integer>,
        denominator: &Integer,
        run: &Run,
    ) -> Result<Vec<Rational>, ArithmeticError> {
        if denominator.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        let magnitude = denominator.abs();
        if numerators.len() < 8 || magnitude.bit_length() < 192 {
            return scalar(numerators, denominator, run);
        }
        let mut residue = Integer::ONE;
        for numerator in &numerators {
            if !numerator.is_zero() {
                run.check()?;
                let product = residue.multiply(numerator, run)?;
                (_, residue) = product.divide_floor(&magnitude, run)?;
                if residue.is_zero() {
                    // Every factor of the denominator occurred in the batch;
                    // the scalar constructor has an equally small gcd input.
                    return scalar(numerators, denominator, run);
                }
            }
        }
        let common = magnitude.gcd(&residue, run)?;
        let negative = denominator.is_negative();
        numerators
            .into_iter()
            .map(|numerator| {
                if numerator.is_zero() {
                    return Ok(Rational::ZERO);
                }
                let divisor = numerator.gcd(&common, run)?;
                let (numerator, denominator) = if divisor == Integer::ONE {
                    (numerator, magnitude.clone())
                } else {
                    (
                        numerator.divide_exact(&divisor, run)?,
                        magnitude.divide_exact(&divisor, run)?,
                    )
                };
                let numerator = if negative {
                    numerator.negate()
                } else {
                    numerator
                };
                Ok(Rational::from_reduced_parts(numerator, denominator))
            })
            .collect()
    }
}

fn scalar(
    numerators: Vec<Integer>,
    denominator: &Integer,
    run: &Run,
) -> Result<Vec<Rational>, ArithmeticError> {
    numerators
        .into_iter()
        .map(|numerator| Rational::new(numerator, denominator.clone(), run))
        .collect()
}
