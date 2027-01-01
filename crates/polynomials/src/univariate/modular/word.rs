//! Euclid's algorithm with one-word row operations. Each step subtracts a
//! multiple of one row by a fixed factor, so Shoup's precomputed quotient
//! replaces the two-word remainder in the inner loop.

use verin_execution::Run;
use verin_number_theory::Modulus;

use super::{ModularPolynomial, normalized_length};
use crate::PolynomialError;

/// The modulus must be below this, so that twice a residue fits a word.
pub(super) const MAXIMUM_MODULUS: u64 = 1 << 63;

/// Row entries between two cancellation checks.
const ENTRIES_PER_CHECK: usize = 1 << 14;

/// `target[j] -= factor * row[j]` for every entry of `row`.
fn subtract_scaled(target: &mut [u64], row: &[u64], factor: u64, modulus: u64) {
    debug_assert!(factor < modulus && modulus < MAXIMUM_MODULUS);
    let quotient = ((u128::from(factor) << 64) / u128::from(modulus)) as u64;
    for (slot, &value) in target.iter_mut().zip(row) {
        let multiple = ((u128::from(quotient) * u128::from(value)) >> 64) as u64;
        // The quotient is at most one short, so this is below 2m.
        let product = factor
            .wrapping_mul(value)
            .wrapping_sub(multiple.wrapping_mul(modulus));
        let product = product.min(product.wrapping_sub(modulus));
        let difference = slot.wrapping_sub(product);
        // A difference below zero wraps to a value above 2^63 > m.
        *slot = difference.min(difference.wrapping_add(modulus));
    }
}

/// Divides `dividend` by `divisor` in place, leaving the normalized
/// remainder and passing each quotient coefficient, highest first, with
/// its power to `emit`. `inverse` belongs to the divisor's leading
/// coefficient.
fn reduce(
    dividend: &mut Vec<u64>,
    divisor: &[u64],
    inverse: u64,
    field: Modulus,
    run: &Run,
    mut emit: impl FnMut(usize, u64),
) -> Result<(), PolynomialError> {
    let row = &divisor[..divisor.len() - 1];
    let mut since_check = ENTRIES_PER_CHECK;
    while dividend.len() > row.len() {
        if since_check >= ENTRIES_PER_CHECK {
            run.check()?;
            since_check = 0;
        }
        since_check += row.len() + 1;
        let top = dividend.pop().expect("longer than the row");
        if top == 0 {
            continue;
        }
        let power = dividend.len() - row.len();
        let coefficient = field.multiply(top, inverse);
        subtract_scaled(&mut dividend[power..], row, coefficient, field.value());
        emit(power, coefficient);
    }
    let length = normalized_length(dividend);
    dividend.truncate(length);
    Ok(())
}

/// Division with remainder by a nonzero divisor whose leading coefficient
/// has the given inverse.
pub(super) fn divide(
    dividend: &ModularPolynomial,
    divisor: &ModularPolynomial,
    inverse: u64,
    run: &Run,
) -> Result<(ModularPolynomial, ModularPolynomial), PolynomialError> {
    let field = dividend.modulus();
    let divisor = divisor.coefficients();
    let mut remainder = dividend.coefficients().to_vec();
    let mut quotient = vec![0; (remainder.len() + 1).saturating_sub(divisor.len())];
    reduce(
        &mut remainder,
        divisor,
        inverse,
        field,
        run,
        |power, value| {
            quotient[power] = value;
        },
    )?;
    let length = normalized_length(&quotient);
    quotient.truncate(length);
    Ok((
        ModularPolynomial::from_normalized(field, quotient),
        ModularPolynomial::from_normalized(field, remainder),
    ))
}

/// The monic gcd; [`PolynomialError::NotInvertible`] when a leading
/// coefficient on the way has no inverse, which a prime modulus excludes.
pub(super) fn gcd(
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    run: &Run,
) -> Result<ModularPolynomial, PolynomialError> {
    let field = left.modulus();
    let mut larger = left.coefficients().to_vec();
    let mut smaller = right.coefficients().to_vec();
    if larger.len() < smaller.len() {
        std::mem::swap(&mut larger, &mut smaller);
    }
    while let Some(&leading) = smaller.last() {
        run.check()?;
        let inverse = field
            .inverse(leading)
            .ok_or(PolynomialError::NotInvertible)?;
        if smaller.len() == 1 {
            return Ok(ModularPolynomial::constant(field, 1));
        }
        reduce(&mut larger, &smaller, inverse, field, run, |_, _| {})?;
        std::mem::swap(&mut larger, &mut smaller);
    }
    ModularPolynomial::from_normalized(field, larger).make_monic()
}
