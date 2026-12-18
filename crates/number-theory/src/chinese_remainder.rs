//! The Chinese remainder theorem, for moduli that need not be coprime.

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::NumberTheoryError;
use crate::extended_gcd::extended_gcd;
use crate::integers;

/// The `x` with `x ≡ residues[i] (mod moduli[i])` for every `i`, as
/// `(x, m)` with `m` the least common multiple of the moduli and
/// `0 ≤ x < m`; `None` when the congruences are inconsistent (possible only
/// when moduli share factors). No congruences give `(0, 1)`.
pub fn chinese_remainder(
    residues: &[Integer],
    moduli: &[Integer],
    run: &Run,
) -> Result<Option<(Integer, Integer)>, NumberTheoryError> {
    if residues.len() != moduli.len() {
        return Err(NumberTheoryError::LengthMismatch);
    }
    let mut value = Integer::ZERO;
    let mut modulus = Integer::ONE;
    let mut index = 0;
    while index < residues.len() {
        let next_modulus = &moduli[index];
        if next_modulus.signum() <= 0 {
            return Err(NumberTheoryError::NonPositiveModulus);
        }
        run.check()?;
        // x = value + modulus * k with modulus * k ≡ residue - value
        // (mod next_modulus); solvable exactly when g divides the right side.
        let (gcd, coefficient, _) = extended_gcd(&modulus, next_modulus, run)?;
        let difference = residues[index].subtract(&value);
        let (quotient, remainder) = integers::divide_floor(&difference, &gcd, run)?;
        if !remainder.is_zero() {
            return Ok(None);
        }
        let (reduced_modulus, _) = integers::divide_floor(next_modulus, &gcd, run)?;
        let step = integers::multiply_modulo(&quotient, &coefficient, &reduced_modulus, run)?;
        let combined_modulus = modulus.multiply(&reduced_modulus, run)?;
        let shifted = value.add(&modulus.multiply(&step, run)?);
        value = integers::modulo(&shifted, &combined_modulus, run)?;
        modulus = combined_modulus;
        index += 1;
    }
    Ok(Some((value, modulus)))
}
