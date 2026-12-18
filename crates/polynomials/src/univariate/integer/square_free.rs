//! Square-free decomposition by Yun's algorithm (Yun 1976).

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::IntegerPolynomial;
use crate::PolynomialError;

/// One step of Yun's algorithm: the factor of the current multiplicity and
/// the next `(remaining, difference)`. A helper so the caller's loop has
/// one early exit, as Aeneas needs.
fn yun_step(
    remaining: &IntegerPolynomial,
    difference: &IntegerPolynomial,
    run: &Run,
) -> Result<(IntegerPolynomial, IntegerPolynomial, IntegerPolynomial), PolynomialError> {
    run.check()?;
    let (factor, next_remaining, next_quotient) = remaining.gcd(difference, run)?;
    let next_difference = next_quotient.subtract(&next_remaining.derivative(run)?);
    Ok((factor, next_remaining, next_difference))
}

impl IntegerPolynomial {
    /// `(c, [(f_1, 1), (f_2, 2), ...])` with `self = c * Π f_i^i`, each
    /// `f_i` primitive with a positive leading coefficient, square-free,
    /// of positive degree, and the `f_i` pairwise coprime; only factors of
    /// positive degree are listed, in increasing multiplicity. `c` is the
    /// content with the sign of the leading coefficient. The zero
    /// polynomial gives `(0, [])`.
    pub fn square_free_decomposition(
        &self,
        run: &Run,
    ) -> Result<(Integer, Vec<(IntegerPolynomial, usize)>), PolynomialError> {
        let mut factors = Vec::new();
        if self.is_zero() {
            return Ok((Integer::ZERO, factors));
        }
        let mut content = self.content(run)?;
        if self.leading_coefficient().is_negative() {
            content = content.negate();
        }
        if self.degree() == Some(0) {
            return Ok((content, factors));
        }
        let primitive = self.divide_coefficients(&content, run)?;
        let derivative = primitive.derivative(run)?;
        let (_, mut remaining, quotient) = primitive.gcd(&derivative, run)?;
        // Invariant: remaining = Π_{j ≥ i} f_j and
        // difference = Σ_{j ≥ i} (j - i + 1) f_j' Π_{k ≥ i, k ≠ j} f_k.
        let mut difference = quotient.subtract(&remaining.derivative(run)?);
        let mut multiplicity = 1;
        while remaining.degree().unwrap_or(0) > 0 {
            let (factor, next_remaining, next_difference) = yun_step(&remaining, &difference, run)?;
            if factor.degree().unwrap_or(0) > 0 {
                factors.push((factor, multiplicity));
            }
            difference = next_difference;
            remaining = next_remaining;
            multiplicity += 1;
        }
        Ok((content, factors))
    }

    /// The product of the distinct irreducible factors of positive degree,
    /// primitive with a positive leading coefficient (1 for constants; 0 for
    /// the zero polynomial).
    pub fn square_free_part(&self, run: &Run) -> Result<IntegerPolynomial, PolynomialError> {
        if self.is_zero() {
            return Ok(IntegerPolynomial::zero());
        }
        let (_, factors) = self.square_free_decomposition(run)?;
        let mut product = IntegerPolynomial::constant(Integer::ONE);
        let mut index = 0;
        while index < factors.len() {
            product = product.multiply(&factors[index].0, run)?;
            index += 1;
        }
        Ok(product)
    }
}
