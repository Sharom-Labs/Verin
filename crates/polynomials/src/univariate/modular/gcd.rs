//! Greatest common divisors by Euclid's algorithm.

use verin_execution::Run;

use super::ModularPolynomial;
use crate::PolynomialError;

impl ModularPolynomial {
    /// `(g, self / g, other / g)` with `g` the monic greatest common
    /// divisor, so a checker multiplies back. When both are zero, `g` and
    /// both cofactors are zero (`0 = 0 * 0` still multiplies back).
    /// Needs invertible leading coefficients along the way, which a prime
    /// modulus guarantees ([`PolynomialError::NotInvertible`] otherwise).
    pub fn gcd(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<(ModularPolynomial, ModularPolynomial, ModularPolynomial), PolynomialError> {
        self.check_modulus(other)?;
        let gcd = self.gcd_only(other, run)?;
        if gcd.is_zero() {
            return Ok((gcd.clone(), gcd.clone(), gcd));
        }
        let left = self.divide_exact(&gcd, run)?;
        let right = other.divide_exact(&gcd, run)?;
        Ok((gcd, left, right))
    }

    /// The monic gcd without cofactors.
    pub(crate) fn gcd_only(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        let mut larger = self.clone();
        let mut smaller = other.clone();
        if larger.degree() < smaller.degree() {
            std::mem::swap(&mut larger, &mut smaller);
        }
        while !smaller.is_zero() {
            run.check()?;
            let (_, remainder) = larger.divide_with_remainder(&smaller, run)?;
            larger = smaller;
            smaller = remainder;
        }
        larger.make_monic()
    }

    /// `(g, s, t)` with `g` the monic gcd and `s * self + t * other = g`
    /// (Bézout), with `deg s < deg other` and `deg t < deg self` when both
    /// degrees are positive. Both zero give zeros.
    pub fn extended_gcd(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<(ModularPolynomial, ModularPolynomial, ModularPolynomial), PolynomialError> {
        self.check_modulus(other)?;
        let modulus = self.modulus;
        let mut old_r = self.clone();
        let mut r = other.clone();
        let mut old_s = ModularPolynomial::constant(modulus, 1);
        let mut s = ModularPolynomial::zero(modulus);
        let mut old_t = ModularPolynomial::zero(modulus);
        let mut t = ModularPolynomial::constant(modulus, 1);
        while !r.is_zero() {
            run.check()?;
            let (quotient, remainder) = old_r.divide_with_remainder(&r, run)?;
            old_r = r;
            r = remainder;
            let next_s = old_s.subtract(&quotient.multiply(&s, run)?)?;
            old_s = s;
            s = next_s;
            let next_t = old_t.subtract(&quotient.multiply(&t, run)?)?;
            old_t = t;
            t = next_t;
        }
        if old_r.is_zero() {
            let zero = ModularPolynomial::zero(modulus);
            return Ok((zero.clone(), zero.clone(), zero));
        }
        let Some(inverse) = modulus.inverse(old_r.leading_coefficient()) else {
            return Err(PolynomialError::NotInvertible);
        };
        Ok((
            old_r.scale(inverse),
            old_s.scale(inverse),
            old_t.scale(inverse),
        ))
    }
}
