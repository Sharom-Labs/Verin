//! Content and primitive part over the integers, and the algorithms that
//! work through them: gcd and square-free decomposition.

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::Run;

use super::RationalPolynomial;
use crate::{IntegerPolynomial, PolynomialError};

impl RationalPolynomial {
    /// `(c, p)` with `self = c * p`, `c > 0` rational and `p` a primitive
    /// integer polynomial (sign kept in `p`). Zero gives `(0, 0)`.
    pub fn content_and_primitive_part(
        &self,
        run: &Run,
    ) -> Result<(Rational, IntegerPolynomial), PolynomialError> {
        if self.is_zero() {
            return Ok((Rational::ZERO, IntegerPolynomial::zero()));
        }
        // The least common multiple of the denominators clears them.
        let mut common = Integer::ONE;
        let mut index = 0;
        while index < self.coefficients.len() {
            let denominator = self.coefficients[index].denominator();
            let gcd = common.gcd(denominator, run)?;
            let (factor, _) = denominator.divide_floor(&gcd, run)?;
            common = common.multiply(&factor, run)?;
            index += 1;
        }
        let mut cleared = Vec::with_capacity(self.coefficients.len());
        let mut index = 0;
        while index < self.coefficients.len() {
            let coefficient = &self.coefficients[index];
            let (factor, _) = common.divide_floor(coefficient.denominator(), run)?;
            cleared.push(coefficient.numerator().multiply(&factor, run)?);
            index += 1;
        }
        let cleared = IntegerPolynomial::new(cleared);
        let content = cleared.content(run)?;
        let primitive = cleared.divide_coefficients(&content, run)?;
        Ok((Rational::new(content, common, run)?, primitive))
    }

    /// `(g, self / g, other / g)` with `g` the monic greatest common
    /// divisor. When both are zero, all three are zero.
    pub fn gcd(
        &self,
        other: &RationalPolynomial,
        run: &Run,
    ) -> Result<(RationalPolynomial, RationalPolynomial, RationalPolynomial), PolynomialError> {
        if self.is_zero() && other.is_zero() {
            let zero = RationalPolynomial::zero();
            return Ok((zero.clone(), zero.clone(), zero));
        }
        let (left_content, left) = self.content_and_primitive_part(run)?;
        let (right_content, right) = other.content_and_primitive_part(run)?;
        let (gcd, left_cofactor, right_cofactor) = left.gcd(&right, run)?;
        // self = left_content * gcd * left_cofactor = (gcd / lc) * (lc *
        // left_content * left_cofactor), and gcd / lc is monic.
        let leading = Rational::from_integer(gcd.leading_coefficient());
        let monic = RationalPolynomial::from_integer_polynomial(&gcd).make_monic(run)?;
        let left_scale = leading.multiply(&left_content, run)?;
        let right_scale = leading.multiply(&right_content, run)?;
        Ok((
            monic,
            RationalPolynomial::from_integer_polynomial(&left_cofactor).scale(&left_scale, run)?,
            RationalPolynomial::from_integer_polynomial(&right_cofactor)
                .scale(&right_scale, run)?,
        ))
    }

    /// `(c, [(f_1, 1), (f_2, 2), ...])` with `self = c * Π f_i^i`, each
    /// `f_i` monic, square-free, of positive degree, and pairwise coprime,
    /// listed in increasing multiplicity; `c` is the leading coefficient.
    /// Zero gives `(0, [])`.
    pub fn square_free_decomposition(
        &self,
        run: &Run,
    ) -> Result<(Rational, Vec<(RationalPolynomial, usize)>), PolynomialError> {
        let (_, primitive) = self.content_and_primitive_part(run)?;
        let (_, integer_factors) = primitive.square_free_decomposition(run)?;
        let mut factors = Vec::with_capacity(integer_factors.len());
        let mut index = 0;
        while index < integer_factors.len() {
            let (factor, multiplicity) = &integer_factors[index];
            let monic = RationalPolynomial::from_integer_polynomial(factor).make_monic(run)?;
            factors.push((monic, *multiplicity));
            index += 1;
        }
        Ok((self.leading_coefficient(), factors))
    }
}
