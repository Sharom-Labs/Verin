//! Gaussian integers `a + b i`, enough for contents and normalization:
//! Euclid's algorithm with nearest-integer quotients (the Gaussian
//! integers are a Euclidean domain under the norm `a^2 + b^2`).

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::PolynomialError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct GaussianInteger {
    pub real: Integer,
    pub imaginary: Integer,
}

impl GaussianInteger {
    pub fn new(real: Integer, imaginary: Integer) -> GaussianInteger {
        GaussianInteger { real, imaginary }
    }

    pub fn zero() -> GaussianInteger {
        GaussianInteger::new(Integer::ZERO, Integer::ZERO)
    }

    pub fn is_zero(&self) -> bool {
        self.real.is_zero() && self.imaginary.is_zero()
    }

    pub fn subtract(&self, other: &GaussianInteger) -> GaussianInteger {
        GaussianInteger::new(
            self.real.subtract(&other.real),
            self.imaginary.subtract(&other.imaginary),
        )
    }

    pub fn multiply(
        &self,
        other: &GaussianInteger,
        run: &Run,
    ) -> Result<GaussianInteger, PolynomialError> {
        let rr = self.real.multiply(&other.real, run)?;
        let ii = self.imaginary.multiply(&other.imaginary, run)?;
        let ri = self.real.multiply(&other.imaginary, run)?;
        let ir = self.imaginary.multiply(&other.real, run)?;
        Ok(GaussianInteger::new(rr.subtract(&ii), ri.add(&ir)))
    }

    /// Exact quotient by a nonzero Gaussian integer.
    pub(super) fn divide_exact(&self, divisor: &Self, run: &Run) -> Result<Self, PolynomialError> {
        let numerator = self.multiply(&divisor.conjugate(), run)?;
        let norm = divisor.norm(run)?;
        let (real, re) = numerator.real.divide_floor(&norm, run)?;
        let (imaginary, im) = numerator.imaginary.divide_floor(&norm, run)?;
        if !re.is_zero() || !im.is_zero() {
            return Err(PolynomialError::NotDivisible);
        }
        Ok(Self::new(real, imaginary))
    }

    pub fn conjugate(&self) -> GaussianInteger {
        GaussianInteger::new(self.real.clone(), self.imaginary.negate())
    }

    pub fn norm(&self, run: &Run) -> Result<Integer, PolynomialError> {
        Ok(self
            .real
            .multiply(&self.real, run)?
            .add(&self.imaginary.multiply(&self.imaginary, run)?))
    }

    /// `self * i`.
    pub fn times_i(&self) -> GaussianInteger {
        GaussianInteger::new(self.imaginary.negate(), self.real.clone())
    }

    /// The unit `i^k` (`k` in `0..4`) whose product with `self` has a
    /// positive real part and a nonnegative imaginary part; 0 for zero.
    pub fn normalizing_power(&self) -> u32 {
        let mut value = self.clone();
        let mut k = 0;
        while k < 4 {
            if value.real.signum() > 0 && value.imaginary.signum() >= 0 {
                return k;
            }
            value = value.times_i();
            k += 1;
        }
        0
    }

    /// `self * i^k`.
    pub fn rotate(&self, k: u32) -> GaussianInteger {
        let mut value = self.clone();
        let mut step = 0;
        while step < k % 4 {
            value = value.times_i();
            step += 1;
        }
        value
    }

    /// The quotient rounded to the nearest Gaussian integer.
    fn rounded_quotient(
        &self,
        divisor: &GaussianInteger,
        run: &Run,
    ) -> Result<GaussianInteger, PolynomialError> {
        let numerator = self.multiply(&divisor.conjugate(), run)?;
        let norm = divisor.norm(run)?;
        Ok(GaussianInteger::new(
            round(&numerator.real, &norm, run)?,
            round(&numerator.imaginary, &norm, run)?,
        ))
    }

    /// The greatest common divisor, normalized (positive real part,
    /// nonnegative imaginary part); zero only for two zeros.
    pub fn gcd(
        &self,
        other: &GaussianInteger,
        run: &Run,
    ) -> Result<GaussianInteger, PolynomialError> {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            run.check()?;
            let quotient = a.rounded_quotient(&b, run)?;
            let rest = a.subtract(&quotient.multiply(&b, run)?);
            a = b;
            b = rest;
        }
        let k = a.normalizing_power();
        Ok(a.rotate(k))
    }

    /// Whether this is one of `1, i, -1, -i`.
    pub fn is_unit(&self, run: &Run) -> Result<bool, PolynomialError> {
        Ok(self.norm(run)? == Integer::ONE)
    }
}

/// `numerator / denominator` rounded to the nearest integer (halves up),
/// `denominator > 0`.
fn round(
    numerator: &Integer,
    denominator: &Integer,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let two = Integer::from_i64(2);
    let doubled = numerator.multiply(&two, run)?.add(denominator);
    Ok(doubled
        .divide_floor(&denominator.multiply(&two, run)?, run)?
        .0)
}
