//! Complex rationals, for polynomials restricted to a line.

use cedar_arithmetic::Rational;
use cedar_execution::Run;

use crate::PolynomialError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Gaussian {
    pub(super) real: Rational,
    pub(super) imaginary: Rational,
}

impl Gaussian {
    pub(super) fn new(real: Rational, imaginary: Rational) -> Gaussian {
        Gaussian { real, imaginary }
    }

    pub(super) fn zero() -> Gaussian {
        Gaussian::new(Rational::ZERO, Rational::ZERO)
    }

    pub(super) fn add(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, PolynomialError> {
        Ok(Gaussian::new(
            self.real.add(&other.real, run)?,
            self.imaginary.add(&other.imaginary, run)?,
        ))
    }

    pub(super) fn multiply(
        &self,
        other: &Gaussian,
        run: &Run,
    ) -> Result<Gaussian, PolynomialError> {
        let real = self
            .real
            .multiply(&other.real, run)?
            .subtract(&self.imaginary.multiply(&other.imaginary, run)?, run)?;
        let imaginary = self
            .real
            .multiply(&other.imaginary, run)?
            .add(&self.imaginary.multiply(&other.real, run)?, run)?;
        Ok(Gaussian::new(real, imaginary))
    }
}
