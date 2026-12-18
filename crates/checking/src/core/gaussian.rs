//! Exact complex rationals `a + b i`, the values the exact checkers evaluate
//! in. Written independently of the construction rules' arithmetic, so a
//! bug has to exist in both to slip through.

use cedar_arithmetic::{ArithmeticError, Integer, Rational};
use cedar_execution::Run;

/// Exponents beyond this, and roots of values beyond `i64`, are not
/// evaluated: the point is skipped instead.
const LARGEST_EXPONENT: i64 = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gaussian {
    pub real: Rational,
    pub imaginary: Rational,
}

/// What exponentiation gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PowerResult {
    Value(Gaussian),
    /// Not a defined value (zero to a nonzero exponent with nonpositive real part).
    Undefined,
    /// Defined, but not a complex rational, or too large to compute.
    NotExact,
}

fn zero() -> Rational {
    Rational::from_integer(Integer::ZERO)
}

impl Gaussian {
    pub const ZERO: Gaussian = Gaussian {
        real: Rational::ZERO,
        imaginary: Rational::ZERO,
    };
    pub const ONE: Gaussian = Gaussian {
        real: Rational::ONE,
        imaginary: Rational::ZERO,
    };
    /// The imaginary unit `i`.
    pub const UNIT: Gaussian = Gaussian {
        real: Rational::ZERO,
        imaginary: Rational::ONE,
    };

    pub fn real(value: Rational) -> Gaussian {
        Gaussian {
            real: value,
            imaginary: zero(),
        }
    }

    pub fn from_i64(value: i64) -> Gaussian {
        Gaussian::real(Rational::from_integer(Integer::from_i64(value)))
    }

    pub fn is_zero(&self) -> bool {
        self.real.is_zero() && self.imaginary.is_zero()
    }

    pub fn is_real(&self) -> bool {
        self.imaginary.is_zero()
    }

    pub fn add(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, ArithmeticError> {
        if self.is_real() && other.is_real() {
            return Ok(Gaussian::real(self.real.add(&other.real, run)?));
        }
        Ok(Gaussian {
            real: self.real.add(&other.real, run)?,
            imaginary: self.imaginary.add(&other.imaginary, run)?,
        })
    }

    pub fn negate(&self) -> Gaussian {
        Gaussian {
            real: self.real.negate(),
            imaginary: self.imaginary.negate(),
        }
    }

    pub fn subtract(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, ArithmeticError> {
        self.add(&other.negate(), run)
    }

    pub fn multiply(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, ArithmeticError> {
        if self.is_real() && other.is_real() {
            return Ok(Gaussian::real(self.real.multiply(&other.real, run)?));
        }
        let real = self
            .real
            .multiply(&other.real, run)?
            .subtract(&self.imaginary.multiply(&other.imaginary, run)?, run)?;
        let imaginary = self
            .real
            .multiply(&other.imaginary, run)?
            .add(&self.imaginary.multiply(&other.real, run)?, run)?;
        Ok(Gaussian { real, imaginary })
    }

    /// `self / other`; the caller excludes a zero `other`.
    pub fn divide(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, ArithmeticError> {
        if self.is_real() && other.is_real() {
            return Ok(Gaussian::real(self.real.divide(&other.real, run)?));
        }
        self.multiply(&other.reciprocal(run)?, run)
    }

    /// `1 / self`; the caller excludes zero.
    pub fn reciprocal(&self, run: &Run) -> Result<Gaussian, ArithmeticError> {
        let norm = self
            .real
            .multiply(&self.real, run)?
            .add(&self.imaginary.multiply(&self.imaginary, run)?, run)?;
        Ok(Gaussian {
            real: self.real.divide(&norm, run)?,
            imaginary: self.imaginary.negate().divide(&norm, run)?,
        })
    }

    /// `self^n`, for a nonnegative integer. The public power routines
    /// bound `n` before calling this loop.
    fn natural_power(&self, n: u64, run: &Run) -> Result<Gaussian, ArithmeticError> {
        let mut remaining = n;
        let mut result = Gaussian::ONE;
        while remaining != 0 {
            result = result.multiply(self, run)?;
            remaining -= 1;
        }
        Ok(result)
    }

    /// An integer power. A negative exponent requires a nonzero base.
    #[allow(clippy::manual_range_contains)] // Keep range traits out of extraction.
    pub fn integer_power(&self, exponent: i64, run: &Run) -> Result<PowerResult, ArithmeticError> {
        if exponent == 0 {
            return Ok(PowerResult::Value(Gaussian::ONE));
        }
        if self.is_zero() {
            return Ok(if exponent > 0 {
                PowerResult::Value(Gaussian::ZERO)
            } else {
                PowerResult::Undefined
            });
        }
        if exponent < -LARGEST_EXPONENT || exponent > LARGEST_EXPONENT {
            return Ok(PowerResult::NotExact);
        }
        let value = if exponent < 0 {
            self.reciprocal(run)?
                .natural_power((-exponent) as u64, run)?
        } else {
            self.natural_power(exponent as u64, run)?
        };
        Ok(PowerResult::Value(value))
    }

    /// The principal `self^(numerator/degree)`. A native root search may
    /// supply any candidate. Only a positive candidate whose `degree`-th
    /// power is exactly `|self|` can supply a result. Negative real bases
    /// use the positive imaginary square root, never a signed odd root.
    pub fn power_with_root(
        &self,
        numerator: i64,
        degree: i64,
        candidate: Option<Rational>,
        run: &Run,
    ) -> Result<PowerResult, ArithmeticError> {
        if degree <= 0 {
            return Ok(PowerResult::NotExact);
        }
        if degree == 1 {
            return self.integer_power(numerator, run);
        }
        if numerator == 0 {
            return self.integer_power(numerator, run);
        }
        if self.is_zero() {
            return Ok(if numerator > 0 {
                PowerResult::Value(Gaussian::ZERO)
            } else {
                PowerResult::Undefined
            });
        }
        if !self.is_real() || degree > LARGEST_EXPONENT {
            return Ok(PowerResult::NotExact);
        }
        self.real_power(numerator, degree, candidate, run)
    }

    fn real_power(
        &self,
        numerator: i64,
        degree: i64,
        candidate: Option<Rational>,
        run: &Run,
    ) -> Result<PowerResult, ArithmeticError> {
        let negative = self.real.numerator().is_negative();
        if negative && degree != 2 {
            return Ok(PowerResult::NotExact);
        }
        let Some(root) = candidate else {
            return Ok(PowerResult::NotExact);
        };
        if !self.valid_root(degree, &root, run)? {
            return Ok(PowerResult::NotExact);
        }
        let root = if negative {
            Gaussian {
                real: Rational::ZERO,
                imaginary: root,
            }
        } else {
            Gaussian::real(root)
        };
        root.integer_power(numerator, run)
    }

    fn valid_root(&self, degree: i64, root: &Rational, run: &Run) -> Result<bool, ArithmeticError> {
        if root.is_zero() || root.numerator().is_negative() {
            return Ok(false);
        }
        let raised = Gaussian::real(root.clone()).natural_power(degree as u64, run)?;
        Ok(raised.real == self.real.abs())
    }
}
