//! Exact complex rationals `a + b i`, the values the exact checkers evaluate
//! in. Written independently of the construction rules' arithmetic, so a
//! bug has to exist in both to slip through.

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::Run;
use cedar_kernel::Error;

/// Exponents beyond this, and roots of values beyond `i64`, are not
/// evaluated: the point is skipped instead.
const LARGEST_EXPONENT: i64 = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Gaussian {
    pub(crate) real: Rational,
    pub(crate) imaginary: Rational,
}

/// What exponentiation gives.
pub(crate) enum PowerResult {
    Value(Gaussian),
    /// Not a defined value (a nonpositive power of zero).
    Undefined,
    /// Defined, but not a complex rational, or too large to compute.
    NotExact,
}

fn zero() -> Rational {
    Rational::from_integer(Integer::ZERO)
}

impl Gaussian {
    pub(crate) const ZERO: Gaussian = Gaussian {
        real: Rational::ZERO,
        imaginary: Rational::ZERO,
    };
    pub(crate) const ONE: Gaussian = Gaussian {
        real: Rational::ONE,
        imaginary: Rational::ZERO,
    };
    /// The imaginary unit `i`.
    pub(crate) const UNIT: Gaussian = Gaussian {
        real: Rational::ZERO,
        imaginary: Rational::ONE,
    };

    pub(crate) fn real(value: Rational) -> Gaussian {
        Gaussian {
            real: value,
            imaginary: zero(),
        }
    }

    pub(crate) fn from_i64(value: i64) -> Gaussian {
        Gaussian::real(Rational::from_integer(Integer::from_i64(value)))
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.real.is_zero() && self.imaginary.is_zero()
    }

    pub(crate) fn is_real(&self) -> bool {
        self.imaginary.is_zero()
    }

    pub(crate) fn add(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, Error> {
        if self.is_real() && other.is_real() {
            return Ok(Gaussian::real(self.real.add(&other.real, run)?));
        }
        Ok(Gaussian {
            real: self.real.add(&other.real, run)?,
            imaginary: self.imaginary.add(&other.imaginary, run)?,
        })
    }

    pub(crate) fn negate(&self) -> Gaussian {
        Gaussian {
            real: self.real.negate(),
            imaginary: self.imaginary.negate(),
        }
    }

    pub(crate) fn subtract(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, Error> {
        self.add(&other.negate(), run)
    }

    pub(crate) fn multiply(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, Error> {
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
    pub(crate) fn divide(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, Error> {
        if self.is_real() && other.is_real() {
            return Ok(Gaussian::real(self.real.divide(&other.real, run)?));
        }
        self.multiply(&other.reciprocal(run)?, run)
    }

    /// `1 / self`; the caller excludes zero.
    pub(crate) fn reciprocal(&self, run: &Run) -> Result<Gaussian, Error> {
        let norm = self
            .real
            .multiply(&self.real, run)?
            .add(&self.imaginary.multiply(&self.imaginary, run)?, run)?;
        Ok(Gaussian {
            real: self.real.divide(&norm, run)?,
            imaginary: self.imaginary.negate().divide(&norm, run)?,
        })
    }

    fn integer_power(&self, exponent: i64, run: &Run) -> Result<PowerResult, Error> {
        if exponent == 0 {
            return Ok(PowerResult::Value(Gaussian::from_i64(1)));
        }
        if self.is_zero() {
            return Ok(if exponent > 0 {
                PowerResult::Value(self.clone())
            } else {
                PowerResult::Undefined
            });
        }
        if exponent.unsigned_abs() > LARGEST_EXPONENT as u64 {
            return Ok(PowerResult::NotExact);
        }
        let base = if exponent < 0 {
            self.reciprocal(run)?
        } else {
            self.clone()
        };
        let mut result = Gaussian::from_i64(1);
        for _ in 0..exponent.unsigned_abs() {
            result = result.multiply(&base, run)?;
        }
        Ok(PowerResult::Value(result))
    }

    /// The principal power `self^exponent` (Mathlib's `cpow`, argument in
    /// `(-π, π]`), where it is a complex rational; `0^0 = 1`.
    pub(crate) fn power(&self, exponent: &Gaussian, run: &Run) -> Result<PowerResult, Error> {
        if !exponent.is_real() {
            return Ok(if self.is_zero() && exponent.real.signum() <= 0 {
                PowerResult::Undefined
            } else if self.is_zero() {
                PowerResult::Value(self.clone())
            } else {
                PowerResult::NotExact
            });
        }
        let exponent = &exponent.real;
        let Some(numerator) = exponent.numerator().to_i64() else {
            return Ok(PowerResult::NotExact);
        };
        if exponent.is_integer() {
            return self.integer_power(numerator, run);
        }
        if self.is_zero() {
            return Ok(if numerator > 0 {
                PowerResult::Value(self.clone())
            } else {
                PowerResult::Undefined
            });
        }
        let Some(degree) = exponent.denominator().to_i64() else {
            return Ok(PowerResult::NotExact);
        };
        if !self.is_real() || degree > LARGEST_EXPONENT {
            return Ok(PowerResult::NotExact);
        }
        // x^(p/q) = (x^(1/q))^p for the principal branch of a real x.
        let magnitude = self.real.abs();
        let Some(root) = rational_root(&magnitude, degree as u32, run)? else {
            return Ok(PowerResult::NotExact);
        };
        let root = if self.real.signum() > 0 {
            Gaussian::real(root)
        } else if degree == 2 {
            // The principal square root of a negative real is i sqrt(|x|).
            Gaussian {
                real: zero(),
                imaginary: root,
            }
        } else {
            // exp(iπ/q) is not a complex rational for q > 2.
            return Ok(PowerResult::NotExact);
        };
        root.integer_power(numerator, run)
    }
}

/// The positive `degree`-th root of a positive rational, if it is rational.
fn rational_root(value: &Rational, degree: u32, run: &Run) -> Result<Option<Rational>, Error> {
    let (Some(numerator), Some(denominator)) = (
        integer_root(value.numerator(), degree),
        integer_root(value.denominator(), degree),
    ) else {
        return Ok(None);
    };
    Ok(Some(Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        run,
    )?))
}

/// The exact positive integer root of a value that fits in `i64`.
fn integer_root(value: &Integer, degree: u32) -> Option<i64> {
    let value = value.to_i64()?;
    if value < 0 {
        return None;
    }
    let (mut low, mut high) = (0i64, 1i64 << (64 / degree.max(1)).min(62));
    while low < high {
        let middle = low + (high - low + 1) / 2;
        match (middle as i128).checked_pow(degree) {
            Some(power) if power <= value as i128 => low = middle,
            _ => high = middle - 1,
        }
    }
    ((low as i128).checked_pow(degree)? == value as i128).then_some(low)
}
