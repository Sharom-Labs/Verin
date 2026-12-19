//! Complex boxes: a real ball and an imaginary ball, every `a + b i` with
//! `a` in one and `b` in the other. The checker's guaranteed values where
//! exact evaluation stops (transcendental functions, irrational powers).
//!
//! Every operation returns a box holding every result of the operation on
//! points of its input boxes. A box too wide to decide a result raises
//! `PrecisionNotReached`; an exact zero divisor raises `Undefined`.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rational};
use verin_execution::Run;
use verin_kernel::Error;

use super::gaussian::Gaussian;

/// Integer powers of boxes beyond this are not evaluated.
const LARGEST_EXPONENT: i64 = 1 << 16;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ComplexBox {
    pub(crate) real: Ball,
    pub(crate) imaginary: Ball,
}

fn zero() -> Ball {
    Ball::from_dyadic(Dyadic::ZERO)
}

fn is_exact_zero(ball: &Ball) -> bool {
    ball.is_exact() && ball.midpoint().is_zero()
}

/// A reduced rational with a power-of-two denominator is already a
/// dyadic. Avoid division altogether when its mantissa fits the request.
fn rational_ball(value: &Rational, precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
    if let Some(denominator) = value.denominator().to_i64()
        && (denominator as u64).is_power_of_two()
        && value.numerator().bit_length() <= precision
    {
        let exponent = -i64::from(denominator.trailing_zeros());
        return Ok(Ball::from_dyadic(Dyadic::from_parts(
            value.numerator().clone(),
            exponent,
        )?));
    }
    Ball::from_rational(value, precision, run)
}

impl ComplexBox {
    pub(crate) fn real(real: Ball) -> ComplexBox {
        ComplexBox {
            real,
            imaginary: zero(),
        }
    }

    pub(crate) fn one() -> ComplexBox {
        ComplexBox::real(Ball::from_dyadic(Dyadic::ONE))
    }

    /// The exact value, rounded to `precision` bits with its rounding error
    /// as the radius.
    pub(crate) fn exact(value: &Gaussian, precision: u64, run: &Run) -> Result<ComplexBox, Error> {
        Ok(ComplexBox {
            real: rational_ball(&value.real, precision, run)?,
            imaginary: rational_ball(&value.imaginary, precision, run)?,
        })
    }

    /// Real for certain: the imaginary part is the exact zero.
    pub(crate) fn is_real(&self) -> bool {
        is_exact_zero(&self.imaginary)
    }

    /// Exactly the single point zero.
    pub(crate) fn is_zero(&self) -> bool {
        is_exact_zero(&self.real) && is_exact_zero(&self.imaginary)
    }

    pub(crate) fn contains_zero(&self) -> bool {
        self.real.contains_zero() && self.imaginary.contains_zero()
    }

    pub(crate) fn add(&self, other: &ComplexBox, precision: u64) -> Result<ComplexBox, Error> {
        Ok(ComplexBox {
            real: self.real.add(&other.real, precision)?,
            imaginary: self.imaginary.add(&other.imaginary, precision)?,
        })
    }

    pub(crate) fn subtract(&self, other: &ComplexBox, precision: u64) -> Result<ComplexBox, Error> {
        Ok(ComplexBox {
            real: self.real.subtract(&other.real, precision)?,
            imaginary: self.imaginary.subtract(&other.imaginary, precision)?,
        })
    }

    /// Short multiplication by an exact signed power of two. Both
    /// components scale by the same change of binary grid, and the radii
    /// use the absolute multiplier even when it reverses the endpoints.
    pub(crate) fn scale_binary(&self, scale: &Gaussian) -> Option<ComplexBox> {
        if !scale.is_real() {
            return None;
        }
        let numerator = scale.real.numerator().to_i64()?;
        let denominator = scale.real.denominator().to_i64()? as u64;
        if !numerator.unsigned_abs().is_power_of_two() || !denominator.is_power_of_two() {
            return None;
        }
        let shift = i64::from(numerator.trailing_zeros()) - i64::from(denominator.trailing_zeros());
        let dyadic = |value: &Dyadic, negative| {
            let mantissa = value.mantissa().to_i64()?;
            let mantissa = if negative {
                mantissa.checked_neg()?
            } else {
                mantissa
            };
            let exponent = value.exponent().checked_add(shift)?;
            Dyadic::from_parts(Integer::from_i64(mantissa), exponent).ok()
        };
        let ball = |value: &Ball| {
            Ball::new(
                dyadic(value.midpoint(), numerator < 0)?,
                &dyadic(value.radius(), false)?,
            )
            .ok()
        };
        Some(if self.is_real() {
            ComplexBox::real(ball(&self.real)?)
        } else {
            ComplexBox {
                real: ball(&self.real)?,
                imaginary: ball(&self.imaginary)?,
            }
        })
    }

    /// `(a + bi)(c + di) = (ac - bd) + (ad + bc) i`.
    pub(crate) fn multiply(
        &self,
        other: &ComplexBox,
        precision: u64,
        run: &Run,
    ) -> Result<ComplexBox, Error> {
        if self.is_real() && other.is_real() {
            return Ok(ComplexBox::real(self.real.multiply(
                &other.real,
                precision,
                run,
            )?));
        }
        let (a, b, c, d) = (&self.real, &self.imaginary, &other.real, &other.imaginary);
        let real = a
            .multiply(c, precision, run)?
            .subtract(&b.multiply(d, precision, run)?, precision)?;
        let imaginary = a
            .multiply(d, precision, run)?
            .add(&b.multiply(c, precision, run)?, precision)?;
        Ok(ComplexBox { real, imaginary })
    }

    /// `1 / (a + bi) = (a - bi) / (a² + b²)`. The exact zero is
    /// `Undefined`; a box merely containing zero is `PrecisionNotReached`.
    fn reciprocal(&self, precision: u64, run: &Run) -> Result<ComplexBox, Error> {
        if self.is_zero() {
            return Err(Error::from(ArithmeticError::DivisionByZero));
        }
        if self.contains_zero() {
            return Err(Error::from(ArithmeticError::NotDetermined));
        }
        let one = Ball::from_dyadic(Dyadic::ONE);
        if self.is_real() {
            return Ok(ComplexBox::real(one.divide(&self.real, precision, run)?));
        }
        let (a, b) = (&self.real, &self.imaginary);
        let norm = a
            .multiply(a, precision, run)?
            .add(&b.multiply(b, precision, run)?, precision)?;
        Ok(ComplexBox {
            real: a.divide(&norm, precision, run)?,
            imaginary: b.negate().divide(&norm, precision, run)?,
        })
    }

    /// `self^exponent` with `x^0 = 1`; `None` for exponents too large to
    /// evaluate.
    pub(crate) fn integer_power(
        &self,
        exponent: i64,
        precision: u64,
        run: &Run,
    ) -> Result<Option<ComplexBox>, Error> {
        if exponent == 0 {
            return Ok(Some(ComplexBox::one()));
        }
        if exponent.unsigned_abs() > LARGEST_EXPONENT as u64 {
            return Ok(None);
        }
        let base = if exponent < 0 {
            self.reciprocal(precision, run)?
        } else {
            self.clone()
        };
        if base.is_real() {
            let power = base
                .real
                .power(exponent.unsigned_abs() as i64, precision, run)?;
            return Ok(Some(ComplexBox::real(power)));
        }
        let mut result = ComplexBox::one();
        let mut square = base;
        let mut remaining = exponent.unsigned_abs();
        while remaining > 0 {
            run.check()?;
            if remaining & 1 == 1 {
                result = result.multiply(&square, precision, run)?;
            }
            remaining >>= 1;
            if remaining > 0 {
                square = square.multiply(&square, precision, run)?;
            }
        }
        Ok(Some(result))
    }
}
