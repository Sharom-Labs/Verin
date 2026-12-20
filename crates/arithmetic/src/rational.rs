//! Exact rational numbers.

use std::cmp::Ordering;
use std::fmt;

use verin_execution::{Interrupt, Run};

use crate::{ArithmeticError, Integer};

/// A rational number in lowest terms with a positive denominator.
///
/// Because the form is unique, derived equality and hashing are value
/// equality and hashing.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    numerator: Integer,
    denominator: Integer,
}

impl Rational {
    pub const ZERO: Rational = Rational {
        numerator: Integer::ZERO,
        denominator: Integer::ONE,
    };
    pub const ONE: Rational = Rational {
        numerator: Integer::ONE,
        denominator: Integer::ONE,
    };

    pub fn from_integer(value: Integer) -> Rational {
        Rational {
            numerator: value,
            denominator: Integer::ONE,
        }
    }

    /// `numerator / denominator`, reduced to lowest terms with a positive
    /// denominator.
    pub fn new(
        numerator: Integer,
        denominator: Integer,
        run: &Run,
    ) -> Result<Rational, ArithmeticError> {
        if denominator.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        Ok(reduce(numerator, denominator, run)?)
    }

    /// Reduces machine-sized parts before constructing any big integers.
    /// A nonzero denominator may have either sign.
    pub fn from_i128_ratio(
        numerator: i128,
        denominator: i128,
    ) -> Result<Rational, ArithmeticError> {
        if denominator == 0 {
            return Err(ArithmeticError::DivisionByZero);
        }
        if numerator == 0 {
            return Ok(Rational::ZERO);
        }
        let common =
            crate::integer::binary_gcd(numerator.unsigned_abs(), denominator.unsigned_abs());
        let top = numerator.unsigned_abs() / common;
        let bottom = denominator.unsigned_abs() / common;
        let numerator_negative = (numerator < 0) != (denominator < 0);
        let integer = |negative: bool, value: u128| {
            if let Ok(signed) = i128::try_from(value) {
                Integer::from_i128(if negative { -signed } else { signed })
            } else {
                Integer::from_sign_magnitude(negative, crate::magnitude::from_u128(value))
            }
        };
        Ok(Rational {
            numerator: integer(numerator_negative, top),
            denominator: integer(false, bottom),
        })
    }

    /// Builds a rational from parts already in lowest terms with a positive
    /// denominator.
    pub(crate) fn from_reduced_parts(numerator: Integer, denominator: Integer) -> Rational {
        Rational {
            numerator,
            denominator,
        }
    }

    pub fn numerator(&self) -> &Integer {
        &self.numerator
    }

    /// Always positive.
    pub fn denominator(&self) -> &Integer {
        &self.denominator
    }

    pub fn is_integer(&self) -> bool {
        self.denominator == Integer::ONE
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    /// -1, 0, or 1.
    pub fn signum(&self) -> i32 {
        self.numerator.signum()
    }

    pub fn add(&self, other: &Rational, run: &Run) -> Result<Rational, Interrupt> {
        if self.is_integer() && other.is_integer() {
            return Ok(Rational::from_integer(self.numerator.add(&other.numerator)));
        }
        // Henrici's method: with g = gcd(b, d), a/b + c/d is
        // (a (d/g) + c (b/g)) / (b/g * d), and only g can share a factor with
        // that numerator.
        let common = self.denominator.gcd(&other.denominator, run)?;
        if common == Integer::ONE {
            let numerator = self
                .numerator
                .multiply(&other.denominator, run)?
                .add(&other.numerator.multiply(&self.denominator, run)?);
            let denominator = self.denominator.multiply(&other.denominator, run)?;
            return Ok(Rational {
                numerator,
                denominator,
            });
        }
        let self_cofactor = self.denominator.divide_exact(&common, run)?;
        let other_cofactor = other.denominator.divide_exact(&common, run)?;
        let sum = self
            .numerator
            .multiply(&other_cofactor, run)?
            .add(&other.numerator.multiply(&self_cofactor, run)?);
        if sum.is_zero() {
            return Ok(Rational::ZERO);
        }
        let shared = sum.gcd(&common, run)?;
        let numerator = sum.divide_exact(&shared, run)?;
        let denominator =
            self_cofactor.multiply(&other.denominator.divide_exact(&shared, run)?, run)?;
        Ok(Rational {
            numerator,
            denominator,
        })
    }

    pub fn subtract(&self, other: &Rational, run: &Run) -> Result<Rational, Interrupt> {
        self.add(&other.negate(), run)
    }

    pub fn multiply(&self, other: &Rational, run: &Run) -> Result<Rational, Interrupt> {
        if self.is_zero() || other.is_zero() {
            return Ok(Rational::ZERO);
        }
        if self.is_integer() && other.is_integer() {
            return Ok(Rational::from_integer(
                self.numerator.multiply(&other.numerator, run)?,
            ));
        }
        // Cancel across before multiplying: (a/b)(c/d) with g1 = gcd(a, d)
        // and g2 = gcd(c, b) is already in lowest terms.
        let first_common = self.numerator.gcd(&other.denominator, run)?;
        let second_common = other.numerator.gcd(&self.denominator, run)?;
        let numerator = self
            .numerator
            .divide_exact(&first_common, run)?
            .multiply(&other.numerator.divide_exact(&second_common, run)?, run)?;
        let denominator = self
            .denominator
            .divide_exact(&second_common, run)?
            .multiply(&other.denominator.divide_exact(&first_common, run)?, run)?;
        Ok(Rational {
            numerator,
            denominator,
        })
    }

    pub fn divide(&self, other: &Rational, run: &Run) -> Result<Rational, ArithmeticError> {
        let reciprocal = other.reciprocal()?;
        Ok(self.multiply(&reciprocal, run)?)
    }

    pub fn negate(&self) -> Rational {
        Rational {
            numerator: self.numerator.negate(),
            denominator: self.denominator.clone(),
        }
    }

    pub fn abs(&self) -> Rational {
        Rational {
            numerator: self.numerator.abs(),
            denominator: self.denominator.clone(),
        }
    }

    /// `1 / self`. Needs no reduction, so it cannot be interrupted.
    pub fn reciprocal(&self) -> Result<Rational, ArithmeticError> {
        if self.numerator.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        if self.numerator.is_negative() {
            return Ok(Rational {
                numerator: self.denominator.negate(),
                denominator: self.numerator.negate(),
            });
        }
        Ok(Rational {
            numerator: self.denominator.clone(),
            denominator: self.numerator.clone(),
        })
    }

    /// Integer powers, including negative ones; `0^0` is 1 and a negative
    /// power of zero is a division by zero.
    pub fn power(&self, exponent: i64, run: &Run) -> Result<Rational, ArithmeticError> {
        let base = if exponent < 0 {
            self.reciprocal()?
        } else {
            self.clone()
        };
        let magnitude = if exponent >= 0 {
            exponent as u64
        } else {
            (-(exponent as i128)) as u64
        };
        // Powers of coprime values stay coprime: no reduction needed.
        Ok(Rational {
            numerator: base.numerator.power_checked(magnitude, run)?,
            denominator: base.denominator.power_checked(magnitude, run)?,
        })
    }
}

/// Divides out the gcd and moves the sign to the numerator; requires a
/// nonzero denominator.
fn reduce(numerator: Integer, denominator: Integer, run: &Run) -> Result<Rational, Interrupt> {
    let (numerator, denominator) = if denominator.is_negative() {
        (numerator.negate(), denominator.negate())
    } else {
        (numerator, denominator)
    };
    let common = numerator.gcd(&denominator, run)?;
    if common == Integer::ONE {
        return Ok(Rational {
            numerator,
            denominator,
        });
    }
    Ok(Rational {
        numerator: numerator.divide_exact(&common, run)?,
        denominator: denominator.divide_exact(&common, run)?,
    })
}

impl Ord for Rational {
    fn cmp(&self, other: &Rational) -> Ordering {
        let self_sign = self.numerator.signum();
        let other_sign = other.numerator.signum();
        if self_sign != other_sign {
            return self_sign.cmp(&other_sign);
        }
        if self.denominator == other.denominator {
            return self.numerator.cmp(&other.numerator);
        }
        // Denominators are positive, so cross-multiplying keeps the order.
        // `Ord` has no run to check, so these products are not cancellable.
        let left = self.numerator.multiply_checked(&other.denominator, None);
        let right = other.numerator.multiply_checked(&self.denominator, None);
        match (left, right) {
            (Ok(left), Ok(right)) => left.cmp(&right),
            // Without a run there is nothing to interrupt.
            _ => Ordering::Equal,
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Rational) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_integer() {
            write!(f, "{}", self.numerator)
        } else {
            write!(f, "{}/{}", self.numerator, self.denominator)
        }
    }
}
