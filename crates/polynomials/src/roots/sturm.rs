//! Signs at rational points and Sturm sequences: the independent count of
//! real roots in an interval, and the Cauchy index used on rectangle edges.

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::Run;

use crate::{IntegerPolynomial, PolynomialError};

/// An end of a real interval: a rational point or an infinity.
#[derive(Clone, Copy, Debug)]
pub(super) enum End<'a> {
    NegativeInfinity,
    Point(&'a Rational),
    PositiveInfinity,
}

impl IntegerPolynomial {
    /// The sign (-1, 0, or 1) of the value at `point`, exactly.
    pub fn sign_at(&self, point: &Rational, run: &Run) -> Result<i32, PolynomialError> {
        Ok(homogeneous_value(self.coefficients(), point, run)?.signum())
    }

    /// The number of distinct real roots in the open interval `(lower,
    /// upper)` (`None` is an infinity), by Sturm's theorem; `None` when an
    /// endpoint is itself a root. Constants (zero included) count none.
    pub fn real_root_count(
        &self,
        lower: Option<&Rational>,
        upper: Option<&Rational>,
        run: &Run,
    ) -> Result<Option<usize>, PolynomialError> {
        if self.degree().unwrap_or(0) == 0 {
            return Ok(Some(0));
        }
        for end in [lower, upper].into_iter().flatten() {
            if self.sign_at(end, run)? == 0 {
                return Ok(None);
            }
        }
        let chain = sturm_chain(self, &self.derivative(run)?, run)?;
        let low = lower.map_or(End::NegativeInfinity, End::Point);
        let high = upper.map_or(End::PositiveInfinity, End::Point);
        let below = variations_at(&chain, low, run)?;
        let above = variations_at(&chain, high, run)?;
        Ok(Some(below.saturating_sub(above)))
    }
}

/// `Σ c_i a^i b^(n-i)` for the point `a / b`: the value times `b^n > 0`,
/// so it has the value's sign.
pub(super) fn homogeneous_value(
    coefficients: &[Integer],
    point: &Rational,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let Some((leading, rest)) = coefficients.split_last() else {
        return Ok(Integer::ZERO);
    };
    let numerator = point.numerator();
    let denominator = point.denominator();
    let mut value = leading.clone();
    let mut denominator_power = Integer::ONE;
    let mut index = rest.len();
    while index > 0 {
        index -= 1;
        run.check()?;
        denominator_power = denominator_power.multiply(denominator, run)?;
        value = value
            .multiply(numerator, run)?
            .add(&rest[index].multiply(&denominator_power, run)?);
    }
    Ok(value)
}

/// The sign at an end of an interval.
pub(super) fn sign_at_end(
    polynomial: &IntegerPolynomial,
    end: End<'_>,
    run: &Run,
) -> Result<i32, PolynomialError> {
    let leading = polynomial.leading_coefficient().signum();
    Ok(match end {
        End::PositiveInfinity => leading,
        End::NegativeInfinity => {
            if polynomial.degree().unwrap_or(0) % 2 == 1 {
                -leading
            } else {
                leading
            }
        }
        End::Point(point) => polynomial.sign_at(point, run)?,
    })
}

/// The Sturm sequence of `(first, second)`: `s0 = first`, `s1 = second`,
/// `s(i+1) = -rem(s(i-1), s(i))` up to positive factors, until the
/// remainder vanishes. Its last element is the gcd up to a factor.
pub(super) fn sturm_chain(
    first: &IntegerPolynomial,
    second: &IntegerPolynomial,
    run: &Run,
) -> Result<Vec<IntegerPolynomial>, PolynomialError> {
    let mut chain = vec![first.clone()];
    if second.is_zero() {
        return Ok(chain);
    }
    chain.push(second.clone());
    loop {
        run.check()?;
        let count = chain.len();
        let (previous, current) = (&chain[count - 2], &chain[count - 1]);
        let (_, remainder) = previous.pseudo_divide(current, run)?;
        if remainder.is_zero() {
            return Ok(chain);
        }
        // pseudo_divide multiplies by lc^e; a negative factor flips the sign.
        let degrees = (previous.degree(), current.degree());
        let exponent = match degrees {
            (Some(high), Some(low)) if high >= low => high - low + 1,
            _ => 0,
        };
        let negative_factor = current.leading_coefficient().is_negative() && exponent % 2 == 1;
        let next = if negative_factor {
            remainder
        } else {
            remainder.negate()
        };
        // The content is positive, so the sign survives.
        chain.push(next.primitive_part(run)?);
    }
}

/// Sign changes along the chain at an end, skipping zeros.
pub(super) fn variations_at(
    chain: &[IntegerPolynomial],
    end: End<'_>,
    run: &Run,
) -> Result<usize, PolynomialError> {
    let mut count = 0;
    let mut previous = 0;
    for polynomial in chain {
        let sign = sign_at_end(polynomial, end, run)?;
        if sign != 0 {
            if previous != 0 && sign != previous {
                count += 1;
            }
            previous = sign;
        }
    }
    Ok(count)
}
