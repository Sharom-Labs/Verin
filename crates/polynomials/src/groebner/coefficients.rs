//! The coefficient rings the Gröbner basis code runs over: the rationals
//! (a field), integers modulo a prime (a field), and the integers used
//! fraction-free for bases over the rationals.

use verin_arithmetic::{ExactDivisor, Integer, Rational};
use verin_execution::Run;
use verin_number_theory::Modulus;

use super::work::of_rational_product;
use crate::PolynomialError;

/// What the algorithms need from coefficients.
///
/// A reduction step replaces `p` by `s p - t m g` with `s lc(p) = t lc(g)`
/// ([`elimination`](Coefficients::elimination)); over a field `s` is one,
/// fraction-free over the integers it is `lc(g) / gcd`.
pub(crate) trait Coefficients {
    type Value: Clone + PartialEq + std::fmt::Debug;

    /// Whether the ring is a field, so cofactors can be tracked exactly.
    const FIELD: bool;

    fn run(&self) -> &Run;

    fn is_zero(&self, value: &Self::Value) -> bool;

    fn one(&self) -> Self::Value;

    /// Bit width of an integer leading coefficient before cancellation.
    fn leading_weight(&self, _: &Self::Value) -> u64 {
        0
    }

    /// The work for a term in the multiple of a row by `factor` over a field,
    /// beyond that of a residue. The other factor is taken to be as long.
    fn work_per_product(&self, _factor: &Self::Value) -> u64 {
        0
    }

    /// `(s, t)` with `s * a = t * b` (`s = None` for one), `b` nonzero.
    fn elimination(
        &self,
        a: &Self::Value,
        b: &Self::Value,
    ) -> Result<(Option<Self::Value>, Self::Value), PolynomialError>;

    /// `s * x` (`s = None` for one).
    fn scale(
        &self,
        s: Option<&Self::Value>,
        x: &Self::Value,
    ) -> Result<Self::Value, PolynomialError>;

    /// Scale a coefficient whose storage is no longer needed on the left.
    fn scale_owned(
        &self,
        s: Option<&Self::Value>,
        x: &mut Self::Value,
    ) -> Result<Self::Value, PolynomialError> {
        self.scale(s, x)
    }

    fn negate(&self, value: &Self::Value) -> Self::Value;

    /// `s * x + t * y`.
    fn scaled_sum(
        &self,
        s: Option<&Self::Value>,
        x: &Self::Value,
        t: &Self::Value,
        y: &Self::Value,
    ) -> Result<Self::Value, PolynomialError>;

    /// Combine a left coefficient whose storage is no longer needed.
    fn scaled_sum_owned(
        &self,
        s: Option<&Self::Value>,
        x: &mut Self::Value,
        t: &Self::Value,
        y: &Self::Value,
    ) -> Result<Self::Value, PolynomialError> {
        self.scaled_sum(s, x, t, y)
    }

    /// The factor that normalizes a polynomial with these coefficients
    /// (leading first): the inverse of the leading coefficient over a
    /// field; over the integers `None`, see [`divisor`](Self::divisor).
    fn normalizer(
        &self,
        coefficients: &[Self::Value],
    ) -> Result<Option<Self::Value>, PolynomialError>;

    /// Over the integers, the signed content to divide by (leading
    /// coefficient made positive); `None` when it is one.
    fn divisor(&self, coefficients: &[Self::Value])
    -> Result<Option<Self::Value>, PolynomialError>;

    /// `x / d` for a `d` dividing `x` exactly.
    fn divide_exact(
        &self,
        x: &Self::Value,
        d: &Self::Value,
    ) -> Result<Self::Value, PolynomialError>;

    fn divide_contents(
        &self,
        coefficients: &mut [Self::Value],
        d: &Self::Value,
    ) -> Result<(), PolynomialError> {
        for coefficient in coefficients {
            *coefficient = self.divide_exact(coefficient, d)?;
        }
        Ok(())
    }
}

/// The rationals.
pub(crate) struct Rationals<'r> {
    pub run: &'r Run,
}

impl Coefficients for Rationals<'_> {
    type Value = Rational;
    const FIELD: bool = true;

    fn run(&self) -> &Run {
        self.run
    }

    fn is_zero(&self, value: &Rational) -> bool {
        value.is_zero()
    }

    fn one(&self) -> Rational {
        Rational::ONE
    }

    fn work_per_product(&self, factor: &Rational) -> u64 {
        of_rational_product(factor)
    }

    fn elimination(
        &self,
        a: &Rational,
        b: &Rational,
    ) -> Result<(Option<Rational>, Rational), PolynomialError> {
        Ok((None, a.divide(b, self.run)?))
    }

    fn scale(&self, s: Option<&Rational>, x: &Rational) -> Result<Rational, PolynomialError> {
        Ok(match s {
            None => x.clone(),
            Some(s) => s.multiply(x, self.run)?,
        })
    }

    fn negate(&self, value: &Rational) -> Rational {
        value.negate()
    }

    fn scaled_sum(
        &self,
        s: Option<&Rational>,
        x: &Rational,
        t: &Rational,
        y: &Rational,
    ) -> Result<Rational, PolynomialError> {
        let right = t.multiply(y, self.run)?;
        Ok(match s {
            None => x.add(&right, self.run)?,
            Some(s) => s.multiply(x, self.run)?.add(&right, self.run)?,
        })
    }

    fn normalizer(&self, coefficients: &[Rational]) -> Result<Option<Rational>, PolynomialError> {
        match coefficients.first() {
            Some(leading) if *leading != Rational::ONE => Ok(Some(leading.reciprocal()?)),
            _ => Ok(None),
        }
    }

    fn divisor(&self, _: &[Rational]) -> Result<Option<Rational>, PolynomialError> {
        Ok(None)
    }

    fn divide_exact(&self, x: &Rational, d: &Rational) -> Result<Rational, PolynomialError> {
        Ok(x.divide(d, self.run)?)
    }
}

/// The integers modulo a prime, residues in `0..p`.
pub(crate) struct Residues<'r> {
    pub modulus: Modulus,
    pub run: &'r Run,
}

impl Coefficients for Residues<'_> {
    type Value = u64;
    const FIELD: bool = true;

    fn run(&self) -> &Run {
        self.run
    }

    fn is_zero(&self, value: &u64) -> bool {
        *value == 0
    }

    fn one(&self) -> u64 {
        1
    }

    fn elimination(&self, a: &u64, b: &u64) -> Result<(Option<u64>, u64), PolynomialError> {
        let inverse = self
            .modulus
            .inverse(*b)
            .ok_or(PolynomialError::NotInvertible)?;
        Ok((None, self.modulus.multiply(*a, inverse)))
    }

    fn scale(&self, s: Option<&u64>, x: &u64) -> Result<u64, PolynomialError> {
        Ok(match s {
            None => *x,
            Some(s) => self.modulus.multiply(*s, *x),
        })
    }

    fn negate(&self, value: &u64) -> u64 {
        self.modulus.negate(*value)
    }

    fn scaled_sum(
        &self,
        s: Option<&u64>,
        x: &u64,
        t: &u64,
        y: &u64,
    ) -> Result<u64, PolynomialError> {
        let left = self.scale(s, x)?;
        Ok(self.modulus.add(left, self.modulus.multiply(*t, *y)))
    }

    fn normalizer(&self, coefficients: &[u64]) -> Result<Option<u64>, PolynomialError> {
        match coefficients.first() {
            Some(&leading) if leading != 1 => Ok(Some(
                self.modulus
                    .inverse(leading)
                    .ok_or(PolynomialError::NotInvertible)?,
            )),
            _ => Ok(None),
        }
    }

    fn divisor(&self, _: &[u64]) -> Result<Option<u64>, PolynomialError> {
        Ok(None)
    }

    fn divide_exact(&self, x: &u64, d: &u64) -> Result<u64, PolynomialError> {
        let inverse = self
            .modulus
            .inverse(*d)
            .ok_or(PolynomialError::NotInvertible)?;
        Ok(self.modulus.multiply(*x, inverse))
    }
}

/// The integers, used fraction-free: a basis over the rationals with each
/// element scaled to a primitive integer polynomial with a positive
/// leading coefficient.
pub(crate) struct Integers<'r> {
    pub run: &'r Run,
}

/// Cross-multiply two signed word coefficients without constructing a
/// multiprecision gcd or quotient. Non-word cases retain the same exact
/// elimination below. Work on unsigned magnitudes to handle i64::MIN.
fn word_elimination(left: i64, right: i64) -> Option<(Option<Integer>, Integer)> {
    let (mut a, mut b) = (left.unsigned_abs(), right.unsigned_abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    let common = i64::try_from(a).ok().filter(|&g| g != 0)?;
    let (scale, multiplier) = if common == 1 {
        (right, Integer::from_i64(left))
    } else {
        (right / common, Integer::from_i64(left / common))
    };
    Some(match scale {
        1 => (None, multiplier),
        -1 => (None, multiplier.negate()),
        _ => (Some(Integer::from_i64(scale)), multiplier),
    })
}

impl Coefficients for Integers<'_> {
    type Value = Integer;
    const FIELD: bool = false;

    fn run(&self) -> &Run {
        self.run
    }

    fn is_zero(&self, value: &Integer) -> bool {
        value.is_zero()
    }

    fn leading_weight(&self, value: &Integer) -> u64 {
        value.bit_length()
    }

    fn one(&self) -> Integer {
        Integer::ONE
    }

    fn elimination(
        &self,
        a: &Integer,
        b: &Integer,
    ) -> Result<(Option<Integer>, Integer), PolynomialError> {
        if let Some(right) = b.to_i64() {
            if right == 1 || right == -1 {
                return Ok((None, if right == 1 { a.clone() } else { a.negate() }));
            }
            if let Some(left) = a.to_i64()
                && let Some(result) = word_elimination(left, right)
            {
                return Ok(result);
            }
        }
        let common = a.gcd(b, self.run)?;
        let s = self.divide_exact(b, &common)?;
        let t = self.divide_exact(a, &common)?;
        if s == Integer::ONE {
            return Ok((None, t));
        }
        if s == Integer::from_i64(-1) {
            // Keep `s` positive: `-p + t m g` is `p - (-t) m g` negated, and
            // a reduction is free to negate.
            return Ok((None, t.negate()));
        }
        Ok((Some(s), t))
    }

    fn scale(&self, s: Option<&Integer>, x: &Integer) -> Result<Integer, PolynomialError> {
        Ok(match s {
            None => x.clone(),
            Some(s) => s.multiply(x, self.run)?,
        })
    }

    fn scale_owned(
        &self,
        s: Option<&Integer>,
        x: &mut Integer,
    ) -> Result<Integer, PolynomialError> {
        if let Some(s) = s {
            x.multiply_assign(s, self.run)?;
        }
        Ok(std::mem::replace(x, Integer::ZERO))
    }

    fn negate(&self, value: &Integer) -> Integer {
        value.negate()
    }

    fn scaled_sum(
        &self,
        s: Option<&Integer>,
        x: &Integer,
        t: &Integer,
        y: &Integer,
    ) -> Result<Integer, PolynomialError> {
        let right = t.multiply(y, self.run)?;
        Ok(match s {
            None => x.add(&right),
            Some(s) => s.multiply(x, self.run)?.add(&right),
        })
    }

    fn scaled_sum_owned(
        &self,
        s: Option<&Integer>,
        x: &mut Integer,
        t: &Integer,
        y: &Integer,
    ) -> Result<Integer, PolynomialError> {
        if x.to_i64().is_some() && y.to_i64().is_some() {
            return self.scaled_sum(s, x, t, y);
        }
        let right = t.multiply(y, self.run)?;
        let left = self.scale_owned(s, x)?;
        Ok(left.add_owned(right))
    }

    fn normalizer(&self, _: &[Integer]) -> Result<Option<Integer>, PolynomialError> {
        Ok(None)
    }

    fn divisor(&self, coefficients: &[Integer]) -> Result<Option<Integer>, PolynomialError> {
        let Some(leading) = coefficients.first() else {
            return Ok(None);
        };
        let mut content = leading.abs();
        let mut index = 1;
        if content.bit_length() >= 256 && coefficients.len() >= 8 {
            // A gcd of two tail coefficients bounds the content without
            // starting Euclid on the often much larger leading pair.
            let a = &coefficients[coefficients.len() - 1];
            let b = &coefficients[coefficients.len() / 2];
            if a.bit_length().max(b.bit_length()) < content.bit_length() {
                content = a.gcd(b, self.run)?;
                index = 0;
            }
        }
        while index < coefficients.len() && content != Integer::ONE {
            content = content.gcd(&coefficients[index], self.run)?;
            index += 1;
        }
        if leading.is_negative() {
            content = content.negate();
        }
        if content == Integer::ONE {
            return Ok(None);
        }
        Ok(Some(content))
    }

    fn divide_exact(&self, x: &Integer, d: &Integer) -> Result<Integer, PolynomialError> {
        match d.to_i64() {
            Some(1) => return Ok(x.clone()),
            Some(-1) => return Ok(x.negate()),
            Some(divisor) => {
                if let Some(value) = x.to_i64() {
                    // The only overflowing signed division was handled above.
                    return Ok(Integer::from_i64(value / divisor));
                }
            }
            None => (),
        }
        let (quotient, _) = x.divide_floor(d, self.run)?;
        Ok(quotient)
    }

    fn divide_contents(
        &self,
        coefficients: &mut [Integer],
        d: &Integer,
    ) -> Result<(), PolynomialError> {
        if d.bit_length() <= 64 {
            for coefficient in coefficients {
                *coefficient = self.divide_exact(coefficient, d)?;
            }
            return Ok(());
        }
        let mut divisor = ExactDivisor::new(d).ok_or(PolynomialError::NotDivisible)?;
        for coefficient in coefficients {
            *coefficient = divisor
                .quotient(coefficient, self.run)?
                .ok_or(PolynomialError::NotDivisible)?;
        }
        Ok(())
    }
}
