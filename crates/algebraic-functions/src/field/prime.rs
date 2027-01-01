//! The integers modulo a small prime.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::{Budget, Field};
use crate::error::{Error, Result};

/// Residues are stored in `0 .. prime`.
#[derive(Clone, Copy)]
pub struct PrimeField<'r> {
    budget: Budget<'r>,
    prime: u64,
}

impl<'r> PrimeField<'r> {
    /// `prime` must be a prime below 2³¹, so products of residues fit.
    pub fn new(run: &'r Run, prime: u64) -> Result<Self> {
        Self::within(Budget::unlimited(run), prime)
    }

    pub fn within(budget: Budget<'r>, prime: u64) -> Result<Self> {
        let mut divisor = 2;
        while divisor * divisor <= prime && prime < 1 << 31 {
            if prime.is_multiple_of(divisor) {
                return Err(Error::InvalidInput("the modulus is not a prime"));
            }
            divisor += 1;
        }
        if !(2..1 << 31).contains(&prime) {
            return Err(Error::InvalidInput("the modulus is not a small prime"));
        }
        Ok(PrimeField { budget, prime })
    }

    pub fn prime(&self) -> u64 {
        self.prime
    }

    /// `a^exponent` for a residue `a`.
    pub(crate) fn power(&self, a: u64, exponent: u64) -> u64 {
        let mut result = 1;
        let mut square = a;
        let mut remaining = exponent;
        while remaining > 0 {
            if remaining % 2 == 1 {
                result = result * square % self.prime;
            }
            square = square * square % self.prime;
            remaining /= 2;
        }
        result
    }

    pub(crate) fn reduce_integer(&self, value: &Integer) -> Result<u64> {
        let (_, remainder) = value.divide_floor(&Integer::from_u64(self.prime), self.budget.run)?;
        remainder
            .to_i64()
            .and_then(|r| u64::try_from(r).ok())
            .ok_or(Error::Internal("a residue left its range"))
    }

    /// The residue of `value`; `None` when the prime divides its
    /// denominator.
    pub fn reduce(&self, value: &Rational) -> Result<Option<u64>> {
        let denominator = self.reduce_integer(value.denominator())?;
        if denominator == 0 {
            return Ok(None);
        }
        let numerator = self.reduce_integer(value.numerator())?;
        Ok(Some(
            self.multiply(&numerator, &self.inverse(&denominator)?)?,
        ))
    }
}

impl Field for PrimeField<'_> {
    type Element = u64;

    fn budget(&self) -> Budget<'_> {
        self.budget
    }

    fn zero(&self) -> u64 {
        0
    }

    fn one(&self) -> u64 {
        1
    }

    fn integer(&self, value: i64) -> Result<u64> {
        // The prime is below 2³¹, so it is an `i64`, and the remainder is
        // not negative.
        Ok(value.rem_euclid(self.prime as i64) as u64)
    }

    fn is_zero(&self, a: &u64) -> bool {
        *a == 0
    }

    fn add(&self, a: &u64, b: &u64) -> Result<u64> {
        let sum = a + b;
        Ok(if sum >= self.prime {
            sum - self.prime
        } else {
            sum
        })
    }

    fn subtract(&self, a: &u64, b: &u64) -> Result<u64> {
        Ok(if a >= b { a - b } else { a + self.prime - b })
    }

    fn multiply(&self, a: &u64, b: &u64) -> Result<u64> {
        self.budget.spend(|| 1)?;
        Ok(a * b % self.prime)
    }

    fn negate(&self, a: &u64) -> Result<u64> {
        Ok((self.prime - a) % self.prime)
    }

    /// Fermat: `a^(p − 2)`.
    fn inverse(&self, a: &u64) -> Result<u64> {
        if *a == 0 {
            return Err(Error::NotInvertible);
        }
        Ok(self.power(*a, self.prime - 2))
    }
}
