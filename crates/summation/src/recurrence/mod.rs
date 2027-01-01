//! Linear recurrences `Σ aᵢ(n) y(n+i) = g(n)` with polynomial coefficients
//! over the constants.
//!
//! - [`polynomial_solutions`], [`rational_solutions`]: all of them, with
//!   right sides;
//! - [`hypergeometric`]: solutions whose quotient `y(n+1)/y(n)` is
//!   rational, and [`constant_coefficients`];
//! - [`complete`], by [`local_types`]: all hypergeometric solutions, also
//!   where the outer coefficients do not split into linear factors;
//! - [`particular`]: a solution with a right side of such terms;
//! - [`first_order`]: every recurrence of order one, by a sum;
//! - [`initial_values`]: the sequence with given first values, where the
//!   leading coefficient may vanish;
//! - [`check`]: the recurrence and the values, tested without the methods.

pub mod check;
pub mod complete;
pub mod constant_coefficients;
pub mod first_order;
pub mod hypergeometric;
pub mod initial_values;
pub mod local_types;
pub mod particular;
pub mod polynomial_solutions;
pub mod rational_solutions;

use verin_kernel::Error;

use crate::field::{Field, Fraction, FunctionField};
use crate::polynomial::{self, Polynomial};
use crate::shift::{shift, shift_fraction};

/// The highest order that is treated.
pub const ORDER: usize = 32;

/// `Σ aᵢ(n) y(n+i)`, with the `aᵢ` in `coefficients`.
#[derive(Clone, Debug, PartialEq)]
pub struct Recurrence<E> {
    coefficients: Vec<Polynomial<E>>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Recurrence<E> {
    /// Coefficients from `a₀` up; at least one is not zero. Zeros at the
    /// end are dropped.
    pub fn new(mut coefficients: Vec<Polynomial<E>>) -> Result<Self, Error> {
        while coefficients.last().is_some_and(Polynomial::is_zero) {
            coefficients.pop();
        }
        if coefficients.is_empty() {
            return Err(crate::invalid(
                "recurrence",
                "every coefficient of the recurrence is zero",
            ));
        }
        Ok(Recurrence { coefficients })
    }

    pub fn coefficients(&self) -> &[Polynomial<E>] {
        &self.coefficients
    }

    pub fn order(&self) -> usize {
        self.coefficients.len() - 1
    }

    pub fn leading(&self) -> &Polynomial<E> {
        &self.coefficients[self.order()]
    }

    /// With `a₀, …, a_{d-1}` zero, the recurrence says the same as
    /// `Σ a_{d+i}(n-d) y(n+i) = g(n-d)`, one index range `d` higher. That
    /// one, and `d`.
    pub fn without_low_zeros<K: Field<Element = E>>(&self, k: &K) -> Result<(Self, usize), Error> {
        let low = self
            .coefficients
            .iter()
            .position(|a| !a.is_zero())
            .unwrap_or(0);
        let coefficients = self.coefficients[low..]
            .iter()
            .map(|a| shift(k, a, -(low as i64)))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((Recurrence { coefficients }, low))
    }

    /// `Σ aᵢ(n) ρ(n) ⋯ ρ(n+i-1) u(n+i)`: what the recurrence gives for
    /// `u(n) Π ρ`, divided by the product.
    pub fn apply_twisted<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        ratio: &Fraction<E>,
        u: &Fraction<E>,
    ) -> Result<Fraction<E>, Error> {
        let mut sum = f.zero();
        let mut product = f.one();
        for (index, a) in self.coefficients.iter().enumerate() {
            f.constants.check()?;
            if index > 0 {
                let next = shift_fraction(f, ratio, index as i64 - 1)?;
                product = f.multiply(&product, &next)?;
            }
            if a.is_zero() {
                continue;
            }
            let value = f.multiply(&product, &shift_fraction(f, u, index as i64)?)?;
            sum = f.add(&sum, &f.multiply(&f.polynomial(a), &value)?)?;
        }
        Ok(sum)
    }

    /// `Σ aᵢ(n) y(n+i)` for a rational function `y`.
    pub fn apply<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        y: &Fraction<E>,
    ) -> Result<Fraction<E>, Error> {
        self.apply_twisted(f, &f.one(), y)
    }

    /// The recurrence for `u` when `y = u Π ρ`, and the polynomial both
    /// sides were multiplied by to clear denominators.
    pub fn twisted<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        ratio: &Fraction<E>,
    ) -> Result<(Self, Polynomial<E>), Error> {
        let mut product = f.one();
        let mut found = Vec::with_capacity(self.coefficients.len());
        for (index, a) in self.coefficients.iter().enumerate() {
            f.constants.check()?;
            if index > 0 {
                let next = shift_fraction(f, ratio, index as i64 - 1)?;
                product = f.multiply(&product, &next)?;
            }
            found.push(f.multiply(&f.polynomial(a), &product)?);
        }
        let (coefficients, multiplier) = clear_denominators(f, &found)?;
        Ok((Recurrence::new(coefficients)?, multiplier))
    }
}

/// The fractions times their monic common denominator, and that.
#[allow(clippy::type_complexity)]
pub fn clear_denominators<K: Field>(
    f: &FunctionField<'_, K>,
    fractions: &[Fraction<K::Element>],
) -> Result<(Vec<Polynomial<K::Element>>, Polynomial<K::Element>), Error> {
    let k = f.constants;
    let mut common = Polynomial::constant(k, k.one());
    for a in fractions {
        common = polynomial::least_common_multiple(k, &common, &a.denominator)?;
    }
    let mut cleared = Vec::with_capacity(fractions.len());
    for a in fractions {
        let (scale, _) = polynomial::divide_with_remainder(k, &common, &a.denominator)?;
        cleared.push(polynomial::multiply(k, &a.numerator, &scale)?);
    }
    Ok((cleared, common))
}
