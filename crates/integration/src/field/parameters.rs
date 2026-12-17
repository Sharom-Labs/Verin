//! Rational functions of the parameters, `ℚ(p₁, …, pₖ)`: the coefficient
//! field when the integrand has parts free of the integration variable
//! that are not numbers (symbols, `sin(a)`, ...), each read as an
//! independent indeterminate.
//!
//! Elements are reduced fractions of integer polynomials, the
//! denominator's leading term positive, so equal values are equal data.
//! While [`ParameterField::recording`] is on, the numerator of every
//! inverted element is kept: the generic answer holds where none of them
//! vanishes, and the special cases are where one does.

use std::cell::{Cell, RefCell};

use cedar_kernel::{Ctx, Error, Integer, Rational};
use cedar_polynomials::{MonomialOrder, MultivariateIntegerPolynomial as Polynomial};

use super::Field;
use crate::polynomial_error;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ParameterFraction {
    pub(crate) numerator: Polynomial,
    pub(crate) denominator: Polynomial,
}

pub(crate) struct ParameterField<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) count: usize,
    pub(crate) recording: Cell<bool>,
    /// Irreducible-or-not polynomials that must not vanish, without
    /// repeats; constants are never kept.
    pub(crate) conditions: RefCell<Vec<Polynomial>>,
}

const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

impl<'c, 'w> ParameterField<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, count: usize) -> Self {
        ParameterField {
            ctx,
            count,
            recording: Cell::new(false),
            conditions: RefCell::new(Vec::new()),
        }
    }

    fn polynomial_constant(&self, value: Integer) -> Polynomial {
        Polynomial::constant(self.count, ORDER, value)
    }

    /// The parameter `pᵢ`.
    pub(crate) fn parameter(&self, index: usize) -> Result<ParameterFraction, Error> {
        let numerator = Polynomial::variable(self.count, ORDER, index)
            .ok_or_else(|| crate::internal("a parameter index is out of range"))?;
        Ok(ParameterFraction {
            numerator,
            denominator: self.polynomial_constant(Integer::ONE),
        })
    }

    pub(crate) fn rational(&self, value: &Rational) -> ParameterFraction {
        ParameterFraction {
            numerator: self.polynomial_constant(value.numerator().clone()),
            denominator: self.polynomial_constant(value.denominator().clone()),
        }
    }

    /// The rational value of a constant element.
    pub(crate) fn as_rational(&self, a: &ParameterFraction) -> Option<Rational> {
        let numerator = constant_value(&a.numerator)?;
        let denominator = constant_value(&a.denominator)?;
        Rational::new(numerator, denominator, self.ctx.run()).ok()
    }

    pub(crate) fn polynomial_fraction(
        &self,
        numerator: Polynomial,
        denominator: Polynomial,
    ) -> Result<ParameterFraction, Error> {
        self.normalize(numerator, denominator)
    }

    fn normalize(
        &self,
        numerator: Polynomial,
        denominator: Polynomial,
    ) -> Result<ParameterFraction, Error> {
        if numerator.is_zero() {
            return Ok(ParameterFraction {
                numerator,
                denominator: self.polynomial_constant(Integer::ONE),
            });
        }
        let run = self.ctx.run();
        let (_, mut numerator, mut denominator) =
            numerator.gcd(&denominator, run).map_err(polynomial_error)?;
        if denominator
            .leading_term()
            .is_some_and(|(_, c)| c.is_negative())
        {
            numerator = numerator.negate();
            denominator = denominator.negate();
        }
        Ok(ParameterFraction {
            numerator,
            denominator,
        })
    }

    fn record(&self, polynomial: &Polynomial) {
        if !self.recording.get() || constant_value(polynomial).is_some() {
            return;
        }
        let mut conditions = self.conditions.borrow_mut();
        let normalized = if polynomial
            .leading_term()
            .is_some_and(|(_, c)| c.is_negative())
        {
            polynomial.negate()
        } else {
            polynomial.clone()
        };
        if !conditions.contains(&normalized) {
            conditions.push(normalized);
        }
    }
}

fn constant_value(polynomial: &Polynomial) -> Option<Integer> {
    match polynomial.terms() {
        [] => Some(Integer::ZERO),
        [(monomial, value)] if monomial.total_degree() == 0 => Some(value.clone()),
        _ => None,
    }
}

impl Field for ParameterField<'_, '_> {
    type Element = ParameterFraction;

    fn ctx(&self) -> &Ctx<'_> {
        self.ctx
    }

    fn zero(&self) -> ParameterFraction {
        ParameterFraction {
            numerator: Polynomial::zero(self.count, ORDER),
            denominator: self.polynomial_constant(Integer::ONE),
        }
    }

    fn one(&self) -> ParameterFraction {
        ParameterFraction {
            numerator: self.polynomial_constant(Integer::ONE),
            denominator: self.polynomial_constant(Integer::ONE),
        }
    }

    fn integer(&self, value: i64) -> Result<ParameterFraction, Error> {
        Ok(ParameterFraction {
            numerator: self.polynomial_constant(Integer::from_i64(value)),
            denominator: self.polynomial_constant(Integer::ONE),
        })
    }

    fn is_zero(&self, a: &ParameterFraction) -> bool {
        a.numerator.is_zero()
    }

    fn add(
        &self,
        a: &ParameterFraction,
        b: &ParameterFraction,
    ) -> Result<ParameterFraction, Error> {
        if a.numerator.is_zero() {
            return Ok(b.clone());
        }
        if b.numerator.is_zero() {
            return Ok(a.clone());
        }
        let run = self.ctx.run();
        if a.denominator == b.denominator {
            let numerator = a.numerator.add(&b.numerator).map_err(polynomial_error)?;
            return self.normalize(numerator, a.denominator.clone());
        }
        let left = a
            .numerator
            .multiply(&b.denominator, run)
            .map_err(polynomial_error)?;
        let right = b
            .numerator
            .multiply(&a.denominator, run)
            .map_err(polynomial_error)?;
        let denominator = a
            .denominator
            .multiply(&b.denominator, run)
            .map_err(polynomial_error)?;
        self.normalize(left.add(&right).map_err(polynomial_error)?, denominator)
    }

    fn subtract(
        &self,
        a: &ParameterFraction,
        b: &ParameterFraction,
    ) -> Result<ParameterFraction, Error> {
        self.add(a, &self.negate(b)?)
    }

    fn multiply(
        &self,
        a: &ParameterFraction,
        b: &ParameterFraction,
    ) -> Result<ParameterFraction, Error> {
        if a.numerator.is_zero() || b.numerator.is_zero() {
            return Ok(self.zero());
        }
        let run = self.ctx.run();
        let numerator = a
            .numerator
            .multiply(&b.numerator, run)
            .map_err(polynomial_error)?;
        let denominator = a
            .denominator
            .multiply(&b.denominator, run)
            .map_err(polynomial_error)?;
        self.normalize(numerator, denominator)
    }

    fn negate(&self, a: &ParameterFraction) -> Result<ParameterFraction, Error> {
        Ok(ParameterFraction {
            numerator: a.numerator.negate(),
            denominator: a.denominator.clone(),
        })
    }

    fn inverse(&self, a: &ParameterFraction) -> Result<ParameterFraction, Error> {
        if a.numerator.is_zero() {
            return Err(crate::internal("a parameter fraction inverted at zero"));
        }
        self.record(&a.numerator);
        self.normalize(a.denominator.clone(), a.numerator.clone())
    }
}
