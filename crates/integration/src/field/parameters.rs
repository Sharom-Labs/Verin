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

use verin_kernel::{Ctx, Error, ErrorKind, Integer, Rational};
use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial as Polynomial};

use super::Field;
use crate::polynomial::Polynomial as FieldPolynomial;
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
    /// The work that is left, in rough units of one term of one word.
    /// Counted instead of timed, so that an answer doesn't depend on the
    /// machine. Unlimited by default.
    pub(crate) allowance: Cell<u64>,
}

pub(super) const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

impl<'c, 'w> ParameterField<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, count: usize) -> Self {
        ParameterField {
            ctx,
            count,
            recording: Cell::new(false),
            conditions: RefCell::new(Vec::new()),
            allowance: Cell::new(u64::MAX),
        }
    }

    /// Takes work off the allowance. `SolutionNotFound` when it is used up.
    fn spend(&self, cost: u64) -> Result<(), Error> {
        let left = self.allowance.get();
        if cost > left {
            return Err(Error::new(
                ErrorKind::SolutionNotFound,
                "the allowance of this method is used up",
            ));
        }
        self.allowance.set(left - cost);
        Ok(())
    }

    /// The cost of a product or a pseudo-division.
    pub(super) fn spend_product(&self, a: &Polynomial, b: &Polynomial) -> Result<(), Error> {
        if self.allowance.get() == u64::MAX {
            return Ok(());
        }
        let steps = (a.terms().len() as u64).saturating_mul(b.terms().len() as u64);
        self.spend(steps.saturating_mul(1 + bits(a).max(bits(b)) / 64))
    }

    /// The gcd and both cofactors. Its cost grows with the integers that
    /// polynomials become at a large point, not only with their terms.
    pub(super) fn gcd(&self, a: &Polynomial, b: &Polynomial) -> Result<[Polynomial; 3], Error> {
        if self.allowance.get() != u64::MAX {
            let size =
                (8 + bits(a).max(bits(b))).saturating_mul(degree_box(a).max(degree_box(b))) / 64;
            let terms = (a.terms().len() + b.terms().len()) as u64;
            self.spend((size.saturating_mul(size) / 64).saturating_add(terms))?;
        }
        let (g, a, b) = a.gcd(b, self.ctx.run()).map_err(polynomial_error)?;
        Ok([g, a, b])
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

    pub(crate) fn is_constant(&self, a: &ParameterFraction) -> bool {
        constant_value(&a.numerator).is_some() && constant_value(&a.denominator).is_some()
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
        if polynomial_is_one(&denominator) {
            return Ok(ParameterFraction {
                numerator,
                denominator,
            });
        }
        if numerator.is_zero() {
            return Ok(ParameterFraction {
                numerator,
                denominator: self.polynomial_constant(Integer::ONE),
            });
        }
        let (mut numerator, mut denominator) =
            match (numerator.terms().len(), denominator.terms().len()) {
                // Only a term can be common when one side is a term: the
                // integer gcd and the smallest exponents.
                (_, 1) | (1, _) => {
                    let common = common_term(&numerator, &denominator, self.ctx)?;
                    (
                        self.divide_terms(&numerator, &common)?,
                        self.divide_terms(&denominator, &common)?,
                    )
                }
                _ if numerator == denominator => {
                    return Ok(self.one());
                }
                _ => {
                    let [_, numerator, denominator] = self.gcd(&numerator, &denominator)?;
                    (numerator, denominator)
                }
            };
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

    /// `(g, p / g, q / g)` with `g` the gcd of nonzero `p` and `q`.
    fn cancel(&self, p: &Polynomial, q: &Polynomial) -> Result<[Polynomial; 3], Error> {
        if polynomial_is_one(p) || polynomial_is_one(q) {
            return Ok([self.polynomial_constant(Integer::ONE), p.clone(), q.clone()]);
        }
        if p.terms().len() == 1 || q.terms().len() == 1 {
            let common = common_term(p, q, self.ctx)?;
            let (value, monomial) = &common;
            let g = Polynomial::new(self.count, ORDER, vec![(monomial.clone(), value.clone())])
                .map_err(polynomial_error)?;
            return Ok([
                g,
                self.divide_terms(p, &common)?,
                self.divide_terms(q, &common)?,
            ]);
        }
        self.gcd(p, q)
    }

    /// A fraction already in lowest terms, with the sign moved so the
    /// denominator's leading term is positive.
    fn reduced(&self, numerator: Polynomial, denominator: Polynomial) -> ParameterFraction {
        if denominator
            .leading_term()
            .is_some_and(|(_, c)| c.is_negative())
        {
            return ParameterFraction {
                numerator: numerator.negate(),
                denominator: denominator.negate(),
            };
        }
        ParameterFraction {
            numerator,
            denominator,
        }
    }

    /// `p` divided exactly by the term `divisor` (a positive integer
    /// times a monomial).
    fn divide_terms(
        &self,
        p: &Polynomial,
        divisor: &(Integer, Monomial),
    ) -> Result<Polynomial, Error> {
        let (value, monomial) = divisor;
        let trivial_monomial = monomial.total_degree() == 0;
        if *value == Integer::ONE && trivial_monomial {
            return Ok(p.clone());
        }
        let run = self.ctx.run();
        let mut terms = Vec::with_capacity(p.terms().len());
        for (term, coefficient) in p.terms() {
            let term = if trivial_monomial {
                term.clone()
            } else {
                term.divide(monomial)
                    .ok_or_else(|| crate::internal("a common term did not divide"))?
            };
            terms.push((term, coefficient.divide_floor(value, run)?.0));
        }
        Polynomial::new(self.count, ORDER, terms).map_err(polynomial_error)
    }

    pub(crate) fn record(&self, polynomial: &Polynomial) {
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

/// The length of the first or last coefficient, as a sample.
fn bits(p: &Polynomial) -> u64 {
    [p.terms().first(), p.terms().last()]
        .into_iter()
        .flatten()
        .map(|(_, c)| c.bit_length())
        .max()
        .unwrap_or(0)
}

/// The number of monomials with no larger exponent in any variable.
fn degree_box(p: &Polynomial) -> u64 {
    let mut degrees = vec![0u32; p.variable_count()];
    for (monomial, _) in p.terms() {
        for (degree, &power) in degrees.iter_mut().zip(monomial.exponents()) {
            *degree = (*degree).max(power);
        }
    }
    degrees
        .iter()
        .fold(1, |n: u64, &degree| n.saturating_mul(u64::from(degree) + 1))
}

/// The greatest common term of `a` and `b`, one of which is a term: the
/// gcd of all coefficients (positive) and the smallest exponents.
fn common_term(
    a: &Polynomial,
    b: &Polynomial,
    ctx: &Ctx<'_>,
) -> Result<(Integer, Monomial), Error> {
    let run = ctx.run();
    let mut value = Integer::ZERO;
    let mut terms = a.terms().iter().chain(b.terms());
    let mut exponents = match terms.next() {
        Some((monomial, coefficient)) => {
            value = coefficient.abs();
            monomial.exponents().to_vec()
        }
        None => vec![0; a.variable_count()],
    };
    for (monomial, coefficient) in terms {
        if value != Integer::ONE {
            value = value.gcd(coefficient, run)?;
        }
        for (x, y) in exponents.iter_mut().zip(monomial.exponents()) {
            *x = (*x).min(*y);
        }
        if value == Integer::ONE && exponents.iter().all(|&x| x == 0) {
            break;
        }
    }
    Ok((value, Monomial::new(exponents)))
}

fn polynomial_is_one(polynomial: &Polynomial) -> bool {
    matches!(polynomial.terms(), [(monomial, c)] if monomial.total_degree() == 0 && *c == Integer::ONE)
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

    fn is_one(&self, a: &ParameterFraction) -> bool {
        polynomial_is_one(&a.numerator) && polynomial_is_one(&a.denominator)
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
        // Henrici: with g = gcd of the denominators, a/(g a') + b/(g b')
        // = (a b' + b a') / (g a' b'), and only g can share a factor with
        // the new numerator. Smaller gcds than reducing the full product.
        let [common, left_rest, right_rest] = self.cancel(&a.denominator, &b.denominator)?;
        let left = a
            .numerator
            .multiply(&right_rest, run)
            .map_err(polynomial_error)?;
        let right = b
            .numerator
            .multiply(&left_rest, run)
            .map_err(polynomial_error)?;
        let numerator = left.add(&right).map_err(polynomial_error)?;
        if numerator.is_zero() {
            return Ok(self.zero());
        }
        let [_, numerator, common] = self.cancel(&numerator, &common)?;
        let denominator = common
            .multiply(&left_rest, run)
            .map_err(polynomial_error)?
            .multiply(&right_rest, run)
            .map_err(polynomial_error)?;
        Ok(self.reduced(numerator, denominator))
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
        self.spend_product(&a.numerator, &b.numerator)?;
        // Unit denominators leave no factors to cancel.
        if polynomial_is_one(&a.denominator) && polynomial_is_one(&b.denominator) {
            let numerator = a
                .numerator
                .multiply(&b.numerator, run)
                .map_err(polynomial_error)?;
            return Ok(ParameterFraction {
                numerator,
                denominator: a.denominator.clone(),
            });
        }
        // Henrici: both inputs are reduced, so cancelling each numerator
        // against the other denominator leaves a reduced product.
        let [_, left, right_denominator] = self.cancel(&a.numerator, &b.denominator)?;
        let [_, right, left_denominator] = self.cancel(&b.numerator, &a.denominator)?;
        let numerator = left.multiply(&right, run).map_err(polynomial_error)?;
        let denominator = left_denominator
            .multiply(&right_denominator, run)
            .map_err(polynomial_error)?;
        Ok(self.reduced(numerator, denominator))
    }

    fn negate(&self, a: &ParameterFraction) -> Result<ParameterFraction, Error> {
        Ok(ParameterFraction {
            numerator: a.numerator.negate(),
            denominator: a.denominator.clone(),
        })
    }

    fn faster_gcd(
        &self,
        a: &FieldPolynomial<ParameterFraction>,
        b: &FieldPolynomial<ParameterFraction>,
    ) -> Result<Option<FieldPolynomial<ParameterFraction>>, Error> {
        self.remainder_sequence_gcd(a, b)
    }

    fn inverse(&self, a: &ParameterFraction) -> Result<ParameterFraction, Error> {
        if a.numerator.is_zero() {
            return Err(crate::internal("a parameter fraction inverted at zero"));
        }
        self.record(&a.numerator);
        self.normalize(a.denominator.clone(), a.numerator.clone())
    }
}
