//! Rational functions of the parameters, `ℚ(p₁, …, pₖ)`: the constants of
//! an equation whose coefficients have parts free of the independent
//! variable that are not numbers (symbols, `sin(a)`, ...), each read as an
//! independent indeterminate. Without parameters this is `ℚ`.
//!
//! Elements are reduced fractions of integer polynomials, the
//! denominator's leading term positive, so equal values are equal data.
//! While [`ParameterField::recording`] is on, the numerator of every
//! inverted element is kept: the generic answer holds where none of them
//! vanishes, and the special cases are where one does.
//!
//! The same type as in `verin-integration`; see "Shared algebra" in
//! docs/design/ordinary-differential-equations.md.

use std::cell::{Cell, RefCell};

use verin_kernel::{Ctx, Error, ErrorKind, Integer, Rational};
use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial as Polynomial};

use super::{ConstantField, Field, factor_square_free_parts};
use crate::polynomial::{self, Polynomial as FieldPolynomial};
use crate::polynomial_error;

#[derive(Clone, Debug, PartialEq)]
pub struct ParameterFraction {
    pub numerator: Polynomial,
    pub denominator: Polynomial,
}

pub struct ParameterField<'c, 'w> {
    pub ctx: &'c Ctx<'w>,
    pub count: usize,
    pub recording: Cell<bool>,
    /// Irreducible-or-not polynomials that must not vanish, without
    /// repeats; constants are never kept.
    pub conditions: RefCell<Vec<Polynomial>>,
    /// Work that is left, in products of machine words.
    work: Cell<u64>,
}

/// The most work in one field: a few seconds, and memory for what it
/// makes.
const WORK: u64 = 1_000_000_000;

pub const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

impl<'c, 'w> ParameterField<'c, 'w> {
    pub fn new(ctx: &'c Ctx<'w>, count: usize) -> Self {
        ParameterField {
            ctx,
            count,
            recording: Cell::new(false),
            conditions: RefCell::new(Vec::new()),
            work: Cell::new(WORK),
        }
    }

    /// The same field with a share of the work.
    pub fn with_share(self, share: u64) -> Self {
        self.work.set(WORK / share);
        self
    }

    /// Counts work, and refuses it at the limit.
    fn spend(&self, work: u64) -> Result<(), Error> {
        let Some(left) = self.work.get().checked_sub(work) else {
            self.work.set(0);
            return Err(Error::new(
                ErrorKind::RewriteNotFound,
                "the coefficients grew too large",
            ));
        };
        self.work.set(left);
        Ok(())
    }

    fn product(&self, a: &Polynomial, b: &Polynomial) -> Result<Polynomial, Error> {
        let terms = (a.terms().len() as u64).saturating_mul(b.terms().len() as u64);
        self.spend(terms.saturating_mul(words(a) * words(b)).saturating_add(1))?;
        a.multiply(b, self.ctx.run()).map_err(polynomial_error)
    }

    /// `(g, a/g, b/g)`.
    fn divided_by_gcd(
        &self,
        a: &Polynomial,
        b: &Polynomial,
    ) -> Result<(Polynomial, Polynomial, Polynomial), Error> {
        // With three or more variables both large, the images at a grid of
        // points cost most: 45 seconds for 3,846 and 1,716 terms.
        let small = a.terms().len().min(b.terms().len()) as u64;
        let grid = if self.count > 2 { small.pow(3) } else { 0 };
        self.spend(
            modular_work(a)
                .saturating_add(modular_work(b))
                .saturating_add(grid),
        )?;
        a.gcd(b, self.ctx.run()).map_err(polynomial_error)
    }

    fn polynomial_constant(&self, value: Integer) -> Polynomial {
        Polynomial::constant(self.count, ORDER, value)
    }

    /// The parameter `pᵢ`.
    pub fn parameter(&self, index: usize) -> Result<ParameterFraction, Error> {
        let numerator = Polynomial::variable(self.count, ORDER, index)
            .ok_or_else(|| crate::internal("a parameter index is out of range"))?;
        Ok(ParameterFraction {
            numerator,
            denominator: self.polynomial_constant(Integer::ONE),
        })
    }

    pub fn rational(&self, value: &Rational) -> ParameterFraction {
        ParameterFraction {
            numerator: self.polynomial_constant(value.numerator().clone()),
            denominator: self.polynomial_constant(value.denominator().clone()),
        }
    }

    pub fn is_constant(&self, a: &ParameterFraction) -> bool {
        constant_value(&a.numerator).is_some() && constant_value(&a.denominator).is_some()
    }

    /// The rational value of a constant element.
    pub fn as_rational(&self, a: &ParameterFraction) -> Option<Rational> {
        let numerator = constant_value(&a.numerator)?;
        let denominator = constant_value(&a.denominator)?;
        Rational::new(numerator, denominator, self.ctx.run()).ok()
    }

    pub fn polynomial_fraction(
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
                    let (_, numerator, denominator) =
                        self.divided_by_gcd(&numerator, &denominator)?;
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
        let (g, p, q) = self.divided_by_gcd(p, q)?;
        Ok([g, p, q])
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

    pub fn record(&self, polynomial: &Polynomial) {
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

/// Machine words of the longest coefficient.
fn words(p: &Polynomial) -> u64 {
    let bits = p.terms().iter().map(|(_, c)| c.bit_length()).max();
    1 + bits.unwrap_or(0) / 64
}

/// What a gcd or a factorization of `p` costs: images modulo primes at
/// points for each variable, as many as its degree.
fn modular_work(p: &Polynomial) -> u64 {
    let mut degrees = vec![0u32; p.variable_count()];
    for (monomial, _) in p.terms() {
        for (degree, exponent) in degrees.iter_mut().zip(monomial.exponents()) {
            *degree = (*degree).max(*exponent);
        }
    }
    let points = degrees.iter().map(|degree| u64::from(*degree) + 1).sum();
    (p.terms().len() as u64)
        .saturating_mul(points)
        .saturating_mul(4 * words(p))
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
        if a.denominator == b.denominator {
            let numerator = a.numerator.add(&b.numerator).map_err(polynomial_error)?;
            return self.normalize(numerator, a.denominator.clone());
        }
        // Henrici: with g = gcd of the denominators, a/(g a') + b/(g b')
        // = (a b' + b a') / (g a' b'), and only g can share a factor with
        // the new numerator. Smaller gcds than reducing the full product.
        let [common, left_rest, right_rest] = self.cancel(&a.denominator, &b.denominator)?;
        let left = self.product(&a.numerator, &right_rest)?;
        let right = self.product(&b.numerator, &left_rest)?;
        let numerator = left.add(&right).map_err(polynomial_error)?;
        if numerator.is_zero() {
            return Ok(self.zero());
        }
        let [_, numerator, common] = self.cancel(&numerator, &common)?;
        let denominator = self.product(&self.product(&common, &left_rest)?, &right_rest)?;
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
        // Unit denominators leave no factors to cancel.
        if polynomial_is_one(&a.denominator) && polynomial_is_one(&b.denominator) {
            let numerator = self.product(&a.numerator, &b.numerator)?;
            return Ok(ParameterFraction {
                numerator,
                denominator: a.denominator.clone(),
            });
        }
        // Henrici: both inputs are reduced, so cancelling each numerator
        // against the other denominator leaves a reduced product.
        let [_, left, right_denominator] = self.cancel(&a.numerator, &b.denominator)?;
        let [_, right, left_denominator] = self.cancel(&b.numerator, &a.denominator)?;
        let numerator = self.product(&left, &right)?;
        let denominator = self.product(&left_denominator, &right_denominator)?;
        Ok(self.reduced(numerator, denominator))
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

impl ConstantField for ParameterField<'_, '_> {
    fn factor(
        &self,
        p: &FieldPolynomial<ParameterFraction>,
    ) -> Result<Vec<(FieldPolynomial<ParameterFraction>, usize)>, Error> {
        factor_square_free_parts(self, p, |part| self.factor_over_integers(part))
    }

    fn rational_value(&self, a: &ParameterFraction) -> Option<Rational> {
        self.as_rational(a)
    }
}

impl ParameterField<'_, '_> {
    /// The irreducible factors of a square-free `p`, by clearing
    /// denominators and factoring in the variable and the parameters
    /// together.
    fn factor_over_integers(
        &self,
        p: &FieldPolynomial<ParameterFraction>,
    ) -> Result<Vec<FieldPolynomial<ParameterFraction>>, Error> {
        let run = self.ctx.run();
        let count = self.count + 1;
        let order = ORDER;
        // Clear denominators: multiply every coefficient by the product of
        // the distinct denominators.
        let mut denominators: Vec<&Polynomial> = Vec::new();
        for c in p.coefficients() {
            if !denominators.contains(&&c.denominator) {
                denominators.push(&c.denominator);
            }
        }
        let mut common = Polynomial::constant(self.count, order, Integer::ONE);
        for denominator in &denominators {
            common = self.product(&common, denominator)?;
        }
        // Variable 0 is t, then the parameters.
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            let scale = common
                .divide_exact(&c.denominator, run)
                .map_err(polynomial_error)?;
            let numerator = self.product(&c.numerator, &scale)?;
            for (monomial, value) in numerator.terms() {
                let mut exponents = vec![power as u32];
                exponents.extend_from_slice(monomial.exponents());
                terms.push((Monomial::new(exponents), value.clone()));
            }
        }
        let whole = Polynomial::new(count, order, terms).map_err(polynomial_error)?;
        self.spend(modular_work(&whole).saturating_mul(16))?;
        let factorization = whole.factor(run).map_err(polynomial_error)?;
        let mut factors = Vec::new();
        for (factor, _) in factorization.factors {
            // Coefficients in t, each a polynomial in the parameters.
            let mut coefficients: Vec<Vec<(Monomial, Integer)>> = Vec::new();
            for (monomial, value) in factor.terms() {
                let exponents = monomial.exponents();
                let power = exponents[0] as usize;
                if coefficients.len() <= power {
                    coefficients.resize(power + 1, Vec::new());
                }
                coefficients[power].push((Monomial::from_slice(&exponents[1..]), value.clone()));
            }
            if coefficients.len() <= 1 {
                continue;
            }
            let mut elements = Vec::with_capacity(coefficients.len());
            for terms in coefficients {
                let numerator =
                    Polynomial::new(self.count, order, terms).map_err(polynomial_error)?;
                let one = Polynomial::constant(self.count, order, Integer::ONE);
                elements.push(self.polynomial_fraction(numerator, one)?);
            }
            let factor = FieldPolynomial::new(self, elements);
            factors.push(polynomial::monic(self, &factor)?);
        }
        Ok(factors)
    }
}
