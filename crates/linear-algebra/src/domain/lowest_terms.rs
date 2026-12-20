//! Quotients in lowest terms, written exactly as `cancel` writes them
//! (algebra's `cancel` is the reference; tests compare the two), without
//! reading the quotient back from expressions.
//!
//! As in `cancel`, `ⅈ` is a generator and the generators are ordered by
//! the canonical expression order, variable 0 first in the lexicographic
//! order. A quotient `N / D` becomes `c · p / q`: `p` and `q` the primitive
//! parts with their gcd divided out, `q`'s leading coefficient positive,
//! and `c = content(N) / content(D)`. `cancel`'s definedness guards are
//! not computed: callers guard the whole result by its determinant or
//! pivots, which every denominator divides.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, Rational};
use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

use super::denominator::Denominator;
use super::irreducible::{divides, is_irreducible};
use super::polynomial::Polynomial;
use super::{Domain, Wide};

/// The generators in canonical order: each a domain variable or `ⅈ`.
pub(crate) struct Ring {
    generators: Vec<(Expr, Option<usize>)>,
    /// The last denominator tested for irreducibility, and the answer
    /// (results of one elimination share their denominator).
    irreducible: Option<(Polynomial, bool)>,
    /// Verified irreducible factors of the primitive inverse denominator.
    factors: Vec<MultivariateIntegerPolynomial>,
    /// The last denominator split into its monomial and the rest (domains
    /// without `ⅈ`).
    pub(crate) denominator: Option<Denominator>,
}

pub(crate) fn from_polynomial(error: PolynomialError) -> Error {
    match error {
        PolynomialError::Interrupted(interrupt) => Error::from(interrupt),
        other => Error::new(
            ErrorKind::Internal,
            format!("the polynomial core reported an unexpected error: {other}"),
        ),
    }
}

impl Domain<'_> {
    fn ring(&self, ctx: &Ctx<'_>) -> Result<Ring, Error> {
        let mut generators: Vec<(Expr, Option<usize>)> = self
            .variables
            .iter()
            .enumerate()
            .map(|(index, &symbol)| (symbol, Some(index)))
            .collect();
        if let Some(unit) = self.imaginary {
            generators.push((unit, None));
        }
        generators.sort_by(|a, b| ctx.compare(a.0, b.0));
        Ok(Ring {
            generators,
            irreducible: None,
            factors: Vec::new(),
            denominator: None,
        })
    }

    /// A small sparse inverse often has affine diagonal entries that are
    /// factors of the determinant. Verify each division in the output ring
    /// (where `ⅈ` is an indeterminate), then certify the remaining factor.
    pub(crate) fn inverse_ring(
        &self,
        ctx: &Ctx<'_>,
        entries: &[Polynomial],
        denominator: &Polynomial,
        n: usize,
    ) -> Result<Option<Ring>, Error> {
        if self.imaginary.is_none() || denominator.constant_value().is_some() {
            return Ok(None);
        }
        let mut ring = self.ring(ctx)?;
        let content = self.arithmetic.content(denominator)?;
        let mut rest = self.to_ring(&ring, denominator, &content)?;
        for entry in entries.iter().step_by(n + 1) {
            if entry.terms.len() != 2 {
                continue;
            }
            let content = self.arithmetic.content(entry)?;
            let factor = self.to_ring(&ring, entry, &content)?;
            if factor.total_degree() != Some(1) {
                continue;
            }
            if let Some(quotient) = exact_quotient(&rest, &factor, ctx.run())? {
                ring.factors.push(factor);
                rest = quotient;
            }
        }
        if !ring.factors.is_empty() {
            if rest.total_degree() == Some(0) {
                // The last quotient is a unit, since the determinant was primitive.
            } else if is_irreducible(&rest, ctx.run())? {
                ring.factors.push(rest);
            } else {
                ring.factors.clear();
            }
        }
        Ok(Some(ring))
    }

    /// `polynomial / content` over the ring.
    pub(crate) fn to_ring(
        &self,
        ring: &Ring,
        polynomial: &Polynomial,
        content: &Wide,
    ) -> Result<MultivariateIntegerPolynomial, Error> {
        let run = self.arithmetic.run;
        let layout = &self.arithmetic.layout;
        let count = ring.generators.len();
        let mut terms = Vec::with_capacity(if self.imaginary.is_some() {
            polynomial.terms.len() * 2
        } else {
            polynomial.terms.len()
        });
        let unit_content = matches!(content, Wide::Small(1));
        let mut exponents = vec![0u32; count];
        for (key, value) in &polynomial.terms {
            for (part, imaginary) in [(&value.re, false), (&value.im, true)] {
                if part.is_zero() {
                    continue;
                }
                for (slot, (_, variable)) in ring.generators.iter().enumerate() {
                    exponents[slot] = match variable {
                        Some(index) => layout.exponent(*key, *index) as u32,
                        None => u32::from(imaginary),
                    };
                }
                let coefficient = if unit_content {
                    part.to_integer()
                } else {
                    part.divide_exact(content, run)?
                        .ok_or_else(|| Error::new(ErrorKind::Internal, "content did not divide"))?
                        .to_integer()
                };
                terms.push((Monomial::from_slice(&exponents), coefficient));
            }
        }
        MultivariateIntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms)
            .map_err(from_polynomial)
    }

    /// `numerator / denominator` (both nonzero) as `cancel` writes it.
    pub(crate) fn lowest_terms(
        &mut self,
        ctx: &Ctx<'_>,
        ring: &mut Option<Ring>,
        numerator: &Polynomial,
        denominator: &Polynomial,
    ) -> Result<Expr, Error> {
        if ring.is_none() {
            *ring = Some(self.ring(ctx)?);
        }
        let ring = ring.as_mut().expect("set above");
        if self.imaginary.is_none()
            && let Some((top, bottom)) = self.reduce_cheaply(ring, numerator, denominator)?
        {
            let top_content = self.arithmetic.content(&top)?;
            let bottom_content = self.arithmetic.content(&bottom)?;
            let top_ring = self.to_ring(ring, &top, &top_content)?;
            let bottom_ring = self.to_ring(ring, &bottom, &bottom_content)?;
            return write_quotient(
                ctx,
                ring,
                (top_ring, &top_content),
                (bottom_ring, &bottom_content),
            );
        }
        let run = ctx.run();
        let top_content = self.arithmetic.content(numerator)?;
        let bottom_content = self.arithmetic.content(denominator)?;
        let mut top = self.to_ring(ring, numerator, &top_content)?;
        let mut bottom = self.to_ring(ring, denominator, &bottom_content)?;
        if !ring.factors.is_empty() {
            for factor in &ring.factors {
                if let Some(quotient) = exact_quotient(&top, factor, run)? {
                    top = quotient;
                    bottom = bottom.divide_exact(factor, run).map_err(from_polynomial)?;
                }
            }
            return write_quotient(ctx, ring, (top, &top_content), (bottom, &bottom_content));
        }
        let known = match &ring.irreducible {
            Some((tested, answer)) if tested == denominator => *answer,
            // In few variables the gcd is cheap, and the test costs more
            // than it saves (a reducible denominator fails it slowly).
            _ if occurring_variables(&bottom) < TESTED_VARIABLES => false,
            _ => {
                let answer = is_irreducible(&bottom, run)?;
                ring.irreducible = Some((denominator.clone(), answer));
                answer
            }
        };
        // An irreducible denominator shares no factor with the numerator
        // unless it divides it.
        let (top, bottom) = if known && !divides(&bottom, &top, run)? {
            (top, bottom)
        } else {
            let (_, top, bottom) = top.gcd(&bottom, run).map_err(from_polynomial)?;
            (top, bottom)
        };
        write_quotient(ctx, ring, (top, &top_content), (bottom, &bottom_content))
    }
}

fn exact_quotient(
    dividend: &MultivariateIntegerPolynomial,
    divisor: &MultivariateIntegerPolynomial,
    run: &verin_execution::Run,
) -> Result<Option<MultivariateIntegerPolynomial>, Error> {
    match dividend.divide_exact(divisor, run) {
        Ok(value) => Ok(Some(value)),
        Err(PolynomialError::NotDivisible) => Ok(None),
        Err(error) => Err(from_polynomial(error)),
    }
}

/// `(top_content / bottom_content) · top / bottom` as `cancel` writes it,
/// for coprime primitive `top` and `bottom`: `bottom`'s leading
/// coefficient positive.
fn write_quotient(
    ctx: &Ctx<'_>,
    ring: &Ring,
    (mut top, top_content): (MultivariateIntegerPolynomial, &Wide),
    (mut bottom, bottom_content): (MultivariateIntegerPolynomial, &Wide),
) -> Result<Expr, Error> {
    let run = ctx.run();
    if bottom
        .leading_term()
        .is_some_and(|(_, value)| value.is_negative())
    {
        top = top.negate();
        bottom = bottom.negate();
    }
    let scale = Rational::new(top_content.to_integer(), bottom_content.to_integer(), run)?;
    let mut factors = Vec::with_capacity(3);
    if scale != Rational::ONE {
        factors.push(ctx.rational(scale)?);
    }
    factors.push(ring_expression(ctx, ring, &top)?);
    let constant = bottom.total_degree().unwrap_or(0) == 0;
    if !constant || bottom.terms().first().is_some_and(|t| t.1 != Integer::ONE) {
        let expression = ring_expression(ctx, ring, &bottom)?;
        factors.push(ctx.power(expression, ctx.integer(Integer::from_i64(-1))?)?);
    }
    product(ctx, &factors)
}

impl Domain<'_> {
    /// Whether the domain is `ℚ[x]` for one variable `x` (no `ⅈ`), where
    /// polynomials vanish together exactly where their gcd does.
    pub(crate) fn is_univariate_rational(&self) -> bool {
        self.variables.len() == 1 && self.imaginary.is_none()
    }

    /// The primitive gcd of nonzero `polynomials` (`is_univariate_rational`),
    /// or `None` when it is constant.
    pub(crate) fn common_divisor(
        &self,
        ctx: &Ctx<'_>,
        polynomials: &[Polynomial],
    ) -> Result<Option<Expr>, Error> {
        let ring = self.ring(ctx)?;
        let run = ctx.run();
        let mut divisor: Option<MultivariateIntegerPolynomial> = None;
        for polynomial in polynomials {
            let content = self.arithmetic.content(polynomial)?;
            let next = self.to_ring(&ring, polynomial, &content)?;
            let combined = match divisor {
                None => next,
                Some(current) => current.gcd(&next, run).map_err(from_polynomial)?.0,
            };
            if combined.total_degree().unwrap_or(0) == 0 {
                return Ok(None);
            }
            divisor = Some(combined);
        }
        divisor
            .map(|divisor| ring_expression(ctx, &ring, &divisor))
            .transpose()
    }
}

/// The fewest variables a denominator needs before testing it for
/// irreducibility pays for itself (measured 2026-12-17: the test made
/// inverses of 6 × 6 matrices in `x`, `y`, `z`, and `ⅈ` 2–4% slower, and
/// solves of 3 × 3 matrices of symbols, with 6–9 variables per
/// denominator, 3.5–4.6 times faster).
const TESTED_VARIABLES: usize = 4;

/// How many variables occur in `p`.
fn occurring_variables(p: &MultivariateIntegerPolynomial) -> usize {
    (0..p.variable_count())
        .filter(|&variable| {
            p.terms()
                .iter()
                .any(|(monomial, _)| monomial.exponents()[variable] > 0)
        })
        .count()
}

fn ring_expression(
    ctx: &Ctx<'_>,
    ring: &Ring,
    polynomial: &MultivariateIntegerPolynomial,
) -> Result<Expr, Error> {
    let mut parts = Vec::with_capacity(polynomial.terms().len());
    let mut factors = Vec::with_capacity(ring.generators.len() + 1);
    // Repeated low powers are common in a large expanded polynomial.
    // Recording must still see each ordinary construction.
    let mut powers = if polynomial.terms().len() >= 8 && !ctx.recording() {
        vec![[None; 3]; ring.generators.len()]
    } else {
        Vec::new()
    };
    for (monomial, coefficient) in polynomial.terms() {
        ctx.check()?;
        factors.clear();
        if *coefficient != Integer::ONE {
            factors.push(ctx.integer(coefficient.clone())?);
        }
        for (slot, (&exponent, &(generator, _))) in monomial
            .exponents()
            .iter()
            .zip(&ring.generators)
            .enumerate()
        {
            match exponent {
                0 => {}
                1 => factors.push(generator),
                _ => {
                    let cached = powers
                        .get_mut(slot)
                        .and_then(|row| row.get_mut(exponent as usize - 2));
                    let value = match cached {
                        Some(&mut Some(value)) => value,
                        slot => {
                            let value = ctx.power(
                                generator,
                                ctx.integer(Integer::from_i64(i64::from(exponent)))?,
                            )?;
                            if let Some(slot) = slot {
                                *slot = Some(value);
                            }
                            value
                        }
                    };
                    factors.push(value);
                }
            }
        }
        parts.push(product(ctx, &factors)?);
    }
    match parts.as_slice() {
        [] => ctx.integer(Integer::ZERO),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Add, &parts),
    }
}

fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    match factors {
        [] => ctx.integer(Integer::ONE),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, factors),
    }
}
