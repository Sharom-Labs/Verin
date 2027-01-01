//! Integrals `∫ exp(-λ·p(t))·q(t) dt` for a large real parameter `λ`:
//! Watson's lemma (`p(t) = t`) and Laplace's method, with the hypotheses
//! checked.
//!
//! Theorem (A. Erdélyi, *Asymptotic Expansions*, 1956, section 2.4; F. W.
//! J. Olver, *Asymptotics and Special Functions*, 1974, chapter 3, theorem
//! 8.1; DLMF 2.3.15). Let `p` have its smallest value on the interval at the
//! end `t₀` only, and stay above it by a fixed amount away from `t₀`; near
//! `t₀`, with `s = |t - t₀|`, let `p(t) - p(t₀) = sᵐ·r(s)`, `r(0) > 0`, and
//! `q(t) = s^α·a(s)`, `α > -1`, with `r`, `a` analytic; and let the integral
//! converge absolutely for a large `λ`. Then
//!
//! `∫ ~ exp(-λ·p(t₀))·Σ cₖ·Γ(eₖ)/m·(r(0)·λ)^(-eₖ)`, `eₖ = (k + α + 1)/m`,
//! `cₖ = [sᵏ] a(s)·(r(s)/r(0))^(-eₖ)`,
//!
//! the coefficient by Lagrange's inversion of `u = s·(r/r(0))^(1/m)`. An
//! interior minimum is the end of two intervals.
//!
//! Here `p` is a polynomial over the rationals, and `q` a quotient of
//! polynomials times fractional powers of polynomials. That `t₀` is the only
//! minimum is the statement that `r` has no root on the interval, decided
//! by Sturm's theorem; so is that `q` has no pole. Everything else is
//! refused, and nothing is assumed silently.

mod reading;
mod series;
mod sides;

use verin_kernel::{Ctx, Error, Expr, NodeView, Rational};

use super::constants::{self, whole};
use crate::derivative::named::Named;
use crate::limit::outcome::is_fatal;
use crate::multivariable_limit::polynomial::Refusal;
use reading::{Integrand, read};
use sides::Side;

/// Terms that may be asked for.
pub const LARGEST_COUNT: usize = 30;

/// `∫_from^to integrand d(variable)`, `None` for an infinite end, as
/// `parameter → +∞`.
#[derive(Clone, Debug)]
pub struct ParameterIntegral {
    pub integrand: Expr,
    pub variable: Expr,
    pub from: Option<Rational>,
    pub to: Option<Rational>,
    pub parameter: Expr,
}

#[derive(Clone, Debug)]
pub struct IntegralExpansion {
    /// Terms in `λ`, from the largest to the smallest, each with its factor
    /// `exp(-λ·p(t₀))`.
    pub terms: Vec<Expr>,
    /// The integral minus the terms is `O` of this.
    pub remainder: Expr,
    /// Of the coefficients only, not of `terms` and `remainder`.
    pub certificate: Certificate,
}

/// What [`verify`] reads: the minimum, and the rational coefficients of
/// each side of it. Nothing of the written terms is in it, so a certificate
/// that holds says only that these coefficients belong to the integral.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    /// `t₀`, the only place where the exponent is largest.
    pub minimum: Rational,
    /// `m`.
    pub order: u32,
    /// `cₖ` for `k = 0, 1, …`, for the side above `t₀` and the one below.
    pub sides: Vec<(i64, Vec<Rational>)>,
}

#[derive(Clone, Debug)]
pub enum Answer {
    Expansion(Box<IntegralExpansion>),
    Incomplete { reason: String },
}

/// The first `count` nonzero terms of the integral for `λ → +∞`.
pub fn integral_expansion(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    count: usize,
) -> Result<Answer, Error> {
    for (name, symbol) in [
        ("variable", integral.variable),
        ("parameter", integral.parameter),
    ] {
        if !matches!(ctx.view(symbol)?, NodeView::Symbol(_)) {
            return Err(crate::invalid(name, format!("the {name} must be a symbol")));
        }
    }
    if integral.variable == integral.parameter {
        return Err(crate::invalid(
            "parameter",
            "the parameter must differ from the variable of integration",
        ));
    }
    if count == 0 || count > LARGEST_COUNT {
        return Err(crate::invalid(
            "terms",
            format!("the number of terms must be from 1 to {LARGEST_COUNT}"),
        ));
    }
    if let (Some(from), Some(to)) = (&integral.from, &integral.to)
        && from >= to
    {
        return Err(crate::invalid(
            "to",
            "the upper end of the integral must be above the lower one",
        ));
    }
    match expand(ctx, integral, count) {
        Ok(expansion) => Ok(Answer::Expansion(Box::new(expansion))),
        Err(Refusal::Unsupported(reason)) => Ok(Answer::Incomplete {
            reason: reason.into(),
        }),
        Err(Refusal::Error(error)) if is_fatal(&error) => Err(error),
        Err(Refusal::Error(error)) => Ok(Answer::Incomplete {
            reason: error.message,
        }),
    }
}

fn expand(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    count: usize,
) -> Result<IntegralExpansion, Refusal> {
    let integrand = read(ctx, integral)?;
    let (minimum, sides) = sides::minimum(ctx, integral, &integrand)?;
    let first = &sides[0];
    // Both sides of an interior minimum have the same m, r(0), α = 0, and
    // constant factor: r₋(0) = (-1)ᵐ·r₊(0), and m is even.
    let (order, scale, singular) = (first.order, first.scale.clone(), first.singular.clone());
    let same = sides.iter().all(|side| {
        side.order == order
            && side.scale == scale
            && side.singular == singular
            && side.factor == first.factor
    });
    if !same {
        return Err(Refusal::Unsupported(
            "an integrand that is not alike on both sides of the minimum",
        ));
    }
    // Odd terms cancel at an interior minimum, so up to twice as many, and
    // more where the integrand has gaps.
    let length = 4 * count + 12;
    let mut coefficients = Vec::with_capacity(sides.len());
    for side in &sides {
        coefficients.push(side.coefficients(ctx, length)?);
    }
    let run = ctx.run();
    let front = exponential_factor(ctx, integral, &integrand, &minimum)?;
    let mut terms = Vec::with_capacity(count);
    let mut remainder = None;
    for k in 0..length {
        let mut c = Rational::ZERO;
        for side in &coefficients {
            c = c.add(&side[k], run)?;
        }
        let exponent = first.exponent(ctx, k)?;
        let last = k + 1 == length;
        if c.is_zero() && !last {
            continue;
        }
        let power = constants::power(ctx, integral.parameter, &exponent.negate())?;
        if terms.len() == count || last {
            remainder = Some(constants::multiply(ctx, &[front, power])?);
            break;
        }
        // c·Γ(e)/m·(r(0)·λ)^(-e), with λ > 0.
        let gamma = Named::GammaFunction.call(ctx, &[ctx.rational(exponent.clone())?])?;
        let c = c
            .divide(&whole(i64::from(order)), run)
            .map_err(Error::from)?;
        let scaled = constants::power(ctx, ctx.rational(scale.clone())?, &exponent.negate())?;
        terms.push(constants::multiply(
            ctx,
            &[ctx.rational(c)?, first.factor, gamma, scaled, power, front],
        )?);
    }
    let Some(remainder) = remainder else {
        return Err(Refusal::Unsupported("no term of the expansion was found"));
    };
    Ok(IntegralExpansion {
        terms,
        remainder,
        certificate: Certificate {
            minimum,
            order,
            sides: sides
                .iter()
                .map(|side| side.direction)
                .zip(coefficients)
                .collect(),
        },
    })
}

/// `exp(-λ·p(t₀))`.
fn exponential_factor(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    integrand: &Integrand,
    minimum: &Rational,
) -> Result<Expr, Refusal> {
    let value = sides::local(ctx, &integrand.phase, minimum, 1)?.at_zero();
    let exponent = constants::scaled(ctx, &value.negate(), integral.parameter)?;
    Ok(constants::exponential(ctx, exponent)?)
}

/// Checks the hypotheses and the coefficients `cₖ` from the integral alone.
/// It doesn't check [`IntegralExpansion::terms`] or the remainder, which are
/// written from the coefficients by the theorem above, and it doesn't prove
/// that theorem.
///
/// The hypotheses are decided again at the stated minimum, without the
/// search for it. The coefficients are checked by substitution, not by the
/// formula that gave them: with `u = s·(r/r(0))^(1/m)`,
/// `Σ cₖ·uᵏ⁺ᵅ·du/ds = s^α·a(s)` up to the last power computed.
///
/// In Lean: the theorem for a monomial phase is
/// `Real.integral_rpow_mul_exp_neg_mul_rpow`; Watson's lemma itself and the
/// change of variables are not in Mathlib yet.
pub fn verify(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    certificate: &Certificate,
) -> Result<bool, Error> {
    match verify_coefficients(ctx, integral, certificate) {
        Ok(holds) => Ok(holds),
        Err(Refusal::Unsupported(_)) => Ok(false),
        Err(Refusal::Error(error)) => Err(error),
    }
}

fn verify_coefficients(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    certificate: &Certificate,
) -> Result<bool, Refusal> {
    let integrand = read(ctx, integral)?;
    let Some(sides) = sides::at(ctx, integral, &integrand, &certificate.minimum)? else {
        return Ok(false);
    };
    if sides.len() != certificate.sides.len() {
        return Ok(false);
    }
    for (side, (direction, coefficients)) in sides.iter().zip(&certificate.sides) {
        if side.direction != *direction
            || side.order != certificate.order
            || coefficients.is_empty()
            || !substitutes_back(ctx, side, coefficients)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn substitutes_back(
    ctx: &Ctx<'_>,
    side: &Side,
    coefficients: &[Rational],
) -> Result<bool, Refusal> {
    let run = ctx.run();
    let length = coefficients.len();
    let order = whole(i64::from(side.order));
    let root = order.reciprocal().map_err(Error::from)?;
    // u/s = (r/r(0))^(1/m), and its m-th power is r/r(0) again.
    let stretch = series::power(ctx, &side.phase_series(ctx, length)?, &root, length)?;
    let mut raised = series::one(length);
    for _ in 0..side.order {
        raised = series::product(ctx, &raised, &stretch, length)?;
    }
    if raised != side.phase_series(ctx, length)? {
        return Ok(false);
    }
    // du/ds = stretch + s·stretch′
    let mut slope = Vec::with_capacity(length);
    for (k, value) in stretch.iter().enumerate() {
        slope.push(value.multiply(&whole(k as i64 + 1), run)?);
    }
    // uᵅ/sᵅ = stretch^α
    let twist = series::power(ctx, &stretch, &side.singular, length)?;
    let mut factor = series::product(ctx, &slope, &twist, length)?;
    let mut total = vec![Rational::ZERO; length];
    for (k, c) in coefficients.iter().enumerate() {
        // factor = (u/s)ᵏ·slope·twist, and the term is sᵏ·factor.
        for (index, value) in factor.iter().enumerate().take(length - k) {
            total[k + index] = total[k + index].add(&value.multiply(c, run)?, run)?;
        }
        factor = series::product(ctx, &factor, &stretch, length)?;
    }
    Ok(total == side.amplitude_series(ctx, length)?)
}
