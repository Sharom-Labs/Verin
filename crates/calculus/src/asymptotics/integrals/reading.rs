//! An integrand as `exp(-λ·p(t))·N(t)/D(t)·Π bᵢ(t)^eᵢ`.

use verin_kernel::{BuiltinFunction as F, Ctx, Expr, Rational};

use super::ParameterIntegral;
use crate::asymptotics::arguments_of;
use crate::asymptotics::constants;
use crate::multivariable_limit::polynomial::{self, Fraction, Polynomial, Refusal, whole};

pub(super) struct Integrand {
    /// `p`.
    pub(super) phase: Polynomial,
    /// `N/D`.
    pub(super) quotient: Fraction,
    /// `(bᵢ, eᵢ)`, the exponents not integers.
    pub(super) powers: Vec<(Polynomial, Rational)>,
}

const SHAPE: &str = "only exp(-λ·p(t)) times quotients and fractional powers of polynomials in t \
                     with rational coefficients is read";

pub(super) fn read(ctx: &Ctx<'_>, integral: &ParameterIntegral) -> Result<Integrand, Refusal> {
    let mut integrand = Integrand {
        phase: Polynomial::zero(1),
        quotient: Fraction {
            numerator: Polynomial::constant(1, Rational::ONE),
            denominator: Polynomial::constant(1, Rational::ONE),
        },
        powers: Vec::new(),
    };
    let factors = match arguments_of(ctx, integral.integrand, F::Multiply)? {
        Some(factors) => factors,
        None => std::slice::from_ref(&integral.integrand),
    };
    for &factor in factors {
        ctx.check()?;
        if let Some(&[exponent]) = arguments_of(ctx, factor, F::Exp)? {
            let phase = phase(ctx, exponent, integral)?;
            integrand.phase = integrand.phase.add(&phase, ctx)?;
            continue;
        }
        if ctx.has_free_symbol(factor, integral.parameter)? {
            return Err(Refusal::Unsupported(SHAPE));
        }
        if let Some((base, exponent)) = fractional_power(ctx, factor)? {
            let base = polynomial_in(ctx, base, integral.variable)?;
            integrand.powers.push((base, exponent));
            continue;
        }
        let point = [(integral.variable, Rational::ZERO)];
        let read = polynomial::read(ctx, factor, &point, 0)?;
        integrand.quotient = Fraction {
            numerator: integrand
                .quotient
                .numerator
                .multiply(&read.numerator, ctx)?,
            denominator: integrand
                .quotient
                .denominator
                .multiply(&read.denominator, ctx)?,
        };
    }
    if integrand.phase.is_zero() {
        return Err(Refusal::Unsupported(
            "the integrand has no exponential with the parameter",
        ));
    }
    if integrand.quotient.denominator.is_zero() {
        return Err(Refusal::Unsupported("the integrand divides by zero"));
    }
    Ok(integrand)
}

fn fractional_power(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, Rational)>, Refusal> {
    if let Some(&[base]) = arguments_of(ctx, e, F::Sqrt)? {
        return Ok(Some((base, constants::ratio(1, 2)?)));
    }
    let Some(&[base, exponent]) = arguments_of(ctx, e, F::Power)? else {
        return Ok(None);
    };
    let Some(exponent) = constants::rational_value(ctx, exponent)? else {
        return Ok(None);
    };
    if !exponent.is_integer() {
        return Ok(Some((base, exponent)));
    }
    // (√b)ⁿ
    Ok(match arguments_of(ctx, base, F::Sqrt)? {
        Some(&[inside]) => {
            let half = constants::ratio(1, 2)?;
            Some((inside, exponent.multiply(&half, ctx.run())?))
        }
        _ => None,
    })
}

/// A fraction whose denominator is a number, as a polynomial.
fn polynomial_of(ctx: &Ctx<'_>, fraction: Fraction) -> Result<Polynomial, Refusal> {
    let constant = fraction.denominator.at_zero();
    if constant.is_zero() || fraction.denominator.terms.len() != 1 {
        return Err(Refusal::Unsupported(SHAPE));
    }
    let inverse = constant.reciprocal().map_err(verin_kernel::Error::from)?;
    fraction.numerator.scale(&inverse, ctx)
}

fn polynomial_in(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<Polynomial, Refusal> {
    let fraction = polynomial::read(ctx, e, &[(variable, Rational::ZERO)], 0)?;
    polynomial_of(ctx, fraction)
}

/// `p` from the exponent `-λ·p(t)`.
fn phase(
    ctx: &Ctx<'_>,
    exponent: Expr,
    integral: &ParameterIntegral,
) -> Result<Polynomial, Refusal> {
    let point = [
        (integral.variable, Rational::ZERO),
        (integral.parameter, Rational::ZERO),
    ];
    let exponent = polynomial_of(ctx, polynomial::read(ctx, exponent, &point, 0)?)?;
    let mut phase = Polynomial::zero(1);
    for (exponents, value) in &exponent.terms {
        if exponents[1] != 1 {
            return Err(Refusal::Unsupported(
                "the exponent is not the parameter times a polynomial",
            ));
        }
        let term = Polynomial::term(vec![exponents[0]], value.multiply(&whole(-1), ctx.run())?);
        phase = phase.add(&term, ctx)?;
    }
    Ok(phase)
}
