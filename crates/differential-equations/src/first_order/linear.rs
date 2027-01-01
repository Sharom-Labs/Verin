//! `y' = a(x) y + b(x)`, and Bernoulli's `y' = a(x) y + b(x) yⁿ`.

use verin_kernel::{BuiltinFunction as F, Error, Expr, Rational};

use super::{Branch, complete_if_real, not_applicable};
use crate::build;
use crate::check::{self, Verdict};
use crate::field::{FunctionField, ParameterField};
use crate::problem::{Equation, Family, Found, Kind, Method, Relation, Solver};
use crate::reading::{self, Reader};

/// `exp(∫ a)`: as powers and an exponential for a rational `a`, so that no
/// logarithm of a negative value is left.
pub(super) fn integrating_exponential(
    solver: &Solver<'_, '_>,
    x: Expr,
    a: Expr,
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let a = build::unguard(ctx, a, &mut Vec::new())?;
    if let Some(parameters) = reading::parameters(ctx, x, &[a])? {
        let k = ParameterField::new(ctx, parameters.expressions.len());
        let f = FunctionField::new(&k);
        let reader = Reader::new(&f, x, &parameters)?;
        let a = reader.read(a)?;
        return reader.exponential_of_integral(solver.services, &a, &k.rational(&Rational::ONE));
    }
    let integral = solver.services.integrate(ctx, a, x)?;
    build::exponential(ctx, integral)
}

/// The solution `μ (C + ∫ b/μ)` of `y' = a y + b`, `μ = exp(∫ a)`.
pub(super) fn linear_solution(
    solver: &Solver<'_, '_>,
    x: Expr,
    a: Expr,
    b: Expr,
    constant: Expr,
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let scale = integrating_exponential(solver, x, a)?;
    if build::is_zero(ctx, b)? {
        return build::multiply(ctx, &[constant, scale]);
    }
    let integrand = build::rewritten(ctx, "cancel", build::divide(ctx, b, scale)?)?;
    let integrand = build::unguard(ctx, integrand, &mut Vec::new())?;
    let inner = solver.antiderivative(integrand, x)?;
    let sum = build::add(ctx, &[constant, inner])?;
    build::multiply(ctx, &[scale, sum])
}

pub(super) fn linear(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let a = build::derivative(ctx, branch.slope, y)?;
    let a = build::rewritten(ctx, "cancel", a)?;
    if build::mentions(ctx, a, y)? {
        return not_applicable();
    }
    let zero = build::integer(ctx, 0)?;
    let Some(b) = build::substitute(ctx, branch.slope, &[(y, zero)])? else {
        return not_applicable();
    };
    // sign(y) has the derivative 0 wherever it has one.
    let line = build::add(ctx, &[build::multiply(ctx, &[a, y])?, b])?;
    if !solver.is_zero(build::subtract(ctx, branch.slope, line)?)? {
        return not_applicable();
    }
    let constant = solver.symbol(branch.real)?;
    let value = linear_solution(solver, x, a, b, constant)?;
    let family = Family::explicit(value, &[constant], Kind::General, Method::LinearFirstOrder);
    // (y/μ)' = b/μ is equivalent to the equation, so nothing is lost.
    complete_if_real(solver, branch.real, value, &[], vec![family], Vec::new())
}

/// `coefficient · yⁿ`.
struct Term {
    coefficient: Expr,
    exponent: Expr,
}

/// The terms of `e` as multiples of powers of `y`, those with equal
/// exponents together; `None` when a part depends on `y` otherwise.
fn powers_of(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    e: Expr,
) -> Result<Option<Vec<Term>>, Error> {
    let ctx = solver.ctx;
    let y = equation.y();
    let (above, below) = super::exact::over(solver, e)?;
    let mut shared = Vec::new();
    for factor in build::factors(ctx, build::rewritten(ctx, "factor", below)?)? {
        shared.push(build::power(ctx, factor, -1)?);
    }
    let mut terms: Vec<Term> = Vec::new();
    for term in build::terms(ctx, build::rewritten(ctx, "expand", above)?)? {
        let (mut coefficient, mut exponents) = (Vec::new(), Vec::new());
        let mut factors = build::factors(ctx, term)?;
        factors.extend_from_slice(&shared);
        for factor in factors {
            if factor == y {
                exponents.push(build::integer(ctx, 1)?);
            } else if !build::mentions(ctx, factor, y)? {
                coefficient.push(factor);
            } else if let Some(&[base, exponent]) = build::arguments_of(ctx, factor, F::Power)?
                && base == y
                && !build::mentions(ctx, exponent, y)?
                && !build::mentions(ctx, exponent, equation.x)?
            {
                exponents.push(exponent);
            } else {
                return Ok(None);
            }
        }
        let coefficient = build::multiply(ctx, &coefficient)?;
        let exponent = build::add(ctx, &exponents)?;
        match terms.iter_mut().find(|known| known.exponent == exponent) {
            Some(known) => {
                known.coefficient = build::add(ctx, &[known.coefficient, coefficient])?;
            }
            None => terms.push(Term {
                coefficient,
                exponent,
            }),
        }
    }
    Ok(Some(terms))
}

/// With `u = y^(1 - n)`, `u' = (1 - n)(a u + b)`.
pub(super) fn bernoulli(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let Some(terms) = powers_of(solver, branch.equation, branch.slope)? else {
        return not_applicable();
    };
    let one = build::integer(ctx, 1)?;
    let zero = build::integer(ctx, 0)?;
    let (mut a, mut other) = (zero, None);
    for term in terms {
        if term.exponent == one {
            a = term.coefficient;
        } else if other.replace(term).is_some() {
            return not_applicable();
        }
    }
    let Some(Term {
        coefficient: b,
        exponent: n,
    }) = other
    else {
        return not_applicable();
    };
    let power = build::subtract(ctx, one, n)?;
    let constant = solver.symbol(branch.real)?;
    let u = linear_solution(
        solver,
        x,
        build::multiply(ctx, &[power, a])?,
        build::multiply(ctx, &[power, b])?,
        constant,
    )?;
    // y^(1 - n) = u(x) holds on every branch of the power.
    let relation = build::subtract(ctx, ctx.power(y, power)?, u)?;
    let mut families = Vec::new();
    let inverse = ctx.power(power, build::integer(ctx, -1)?)?;
    let mut explicit = vec![ctx.power(u, inverse)?];
    let value = build::rational_value(ctx, power)?;
    if let Some(m) = value.as_ref().filter(|m| m.is_integer()) {
        // The real solutions of y^m = u: both signs for an even m, and
        // -(-u)^(1/m) where u < 0 for an odd one.
        let is_even = m.numerator().to_i64().is_some_and(|m| m % 2 == 0);
        if is_even {
            explicit.push(build::negate(ctx, explicit[0])?);
        } else if inverse != power {
            let turned = ctx.power(build::negate(ctx, u)?, inverse)?;
            explicit.push(build::negate(ctx, turned)?);
        }
    }
    for value in explicit {
        families.push(Family::explicit(
            value,
            &[constant],
            Kind::General,
            Method::Bernoulli,
        ));
    }
    // For other powers, or where the check fails, the relation itself.
    let mut is_explicit = value.as_ref().is_some_and(|m| m.is_integer());
    for family in &families {
        is_explicit = is_explicit
            && matches!(
                check::verify(solver, branch.equation, family)?,
                Verdict::Holds(_)
            );
    }
    if !is_explicit {
        families.push(Family::new(
            Relation::Implicit(relation),
            &[constant],
            Kind::General,
            Method::Bernoulli,
        ));
    }
    // Dividing by yⁿ loses y = 0, a solution where yⁿ is zero there. Others
    // can reach it where yⁿ has no bounded derivative, for 0 < n < 1.
    let exponent = build::rational_value(ctx, n)?;
    let nonzero = match value.as_ref() {
        Some(m) if m.signum() < 0 || exponent.as_ref().is_some_and(|n| n.signum() < 0) => {
            Vec::new()
        }
        _ => vec![y],
    };
    if exponent.is_some_and(|n| n.signum() > 0) {
        families.push(Family::explicit(
            zero,
            &[],
            Kind::Singular,
            Method::Bernoulli,
        ));
    }
    complete_if_real(solver, branch.real, u, &[], families, nonzero)
}
