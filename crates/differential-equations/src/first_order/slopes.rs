//! The equation solved for `y'`, factor by factor.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Truth};

use crate::build;
use crate::problem::{Equation, Family, Kind, Method, Solver};
use crate::services::{Root, zeros};

pub(super) struct Slopes {
    /// In `x` and `y`.
    pub(super) values: Vec<Root>,
    /// Curves where two slopes are equal, and zeros of factors without
    /// `y'`. Not all of them are solutions.
    pub(super) singular: Vec<Family>,
    /// Every slope is among the values, except where `∂F/∂y' = 0`.
    pub(super) complete: bool,
}

pub(super) fn slopes(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Slopes, Error> {
    let ctx = solver.ctx;
    let p = equation.highest();
    let mut slopes = Slopes {
        values: Vec::new(),
        singular: Vec::new(),
        complete: true,
    };
    let whole = build::rewritten(ctx, "together", equation.left)?;
    let whole = build::unguard(ctx, whole, &mut Vec::new())?;
    let whole = build::rewritten(ctx, "factor", whole)?;
    let whole = build::unguard(ctx, whole, &mut Vec::new())?;
    for factor in build::factors(ctx, whole)? {
        let factor = match build::arguments_of(ctx, factor, F::Power)? {
            Some(&[base, exponent]) if build::rational_value(ctx, exponent)?.is_some() => {
                if build::rational_value(ctx, exponent)?.is_some_and(|n| n.signum() < 0) {
                    // A factor in the denominator is never zero.
                    continue;
                }
                base
            }
            _ => factor,
        };
        if build::mentions(ctx, factor, p)? {
            of_factor(solver, equation, factor, &mut slopes)?;
        } else if build::mentions(ctx, factor, equation.y())? {
            add_curve(solver, equation, factor, &mut slopes.singular)?;
        }
    }
    slopes.complete &= !slopes.values.is_empty();
    Ok(slopes)
}

fn of_factor(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    factor: Expr,
    slopes: &mut Slopes,
) -> Result<(), Error> {
    let ctx = solver.ctx;
    let p = equation.highest();
    let always = build::truth(ctx, true)?;
    let steepness = build::derivative(ctx, factor, p)?;
    let steepness = build::unguard(ctx, steepness, &mut Vec::new())?;
    if !build::mentions(ctx, steepness, p)? {
        let zero = build::integer(ctx, 0)?;
        if let Some(rest) = build::substitute(ctx, factor, &[(p, zero)])? {
            let value = build::divide(ctx, build::negate(ctx, rest)?, steepness)?;
            let value = build::unguard(ctx, value, &mut Vec::new())?;
            slopes.values.push(Root {
                value,
                condition: always,
            });
            return Ok(());
        }
    }
    if equation.is_real(ctx)?
        && let Some(values) = binomial(solver, factor, p)?
    {
        slopes.values.extend(values);
        return Ok(());
    }
    let roots = solver.services.solve(ctx, factor, p)?;
    slopes.complete &= roots.complete && !roots.values.is_empty();
    for root in roots.values {
        let mut meeting = None;
        for part in build::conjuncts(ctx, root.condition)? {
            if let Some(&[a, b]) = build::arguments_of(ctx, part, F::Equal)?
                && (build::mentions(ctx, part, equation.y())?
                    || build::mentions(ctx, part, equation.x)?)
            {
                meeting = Some(build::subtract(ctx, a, b)?);
            }
        }
        match meeting {
            // Two roots are equal there, so that ∂F/∂y' = 0.
            Some(gap) => add_curve(solver, equation, gap, &mut slopes.singular)?,
            None => slopes.values.push(root),
        }
    }
    Ok(())
}

/// The real solutions of `c pⁿ + d = 0` for `n ≥ 3`.
fn binomial(solver: &Solver<'_, '_>, factor: Expr, p: Expr) -> Result<Option<Vec<Root>>, Error> {
    let ctx = solver.ctx;
    let (mut lead, mut exponent, mut rest) = (None, 0, Vec::new());
    for term in build::terms(ctx, build::rewritten(ctx, "expand", factor)?)? {
        if !build::mentions(ctx, term, p)? {
            rest.push(term);
            continue;
        }
        let mut coefficient = Vec::new();
        for part in build::factors(ctx, term)? {
            if !build::mentions(ctx, part, p)? {
                coefficient.push(part);
            } else if let Some(&[base, n]) = build::arguments_of(ctx, part, F::Power)?
                && base == p
                && let Some(n) = build::rational_value(ctx, n)?
                && n.is_integer()
                && let Some(n) = n.numerator().to_i64()
            {
                exponent = n;
            } else {
                return Ok(None);
            }
        }
        if lead.replace(build::multiply(ctx, &coefficient)?).is_some() {
            return Ok(None);
        }
    }
    let Some(lead) = lead.filter(|_| exponent >= 3) else {
        return Ok(None);
    };
    let value = build::divide(ctx, build::negate(ctx, build::add(ctx, &rest)?)?, lead)?;
    let value = build::unguard(ctx, value, &mut Vec::new())?;
    if !build::is_real(ctx, value)? {
        return Ok(None);
    }
    let degree = build::ratio(ctx, 1, exponent)?;
    let opposite = build::negate(ctx, value)?;
    let mut roots = vec![Root {
        value: ctx.power(value, degree)?,
        condition: build::nonnegative(ctx, value)?,
    }];
    // The other sign: of the value for an odd n, of the root for an even one.
    let other = if exponent % 2 == 0 { value } else { opposite };
    roots.push(Root {
        value: build::negate(ctx, ctx.power(other, degree)?)?,
        condition: build::nonnegative(ctx, other)?,
    });
    Ok(Some(roots))
}

/// The curves `e(x, y) = 0` that are found explicitly.
pub(super) fn add_curve(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    e: Expr,
    singular: &mut Vec<Family>,
) -> Result<(), Error> {
    let ctx = solver.ctx;
    if !build::mentions(ctx, e, equation.y())? {
        return Ok(());
    }
    for root in zeros(ctx, solver.services, e, equation.y())?.values {
        // Real for no x: √(-4 (x - 1)²).
        let mut is_empty = false;
        for part in build::conjuncts(ctx, root.condition)? {
            // At single points only.
            is_empty = is_empty
                || build::arguments_of(ctx, part, F::Equal)?.is_some()
                    && build::mentions(ctx, part, equation.x)?;
            let part = with_factors(ctx, part)?;
            let fails = build::negation(ctx, part)?;
            is_empty = is_empty || solver.services.always(ctx, fails)? == Truth::True;
        }
        if is_empty {
            continue;
        }
        singular.push(
            Family::explicit(root.value, &[], Kind::Singular, Method::Discriminant)
                .with_conditions(&[root.condition]),
        );
    }
    Ok(())
}

/// A bound on `e` as one on its factors, where a square shows.
fn with_factors(ctx: &Ctx<'_>, condition: Expr) -> Result<Expr, Error> {
    for relation in [F::Greater, F::GreaterOrEqual, F::Less, F::LessOrEqual] {
        if let Some(&[a, b]) = build::arguments_of(ctx, condition, relation)? {
            let gap = build::rewritten(ctx, "factor", build::subtract(ctx, a, b)?)?;
            let gap = build::unguard(ctx, gap, &mut Vec::new())?;
            return ctx.construct_builtin(relation, &[gap, build::integer(ctx, 0)?]);
        }
    }
    Ok(condition)
}
