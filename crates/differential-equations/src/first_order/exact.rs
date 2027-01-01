//! `M(x, y) + N(x, y) y' = 0` with a potential `Φ`, `Φ_x = μ M` and
//! `Φ_y = μ N`, for an integrating factor `μ` of a simple form.

use verin_kernel::{BuiltinFunction as F, Error, Expr, Truth};

use super::{Branch, found, not_applicable, not_found};
use crate::build;
use crate::pieces;
use crate::problem::{Candidates, Family, Found, Kind, Method, Relation, Solver};

/// The numerator and denominator of a product, by the signs of its
/// exponents.
pub(super) fn over(solver: &Solver<'_, '_>, e: Expr) -> Result<(Expr, Expr), Error> {
    let ctx = solver.ctx;
    let (mut above, mut below) = (Vec::new(), Vec::new());
    for factor in build::factors(ctx, build::rewritten(ctx, "together", e)?)? {
        if let Some(&[base, exponent]) = build::arguments_of(ctx, factor, F::Power)?
            && build::rational_value(ctx, exponent)?.is_some_and(|value| value.signum() < 0)
        {
            below.push(ctx.power(base, build::negate(ctx, exponent)?)?);
        } else {
            above.push(factor);
        }
    }
    Ok((build::multiply(ctx, &above)?, build::multiply(ctx, &below)?))
}

/// `Φ` with `Φ_x = m` and `Φ_y = n` for an exact pair, or `None` when an
/// integral does not separate.
pub(super) fn potential(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    m: Expr,
    n: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    // Either order of integration may be the easy one.
    for (first, second, one, other) in [(m, n, x, y), (n, m, y, x)] {
        let mut ignored = Vec::new();
        let part = solver.services.integrate(ctx, first, one)?;
        let part = build::unguard(ctx, part, &mut ignored)?;
        if !verin_rewriting::is_complete(ctx, part)? {
            continue;
        }
        let covered = build::derivative(ctx, part, other)?;
        let rest = build::subtract(ctx, second, covered)?;
        let rest = solver.services.simplify(ctx, rest)?;
        let rest = build::unguard(ctx, rest, &mut ignored)?;
        if build::mentions(ctx, rest, one)? {
            continue;
        }
        let rest = solver.services.integrate(ctx, rest, other)?;
        let rest = build::unguard(ctx, rest, &mut ignored)?;
        return build::add(ctx, &[part, rest]).map(Some);
    }
    Ok(None)
}

/// The families of `Φ(x, y) = C`.
pub(super) fn level_sets(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    potential: Expr,
    nonzero: Vec<Expr>,
    method: Method,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let constant = solver.symbol(branch.real)?;
    let (mut families, mut all) = (Vec::new(), true);
    for (potential, case) in pieces::cases(solver, branch.equation, potential)? {
        let relation = build::subtract(ctx, potential, constant)?;
        let roots = solver.services.solve(ctx, relation, branch.y())?;
        let (explicit, no_loss) = super::families_of_roots(
            solver,
            branch.equation,
            &roots.values,
            constant,
            method,
            &|value| Ok(Some(value)),
        )?;
        all = all
            && no_loss
            && (!branch.real || build::is_real_where(ctx, potential, &case)?);
        let has_implicit = !roots.complete || explicit.is_empty();
        families.extend(explicit.into_iter().map(|family| family.in_case(&case)));
        if has_implicit {
            families.push(
                Family::new(
                    Relation::Implicit(relation),
                    &[constant],
                    Kind::General,
                    method,
                )
                .in_case(&case),
            );
        }
    }
    found(if all {
        Candidates::complete(families, nonzero)
    } else {
        Candidates::of(families)
    })
}

/// `μ` for the pair, and whether it is not simply one.
fn integrating_factor(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    m: Expr,
    n: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    // (μ M)_y = (μ N)_x.
    let gap = build::subtract(
        ctx,
        build::derivative(ctx, m, y)?,
        build::derivative(ctx, n, x)?,
    )?;
    if solver.is_zero(gap)? {
        return build::integer(ctx, 1).map(Some);
    }
    let ratio = |above: Expr, below: Expr| -> Result<Expr, Error> {
        let quotient = build::divide(ctx, above, below)?;
        let mut guards = Vec::new();
        build::unguard(ctx, solver.services.simplify(ctx, quotient)?, &mut guards)
    };
    let exponential = |rate: Expr, variable: Expr| -> Result<Expr, Error> {
        super::linear::integrating_exponential(solver, variable, rate)
    };
    // μ(x): μ'/μ = (M_y - N_x)/N.
    let rate = ratio(gap, n)?;
    if !build::mentions(ctx, rate, y)? {
        return exponential(rate, x).map(Some);
    }
    // μ(y): μ'/μ = -(M_y - N_x)/M.
    if !build::is_zero(ctx, m)? {
        let rate = ratio(build::negate(ctx, gap)?, m)?;
        if !build::mentions(ctx, rate, x)? {
            return exponential(rate, y).map(Some);
        }
    }
    // μ(z) for z = x y: μ'/μ = (M_y - N_x)/(y N - x M).
    let below = build::subtract(
        ctx,
        build::multiply(ctx, &[y, n])?,
        build::multiply(ctx, &[x, m])?,
    )?;
    if !solver.is_zero(below)? {
        let z = solver.symbol(branch.real)?;
        let rate = ratio(gap, below)?;
        let other = build::divide(ctx, z, x)?;
        if let Some(rate) = build::substitute(ctx, rate, &[(y, other)])? {
            let mut guards = Vec::new();
            let rate = solver.services.simplify(ctx, rate)?;
            let rate = build::unguard(ctx, rate, &mut guards)?;
            if !build::mentions(ctx, rate, x)? {
                let factor = exponential(rate, z)?;
                let product = build::multiply(ctx, &[x, y])?;
                return build::substitute(ctx, factor, &[(z, product)]);
            }
        }
    }
    monomial_factor(solver, branch, m, n, gap)
}

/// `μ = xᵃ yᵇ`: `a N/x - b M/y = M_y - N_x`, two values of which determine
/// `a` and `b`.
fn monomial_factor(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    m: Expr,
    n: Expr,
    gap: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let u = build::divide(ctx, n, x)?;
    let v = build::divide(ctx, build::negate(ctx, m)?, y)?;
    let at = |px: i64, py: i64| -> Result<Option<[Expr; 3]>, Error> {
        let point = [(x, build::integer(ctx, px)?), (y, build::integer(ctx, py)?)];
        let mut values = Vec::with_capacity(3);
        for e in [u, v, gap] {
            let Some(value) = build::substitute(ctx, e, &point)? else {
                return Ok(None);
            };
            values.push(value);
        }
        Ok(Some([values[0], values[1], values[2]]))
    };
    let determinant = |a: Expr, b: Expr, c: Expr, d: Expr| -> Result<Expr, Error> {
        build::subtract(
            ctx,
            build::multiply(ctx, &[a, d])?,
            build::multiply(ctx, &[b, c])?,
        )
    };
    for (first, second) in [((1, 1), (2, 1)), ((1, 2), (2, 3)), ((2, 3), (3, 5))] {
        let (Some([u1, v1, g1]), Some([u2, v2, g2])) =
            (at(first.0, first.1)?, at(second.0, second.1)?)
        else {
            continue;
        };
        let below = determinant(u1, v1, u2, v2)?;
        if solver.services.is_zero(ctx, below)? != Truth::False {
            continue;
        }
        let simplify = |above: Expr| -> Result<Expr, Error> {
            let mut guards = Vec::new();
            let value = build::divide(ctx, above, below)?;
            build::unguard(ctx, solver.services.simplify(ctx, value)?, &mut guards)
        };
        let a = simplify(determinant(g1, v1, g2, v2)?)?;
        let b = simplify(determinant(u1, g1, u2, g2)?)?;
        let sum = build::add(
            ctx,
            &[
                build::multiply(ctx, &[a, u])?,
                build::multiply(ctx, &[b, v])?,
                build::negate(ctx, gap)?,
            ],
        )?;
        if solver.is_zero(sum)? {
            return build::multiply(ctx, &[ctx.power(x, a)?, ctx.power(y, b)?]).map(Some);
        }
        return Ok(None);
    }
    Ok(None)
}

pub(super) fn exact(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let mut pairs = Vec::new();
    // The equation as given may be exact where its solved form is not.
    let equation = branch.equation;
    let slope = build::derivative(ctx, equation.left, equation.highest())?;
    let zero = build::integer(ctx, 0)?;
    if !build::mentions(ctx, slope, equation.highest())?
        && let Some(rest) = build::substitute(ctx, equation.left, &[(equation.highest(), zero)])?
    {
        pairs.push((rest, slope));
    }
    let (above, below) = over(solver, branch.slope)?;
    pairs.push((build::negate(ctx, above)?, below));

    let mut had_factor = false;
    for (m, n) in pairs {
        let Some(factor) = integrating_factor(solver, branch, m, n)? else {
            continue;
        };
        had_factor = true;
        let simplify = |e: Expr| -> Result<Expr, Error> {
            let mut guards = Vec::new();
            let product = build::multiply(ctx, &[factor, e])?;
            build::unguard(ctx, solver.services.simplify(ctx, product)?, &mut guards)
        };
        let plain = factor == build::integer(ctx, 1)?;
        let (m, n) = if plain {
            (m, n)
        } else {
            (simplify(m)?, simplify(n)?)
        };
        let Some(potential) = potential(solver, branch, m, n)? else {
            continue;
        };
        let (method, nonzero) = if plain {
            (Method::Exact, Vec::new())
        } else {
            // Nothing is lost where the factor is finite.
            (
                Method::IntegratingFactor,
                vec![build::power(ctx, factor, -1)?],
            )
        };
        return level_sets(solver, branch, potential, nonzero, method);
    }
    if had_factor {
        return not_found("the potential's integral was not found");
    }
    not_applicable()
}
