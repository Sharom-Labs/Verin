//! Exact equations of order two: `F = dΦ(x, y, y')/dx`.

use verin_kernel::{Error, Expr};

use super::{Slope, integrate_slopes};
use crate::build;
use crate::problem::{Equation, Found, Kind, Method, Outcome, Solver};

/// For `F = A(x, y, p) y'' + B(x, y, p)`: `Φ = ∫ A dp + h(x, y)`, where
/// `h_x + p h_y = B - G_x - p G_y` for `G = ∫ A dp` must be linear in `p`
/// and `h` must exist.
pub(super) fn first_integral(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let &[y, p, second] = equation.jets.as_slice() else {
        return Ok(Err(Outcome::NotApplicable));
    };
    let x = equation.x;
    let lead = build::derivative(ctx, equation.left, second)?;
    if build::mentions(ctx, lead, second)? {
        return Ok(Err(Outcome::NotApplicable));
    }
    let zero = build::integer(ctx, 0)?;
    let Some(rest) = build::substitute(ctx, equation.left, &[(second, zero)])? else {
        return Ok(Err(Outcome::NotApplicable));
    };
    // The equation as given, and divided by y or by y'.
    for divisor in [build::integer(ctx, 1)?, y, p, build::power(ctx, p, 2)?] {
        let a = build::rewritten(ctx, "cancel", build::divide(ctx, lead, divisor)?)?;
        let b = build::rewritten(ctx, "cancel", build::divide(ctx, rest, divisor)?)?;
        let Some(integral) = potential(solver, [x, y, p], a, b)? else {
            continue;
        };
        let constant = solver.symbol(equation.is_real(ctx)?)?;
        let relation = build::subtract(ctx, integral, constant)?;
        let slopes: Vec<Slope> = solver
            .services
            .solve(ctx, relation, p)?
            .values
            .into_iter()
            .map(|root| Slope {
                value: root.value,
                constants: vec![constant],
                conditions: vec![root.condition],
                kind: Kind::General,
            })
            .collect();
        return integrate_slopes(solver, equation, &slopes, Method::FirstIntegral);
    }
    Ok(Err(Outcome::NotApplicable))
}

fn potential(
    solver: &Solver<'_, '_>,
    [x, y, p]: [Expr; 3],
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let plain = |e: Expr| -> Result<Expr, Error> {
        let mut guards = Vec::new();
        build::unguard(ctx, solver.services.simplify(ctx, e)?, &mut guards)
    };
    let integrate = |e: Expr, variable: Expr| -> Result<Option<Expr>, Error> {
        let mut guards = Vec::new();
        let value = solver.services.integrate(ctx, e, variable)?;
        let value = build::unguard(ctx, value, &mut guards)?;
        Ok(verin_rewriting::is_complete(ctx, value)?.then_some(value))
    };
    let Some(g) = integrate(a, p)? else {
        return Ok(None);
    };
    let along = build::derivative(ctx, g, x)?;
    let across = build::derivative(ctx, g, y)?;
    let across = build::multiply(ctx, &[p, across])?;
    let rest = build::subtract(ctx, b, build::add(ctx, &[along, across])?)?;
    let rest = plain(rest)?;
    let by_y = plain(build::derivative(ctx, rest, p)?)?;
    if build::mentions(ctx, by_y, p)? {
        return Ok(None);
    }
    let by_x = build::subtract(ctx, rest, build::multiply(ctx, &[p, by_y])?)?;
    let by_x = plain(by_x)?;
    if build::mentions(ctx, by_x, p)? {
        return Ok(None);
    }
    let gap = build::subtract(
        ctx,
        build::derivative(ctx, by_x, y)?,
        build::derivative(ctx, by_y, x)?,
    )?;
    if !solver.is_zero(gap)? {
        return Ok(None);
    }
    let Some(part) = integrate(by_x, x)? else {
        return Ok(None);
    };
    let left = build::subtract(ctx, by_y, build::derivative(ctx, part, y)?)?;
    let left = plain(left)?;
    if build::mentions(ctx, left, x)? {
        return Ok(None);
    }
    let Some(last) = integrate(left, y)? else {
        return Ok(None);
    };
    build::add(ctx, &[g, part, last]).map(Some)
}
