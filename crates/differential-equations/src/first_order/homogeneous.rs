//! Right sides that depend on one combination of `x` and `y`: on
//! `(y - k)/(x - h)`, or on `y + k x`.

use verin_kernel::{Error, Expr};

use super::quadrature::{Change, solve_by_quadrature};
use super::{Branch, not_applicable};
use crate::build;
use crate::problem::{Completeness, Found, Method, Solver};

/// `y' = g((y - k)/(x - h))`: with `w = (y - k)/(x - h)`,
/// `w' = (g(w) - w)/(x - h)`.
fn through_center(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    (h, k): (Expr, Expr),
    method: Method,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let w = solver.symbol(branch.real)?;
    let one = build::integer(ctx, 1)?;
    let at = [
        (x, build::add(ctx, &[h, one])?),
        (y, build::add(ctx, &[k, w])?),
    ];
    let Some(g) = build::substitute(ctx, branch.slope, &at)? else {
        return not_applicable();
    };
    let run = build::subtract(ctx, x, h)?;
    let rise = build::subtract(ctx, y, k)?;
    let rate = build::rewritten(ctx, "factor", build::subtract(ctx, g, w)?)?;
    let inverse = build::divide(ctx, one, run)?;
    let change = Change {
        w,
        rate,
        time: solver.services.integrate(ctx, inverse, x)?,
        forward: build::divide(ctx, rise, run)?,
        backward: build::add(ctx, &[k, build::multiply(ctx, &[w, run])?])?,
    };
    let mut found = solve_by_quadrature(solver, branch.equation, &change, method)?;
    if let Ok(candidates) = &mut found {
        // √(x² + y²)/x is a function of y/x on each side of x = 0, but not
        // the same one: g is that for x > h.
        let same = match build::substitute(ctx, g, &[(w, change.forward)])? {
            Some(there) => solver.is_zero(build::subtract(ctx, branch.slope, there)?)?,
            None => false,
        };
        if !same {
            candidates.completeness = Completeness::NotProved;
        }
        // A solution can cross x = h, where w does not exist, and has
        // constants of its own on both sides.
        if let Completeness::Complete { nonzero } = &mut candidates.completeness {
            nonzero.push(run);
        }
    }
    Ok(found)
}

pub(super) fn homogeneous(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    // Euler: x f_x + y f_y = 0 for degree zero. On the real line it holds
    // on each side of x = 0 with a g of its own, which the check finds.
    let by_x = build::derivative(ctx, branch.slope, x)?;
    let by_y = build::derivative(ctx, branch.slope, y)?;
    let degree = build::add(
        ctx,
        &[
            build::multiply(ctx, &[x, by_x])?,
            build::multiply(ctx, &[y, by_y])?,
        ],
    )?;
    if !solver.is_zero(degree)? {
        return not_applicable();
    }
    let zero = build::integer(ctx, 0)?;
    through_center(solver, branch, (zero, zero), Method::Homogeneous)
}

/// `-f_x/f_y`, or `None` when `f` does not depend on `y`.
fn level_slope(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let by_x = build::derivative(ctx, branch.slope, branch.x())?;
    let by_y = build::derivative(ctx, branch.slope, branch.y())?;
    if solver.is_zero(by_y)? {
        return Ok(None);
    }
    let slope = build::divide(ctx, build::negate(ctx, by_x)?, by_y)?;
    plain(solver, slope).map(Some)
}

/// Simplified, without the guards: it only guides the search.
fn plain(solver: &Solver<'_, '_>, e: Expr) -> Result<Expr, Error> {
    let mut guards = Vec::new();
    build::unguard(
        solver.ctx,
        solver.services.simplify(solver.ctx, e)?,
        &mut guards,
    )
}

fn is_constant(solver: &Solver<'_, '_>, branch: &Branch<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        !build::mentions(solver.ctx, e, branch.x())?
            && !build::mentions(solver.ctx, e, branch.y())?,
    )
}

/// The level lines of `g((y - k)/(x - h))` pass through `(h, k)`: their
/// slope is `s = (y - k)/(x - h)`, so `s_y = 1/(x - h)`.
pub(super) fn shifted(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let Some(slope) = level_slope(solver, branch)? else {
        return not_applicable();
    };
    let turning = plain(solver, build::derivative(ctx, slope, y)?)?;
    if solver.is_zero(turning)? {
        return not_applicable();
    }
    let run = build::power(ctx, turning, -1)?;
    let rise = build::divide(ctx, slope, turning)?;
    let h = plain(solver, build::subtract(ctx, x, run)?)?;
    let k = plain(solver, build::subtract(ctx, y, rise)?)?;
    if !is_constant(solver, branch, h)? || !is_constant(solver, branch, k)? {
        return not_applicable();
    }
    through_center(solver, branch, (h, k), Method::ShiftedHomogeneous)
}

/// `y' = g(y + k x)`: with `w = y + k x`, `w' = g(w) + k`.
pub(super) fn affine_argument(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let Some(slope) = level_slope(solver, branch)? else {
        return not_applicable();
    };
    if !is_constant(solver, branch, slope)? || build::is_zero(ctx, slope)? {
        return not_applicable();
    }
    let k = build::negate(ctx, slope)?;
    let w = solver.symbol(branch.real)?;
    let zero = build::integer(ctx, 0)?;
    let Some(g) = build::substitute(ctx, branch.slope, &[(x, zero), (y, w)])? else {
        return not_applicable();
    };
    let lift = build::multiply(ctx, &[k, x])?;
    let change = Change {
        w,
        rate: build::add(ctx, &[g, k])?,
        time: x,
        forward: build::add(ctx, &[y, lift])?,
        backward: build::subtract(ctx, w, lift)?,
    };
    solve_by_quadrature(solver, branch.equation, &change, Method::AffineArgument)
}
