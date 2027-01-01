//! `y' = q₀ + q₁ y + q₂ y²` through its linear equation: `y = -u'/(q₂ u)`
//! for `u'' - (q₁ + q₂'/q₂) u' + q₀ q₂ u = 0`.

use verin_kernel::Error;

use super::{Branch, found, not_applicable, not_found};
use crate::build;
use crate::linear;
use crate::problem::{Candidates, Family, Found, Kind, Method, Solver};

pub(super) fn riccati(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let first = build::derivative(ctx, branch.slope, y)?;
    let second = build::derivative(ctx, first, y)?;
    let second = build::rewritten(ctx, "cancel", second)?;
    if build::mentions(ctx, second, y)? || solver.is_zero(second)? {
        return not_applicable();
    }
    let zero = build::integer(ctx, 0)?;
    let (Some(constant), Some(linear)) = (
        build::substitute(ctx, branch.slope, &[(y, zero)])?,
        build::substitute(ctx, first, &[(y, zero)])?,
    ) else {
        return not_applicable();
    };
    let square = build::multiply(ctx, &[build::ratio(ctx, 1, 2)?, second])?;
    let growth = build::divide(ctx, build::derivative(ctx, square, x)?, square)?;
    let damping = build::negate(ctx, build::add(ctx, &[linear, growth])?)?;
    let stiffness = build::multiply(ctx, &[constant, square])?;
    let mut coefficients = [stiffness, damping, build::integer(ctx, 1)?];
    for c in &mut coefficients {
        // Guards come from the derivatives; the answer is put back into the
        // equation as it was.
        *c = build::unguard(ctx, *c, &mut Vec::new())?;
    }
    let real = branch.real && linear::are_real(ctx, &coefficients)?;
    let Ok(bases) = linear::bases(solver, x, &coefficients, real)? else {
        return not_found("the linear equation of order two was not solved");
    };
    let mut families = Vec::new();
    let mut nonzero = vec![square];
    let value = |u| -> Result<_, Error> {
        let below = build::multiply(ctx, &[square, u])?;
        let slope = build::negate(ctx, build::derivative(ctx, u, x)?)?;
        build::divide(ctx, slope, below)
    };
    let mut all = true;
    for basis in &bases {
        let [u, v] = basis.functions.as_slice() else {
            return not_found("the linear equation of order two was not solved");
        };
        // The solutions u : v of the plane of solutions, a projective line:
        // one affine constant, and the point it misses.
        for function in [u, v] {
            all = all && (!real || build::is_real_where(ctx, *function, &basis.conditions)?);
        }
        let c = solver.symbol(real)?;
        let general = value(build::add(ctx, &[build::multiply(ctx, &[c, *u])?, *v])?)?;
        families.push(
            Family::explicit(general, &[c], Kind::General, Method::Riccati)
                .with_conditions(&basis.conditions),
        );
        families.push(
            Family::explicit(value(*u)?, &[], Kind::Singular, Method::Riccati)
                .with_conditions(&basis.conditions),
        );
        for e in &basis.nonzero {
            if !nonzero.contains(e) {
                nonzero.push(*e);
            }
        }
    }
    found(if all {
        Candidates::complete(families, nonzero)
    } else {
        Candidates::of(families)
    })
}
