//! Equations of order two that a scaling of `x` and `y` leaves the same.

use verin_kernel::{Error, Expr};

use super::{explicit_values, lower};
use crate::build;
use crate::problem::{
    Candidates, Equation, Family, Found, Kind, Method, Outcome, Relation, Solver,
};

pub(super) fn scaling(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let &[y, p, second] = equation.jets.as_slice() else {
        return Ok(Err(Outcome::NotApplicable));
    };
    let roots = solver.services.solve(ctx, equation.left, second)?;
    let mut families = Vec::new();
    let mut applicable = false;
    for root in &roots.values {
        let f = root.value;
        // x ↦ λ x, y ↦ λᵐ y keeps y'' = f when
        // x f_x + m y f_y + (m - 1) p f_p = (m - 2) f, or a + m b = 0 with
        let by = |variable: Expr| -> Result<Expr, Error> {
            let slope = build::derivative(ctx, f, variable)?;
            build::multiply(ctx, &[variable, slope])
        };
        let (along, across, speed) = (by(equation.x)?, by(y)?, by(p)?);
        let twice = build::multiply(ctx, &[build::integer(ctx, 2)?, f])?;
        let minus = build::negate(ctx, speed)?;
        let a = build::add(ctx, &[along, minus, twice])?;
        let b = build::add(ctx, &[across, speed, build::negate(ctx, f)?])?;
        if solver.is_zero(b)? {
            // y ↦ λ y alone.
            applicable = true;
            families.extend(by_growth(solver, equation, f)?);
            continue;
        }
        let mut guards = Vec::new();
        let m = build::divide(ctx, build::negate(ctx, a)?, b)?;
        let m = build::unguard(ctx, solver.services.simplify(ctx, m)?, &mut guards)?;
        if build::mentions(ctx, m, equation.x)? || !equation.is_free_of_unknown(ctx, m)? {
            continue;
        }
        applicable = true;
        families.extend(by_weight(solver, equation, f, m)?);
    }
    if !applicable {
        return Ok(Err(Outcome::NotApplicable));
    }
    if families.is_empty() {
        return Ok(Err(Outcome::NotFound(
            "the equation of lower order was not solved",
        )));
    }
    Ok(Ok(Candidates::of(families)))
}

/// `y = exp(∫ u)`: `u' = f(x, 1, u) - u²`.
fn by_growth(solver: &Solver<'_, '_>, equation: &Equation, f: Expr) -> Result<Vec<Family>, Error> {
    let ctx = solver.ctx;
    let (x, y, p) = (equation.x, equation.y(), equation.jets[1]);
    let real = equation.is_real(ctx)?;
    let (u, slope) = (solver.symbol(real)?, solver.symbol(real)?);
    let at = [(y, build::integer(ctx, 1)?), (p, u)];
    let Some(value) = build::substitute(ctx, f, &at)? else {
        return Ok(Vec::new());
    };
    let square = build::power(ctx, u, 2)?;
    let left = build::add(ctx, &[slope, square, build::negate(ctx, value)?])?;
    let reduced = Equation::new(ctx, x, &[u, slope], left)?;
    let Some(answer) = lower(solver, &reduced)? else {
        return Ok(Vec::new());
    };
    let constant = solver.symbol(real)?;
    let mut families = vec![Family::explicit(
        build::integer(ctx, 0)?,
        &[],
        Kind::Particular,
        Method::Scaling,
    )];
    for rate in explicit_values(solver, u, &answer)? {
        let integral = solver.services.integrate(ctx, rate.value, x)?;
        let growth = build::exponential(ctx, integral)?;
        let mut constants = rate.constants;
        constants.push(constant);
        let kind = match rate.kind {
            Kind::Singular => Kind::Particular,
            kind => kind,
        };
        families.push(
            Family::explicit(
                build::multiply(ctx, &[constant, growth])?,
                &constants,
                kind,
                Method::Scaling,
            )
            .with_conditions(&rate.conditions),
        );
    }
    Ok(families)
}

/// With `t = log x` and `y = xᵐ u(t)`, for `x > 0`:
/// `y' = xᵐ⁻¹ (m u + u̇)` and
/// `y'' = xᵐ⁻² (m (m - 1) u + (2 m - 1) u̇ + ü)`, and the equation has no
/// `t` left.
fn by_weight(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    f: Expr,
    m: Expr,
) -> Result<Vec<Family>, Error> {
    let ctx = solver.ctx;
    let (x, y, p) = (equation.x, equation.y(), equation.jets[1]);
    let real = equation.is_real(ctx)?;
    let t = solver.symbol(real)?;
    let jets = solver.symbols(3, real)?;
    let (u, first, second) = (jets[0], jets[1], jets[2]);
    let one = build::integer(ctx, 1)?;
    let speed = build::add(ctx, &[build::multiply(ctx, &[m, u])?, first])?;
    let Some(value) = build::substitute(ctx, f, &[(x, one), (y, u), (p, speed)])? else {
        return Ok(Vec::new());
    };
    let less = build::subtract(ctx, m, one)?;
    let damping = build::add(ctx, &[m, less])?;
    let left = build::add(
        ctx,
        &[
            second,
            build::multiply(ctx, &[damping, first])?,
            build::multiply(ctx, &[m, less, u])?,
            build::negate(ctx, value)?,
        ],
    )?;
    let reduced = Equation::new(ctx, t, &jets, left)?;
    let Some(answer) = lower(solver, &reduced)? else {
        return Ok(Vec::new());
    };
    let time = build::logarithm(ctx, x)?;
    let weight = ctx.power(x, m)?;
    let mut families = Vec::new();
    for family in &answer.families {
        let relation = match family.relation {
            Relation::Explicit(value) => {
                let Some(value) = build::substitute(ctx, value, &[(t, time)])? else {
                    continue;
                };
                Relation::Explicit(build::multiply(ctx, &[weight, value])?)
            }
            Relation::Implicit(e) => {
                let ratio = build::divide(ctx, y, weight)?;
                let Some(e) = build::substitute(ctx, e, &[(t, time), (u, ratio)])? else {
                    continue;
                };
                Relation::Implicit(e)
            }
            Relation::Parametric { .. } => continue,
        };
        // The check gives the conditions in x and y; the ones in t and u
        // only say where x > 0 is mapped.
        let mut found = Family::new(relation, &family.constants, family.kind, Method::Scaling);
        if real {
            let positive = ctx.construct_builtin(
                verin_kernel::BuiltinFunction::Greater,
                &[x, build::integer(ctx, 0)?],
            )?;
            found = found.with_conditions(&[positive]);
        }
        families.push(found);
    }
    Ok(families)
}
