//! Equations without `y`, or without `x`.

use verin_kernel::Error;

use super::{Slope, explicit_values, integrate_slopes, lower};
use crate::build;
use crate::services::zeros;
use crate::problem::{
    Candidates, Equation, Family, Found, Kind, Method, Outcome, Relation, Solver,
};

/// Without `y`: an equation of lower order for `y'`, and an integral.
pub(super) fn unknown(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Found, Error> {
    let ctx = solver.ctx;
    if build::mentions(ctx, equation.left, equation.y())? {
        return Ok(Err(Outcome::NotApplicable));
    }
    let reduced = Equation::new(ctx, equation.x, &equation.jets[1..], equation.left)?;
    let Some(answer) = lower(solver, &reduced)? else {
        return Ok(Err(Outcome::NotFound("too many steps")));
    };
    let constant = solver.symbol(equation.is_real(ctx)?)?;
    let mut families = Vec::new();
    for slope in explicit_values(solver, reduced.y(), &answer)? {
        let integral = solver.services.integrate(ctx, slope.value, equation.x)?;
        let value = build::add(ctx, &[integral, constant])?;
        let mut constants = slope.constants;
        constants.push(constant);
        let kind = match slope.kind {
            Kind::Singular => Kind::Particular,
            kind => kind,
        };
        families.push(
            Family::explicit(value, &constants, kind, Method::MissingUnknown)
                .with_conditions(&slope.conditions),
        );
    }
    // y' = p and x both as functions of p.
    for family in &answer.families {
        if let Relation::Parametric { parameter, x, y } = family.relation {
            let speed = build::derivative(ctx, x, parameter)?;
            let rate = build::multiply(ctx, &[y, speed])?;
            let integral = solver.services.integrate(ctx, rate, parameter)?;
            let mut constants = family.constants.clone();
            constants.push(constant);
            families.push(
                Family::new(
                    Relation::Parametric {
                        parameter,
                        x,
                        y: build::add(ctx, &[integral, constant])?,
                    },
                    &constants,
                    family.kind,
                    Method::MissingUnknown,
                )
                .with_conditions(&family.conditions),
            );
        }
    }
    if families.is_empty() {
        return Ok(Err(Outcome::NotFound(
            "the equation for the derivative was not solved",
        )));
    }
    Ok(Ok(Candidates::of(families)))
}

/// Without `x`, order two: with `y' = p(y)`, `y'' = p p'`.
pub(super) fn variable(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let &[y, p, second] = equation.jets.as_slice() else {
        return Ok(Err(Outcome::NotApplicable));
    };
    if build::mentions(ctx, equation.left, equation.x)? {
        return Ok(Err(Outcome::NotApplicable));
    }
    let real = equation.is_real(ctx)?;
    let mut families = Vec::new();

    // p = 0 is lost below: the constant solutions.
    let zero = build::integer(ctx, 0)?;
    if let Some(rest) = build::substitute(ctx, equation.left, &[(p, zero), (second, zero)])? {
        if solver.is_zero(rest)? {
            let constant = solver.symbol(real)?;
            families.push(Family::explicit(
                constant,
                &[constant],
                Kind::Particular,
                Method::MissingVariable,
            ));
        } else if build::mentions(ctx, rest, y)? {
            for root in zeros(ctx, solver.services, rest, y)?.values {
                families.push(
                    Family::explicit(root.value, &[], Kind::Particular, Method::MissingVariable)
                        .with_conditions(&[root.condition]),
                );
            }
        }
    }

    let slope = solver.symbol(real)?;
    let product = build::multiply(ctx, &[p, slope])?;
    let Some(left) = build::substitute(ctx, equation.left, &[(second, product)])? else {
        return Ok(Err(Outcome::NotApplicable));
    };
    // The unknown p of the variable y.
    let reduced = Equation::new(ctx, y, &[p, slope], left)?;
    if reduced.order() == 1
        && let Some(answer) = lower(solver, &reduced)?
    {
        let slopes: Vec<Slope> = explicit_values(solver, p, &answer)?;
        if let Ok(candidates) =
            integrate_slopes(solver, equation, &slopes, Method::MissingVariable)?
        {
            families.extend(candidates.families);
        }
    }
    if families.is_empty() {
        return Ok(Err(Outcome::NotFound(
            "the equation for y' as a function of y was not solved",
        )));
    }
    Ok(Ok(Candidates::of(families)))
}
