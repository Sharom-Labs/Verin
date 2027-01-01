//! `y = x a(y') + b(y')`: Clairaut's equation for `a(p) = p`, and
//! Lagrange's otherwise.

use verin_kernel::{Error, Expr};

use crate::services::zeros;
use super::{complete_if_real, linear, not_applicable};
use crate::build;
use crate::problem::{
    Candidates, Equation, Family, Found, Kind, Method, Outcome, Relation, Solver,
};

/// The equation as `divisor · (y - x a(p) - b(p)) = 0`.
struct Form {
    a: Expr,
    b: Expr,
    /// What must not vanish for the two to be the same equation.
    divisor: Vec<Expr>,
}

fn form(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Option<Form>, Error> {
    let ctx = solver.ctx;
    let (x, y, p) = (equation.x, equation.y(), equation.highest());
    let zero = build::integer(ctx, 0)?;
    let steepness = build::derivative(ctx, equation.left, p)?;
    if !build::mentions(ctx, steepness, p)? {
        return Ok(None);
    }
    let by_y = build::derivative(ctx, equation.left, y)?;
    if build::mentions(ctx, by_y, y)? || solver.is_zero(by_y)? {
        return Ok(None);
    }
    let Some(rest) = build::substitute(ctx, equation.left, &[(y, zero)])? else {
        return Ok(None);
    };
    let value = build::divide(ctx, build::negate(ctx, rest)?, by_y)?;
    let mut guards = Vec::new();
    let mut plain = |e: Expr| -> Result<Expr, Error> {
        build::unguard(ctx, solver.services.simplify(ctx, e)?, &mut guards)
    };
    let a = plain(build::derivative(ctx, value, x)?)?;
    let Some(b) = build::substitute(ctx, value, &[(x, zero)])? else {
        return Ok(None);
    };
    let b = plain(b)?;
    for e in [a, b] {
        if build::mentions(ctx, e, x)? || build::mentions(ctx, e, y)? {
            return Ok(None);
        }
    }
    let mut divisor = Vec::new();
    if !build::decide(ctx, build::nonzero(ctx, by_y)?)?.proved() {
        divisor.push(by_y);
    }
    Ok(Some(Form { a, b, divisor }))
}

pub(super) fn solve(
    solver: &Solver<'_, '_>,
    equation: &Equation,
) -> Result<Vec<(Method, Found)>, Error> {
    let recovered = |result: Result<Found, Error>| match result {
        Err(error) if crate::is_recoverable(&error) => Ok(Err(Outcome::NotFound(
            "a step of the method does not apply",
        ))),
        other => other,
    };
    let form = match form(solver, equation) {
        Ok(form) => form,
        Err(error) if crate::is_recoverable(&error) => None,
        Err(error) => return Err(error),
    };
    let Some(Form { a, b, divisor }) = form else {
        return Ok(vec![(Method::Lagrange, not_applicable()?)]);
    };
    let p = equation.highest();
    Ok(if solver.is_zero(build::subtract(solver.ctx, a, p)?)? {
        vec![(
            Method::Clairaut,
            recovered(clairaut(solver, equation, b, divisor))?,
        )]
    } else {
        vec![(
            Method::Lagrange,
            recovered(lagrange(solver, equation, (a, b), divisor))?,
        )]
    })
}

/// Differentiated, `y = x p + b(p)` is `p' (x + b'(p)) = 0`: lines, and
/// their envelope.
fn clairaut(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    b: Expr,
    mut nonzero: Vec<Expr>,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, p) = (equation.x, equation.highest());
    let real = equation.is_real(ctx)?;
    let constant = solver.symbol(real)?;
    let line = build::add(ctx, &[build::multiply(ctx, &[p, x])?, b])?;
    let mut families = Vec::new();
    if let Some(value) = build::substitute(ctx, line, &[(p, constant)])? {
        families.push(Family::explicit(
            value,
            &[constant],
            Kind::General,
            Method::Clairaut,
        ));
    }
    let bend = build::derivative(ctx, b, p)?;
    let contact = build::add(ctx, &[x, bend])?;
    if build::mentions(ctx, bend, p)? {
        let roots = solver.services.solve(ctx, contact, p)?;
        for root in &roots.values {
            if let Some(value) = build::substitute(ctx, line, &[(p, root.value)])? {
                families.push(
                    Family::explicit(value, &[], Kind::Singular, Method::Clairaut)
                        .with_conditions(&[root.condition]),
                );
            }
        }
        if !roots.complete || roots.values.is_empty() {
            let parameter = solver.symbol(real)?;
            let at = build::negate(ctx, bend)?;
            let height = build::add(ctx, &[build::multiply(ctx, &[p, at])?, b])?;
            if let (Some(x), Some(y)) = (
                build::substitute(ctx, at, &[(p, parameter)])?,
                build::substitute(ctx, height, &[(p, parameter)])?,
            ) {
                families.push(Family::new(
                    Relation::Parametric { parameter, x, y },
                    &[],
                    Kind::Singular,
                    Method::Clairaut,
                ));
            }
        }
    }
    // A solution can follow a line up to the envelope and go on along it.
    nonzero.push(contact);
    Ok(Ok(Candidates::complete(families, nonzero)))
}

/// Differentiated, `p - a = (x a' + b') p'`: constant `p` where `a(p) = p`,
/// and otherwise `dx/dp = (a' x + b')/(p - a)`.
fn lagrange(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    (a, b): (Expr, Expr),
    mut nonzero: Vec<Expr>,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, p) = (equation.x, equation.highest());
    let real = equation.is_real(ctx)?;
    let mut families = Vec::new();
    let gap = build::subtract(ctx, p, a)?;
    let lines = zeros(ctx, solver.services, gap, p)?;
    for root in &lines.values {
        let line = build::add(ctx, &[build::multiply(ctx, &[root.value, x])?, b])?;
        if let Some(value) = build::substitute(ctx, line, &[(p, root.value)])? {
            families.push(
                Family::explicit(value, &[], Kind::Singular, Method::Lagrange)
                    .with_conditions(&[root.condition]),
            );
        }
    }
    let parameter = solver.symbol(real)?;
    let constant = solver.symbol(real)?;
    let scale = build::divide(ctx, build::derivative(ctx, a, p)?, gap)?;
    let shift = build::divide(ctx, build::derivative(ctx, b, p)?, gap)?;
    let at = [(p, parameter)];
    let (Some(scale), Some(shift), Some(a), Some(b)) = (
        build::substitute(ctx, scale, &at)?,
        build::substitute(ctx, shift, &at)?,
        build::substitute(ctx, a, &at)?,
        build::substitute(ctx, b, &at)?,
    ) else {
        return not_applicable();
    };
    let along = linear::linear_solution(solver, parameter, scale, shift, constant)?;
    // `0 · ∫…` would stay as it is.
    let height = if build::is_zero(ctx, a)? {
        b
    } else {
        build::add(ctx, &[build::multiply(ctx, &[along, a])?, b])?
    };
    families.push(Family::new(
        Relation::Parametric {
            parameter,
            x: along,
            y: height,
        },
        &[constant],
        Kind::General,
        Method::Lagrange,
    ));
    nonzero.push(gap);
    if lines.complete {
        complete_if_real(solver, real, along, &[], families, nonzero)
    } else {
        Ok(Ok(Candidates::of(families)))
    }
}
