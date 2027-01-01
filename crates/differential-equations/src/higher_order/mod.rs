//! Nonlinear equations of order two and more, by lowering the order.
//!
//! Every step goes through an equation of lower order, whose families are
//! turned back into families of the first one. A step back that divides by
//! something loses solutions, so that none of these methods claims to find
//! them all.

mod first_integral;
mod missing;
mod scaling;

use verin_kernel::{Error, Expr};

use crate::build;
use crate::problem::{
    Answer, Candidates, Equation, Family, Found, Kind, Method, Outcome, Relation, Solver,
};

type Step = fn(&Solver<'_, '_>, &Equation) -> Result<Found, Error>;

const METHODS: [(Method, Step); 4] = [
    (Method::MissingUnknown, missing::unknown),
    (Method::MissingVariable, missing::variable),
    (Method::FirstIntegral, first_integral::first_integral),
    (Method::Scaling, scaling::scaling),
];

pub fn solve(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Answer, Error> {
    let mut answer = Answer::default();
    for (method, step) in METHODS {
        solver.ctx.check()?;
        let found = match step(solver, equation) {
            Ok(found) => found,
            Err(error) if crate::is_recoverable(&error) => {
                Err(Outcome::NotFound("a step of the method does not apply"))
            }
            Err(error) => return Err(error),
        };
        solver.accept(equation, method, found, &mut answer)?;
        if answer.has_general() {
            break;
        }
    }
    Ok(answer)
}

/// The answer for an equation of lower order.
fn lower(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Option<Answer>, Error> {
    solver.deeper(|| crate::solve::solve(solver, equation))
}

/// From each `y' = value(x, y)`, with its own constants and conditions:
/// the families of `y`.
fn integrate_slopes(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    slopes: &[Slope],
    method: Method,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (equation.x, equation.y());
    let p = solver.symbol(equation.is_real(ctx)?)?;
    let mut families = Vec::new();
    for slope in slopes {
        let left = build::subtract(ctx, p, slope.value)?;
        let first = Equation::new(ctx, x, &[y, p], left)?;
        let Some(answer) = lower(solver, &first)? else {
            continue;
        };
        for family in answer.families.into_iter().chain(answer.unproved) {
            let mut conditions = family.conditions.clone();
            if let Relation::Explicit(value) = family.relation {
                for condition in &slope.conditions {
                    let at = build::substitute(ctx, *condition, &[(y, value)])?;
                    if let Some(at) = at {
                        build::add_condition(ctx, &mut conditions, at)?;
                    }
                }
            } else {
                conditions.extend(&slope.conditions);
            }
            let mut constants = slope.constants.clone();
            constants.extend(&family.constants);
            let kind = if slope.kind == Kind::General
                && family.kind == Kind::General
                && constants.len() == equation.order()
            {
                Kind::General
            } else {
                Kind::Particular
            };
            families.push(
                Family::new(family.relation, &constants, kind, method).with_conditions(&conditions),
            );
        }
    }
    if families.is_empty() {
        return Ok(Err(Outcome::NotFound(
            "the equation of lower order was not solved",
        )));
    }
    Ok(Ok(Candidates::of(families)))
}

/// A branch `y' = value(x, y)` that an equation of lower order gave.
#[derive(Clone, Debug)]
struct Slope {
    value: Expr,
    constants: Vec<Expr>,
    conditions: Vec<Expr>,
    kind: Kind,
}

/// The families of an answer as values of its unknown: the explicit ones,
/// and the implicit ones that can be solved for it.
fn explicit_values(
    solver: &Solver<'_, '_>,
    unknown: Expr,
    answer: &Answer,
) -> Result<Vec<Slope>, Error> {
    let mut slopes = Vec::new();
    for family in &answer.families {
        let slope = |value: Expr, conditions: Vec<Expr>| Slope {
            value,
            constants: family.constants.clone(),
            conditions,
            kind: family.kind,
        };
        match family.relation {
            Relation::Explicit(value) => {
                slopes.push(slope(value, family.conditions.clone()));
            }
            Relation::Implicit(e) => {
                let roots = solver.services.solve(solver.ctx, e, unknown)?;
                for root in roots.values {
                    let mut conditions = vec![root.condition];
                    for condition in &family.conditions {
                        let at = [(unknown, root.value)];
                        conditions.extend(build::substitute(solver.ctx, *condition, &at)?);
                    }
                    slopes.push(slope(root.value, conditions));
                }
            }
            Relation::Parametric { .. } => {}
        }
    }
    Ok(slopes)
}
