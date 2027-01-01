//! The one check every family of solutions passes: put into the equation,
//! it gives an identity, under conditions that the family then carries.
//!
//! Four things decide where a formula is a solution, and all of them end up
//! in the conditions:
//!
//! - where the formula and its derivatives exist (a logarithm's argument,
//!   a point on a branch cut): from the guards of `derivative`;
//! - where the equation is defined at the solution: its denominators and
//!   the arguments of its logarithms, and the guards of the substitution;
//! - where the identity holds: `√(w²) = w` needs `w ≥ 0`
//!   ([`identity::vanishing`]);
//! - where the value is real, for an equation between real functions.
//!
//! The check knows nothing of how the family was found. It proves that the
//! family solves the equation, not that there are no other solutions.

pub mod atoms;
mod conditions;
pub mod identity;
mod reality;
mod waves;

use verin_kernel::{Ctx, Error, Expr, Truth};

use crate::build;
use crate::pieces;
use crate::problem::{Equation, Family, Relation, Solver};

pub use identity::{Statement, Vanishing, vanishing, vanishing_where};

/// What was proved, in a form that a certificate can state.
///
/// For a `y(x)` given explicitly: under `conditions`, `derivatives[i]` is
/// the derivative of order `i + 1` of `y` (each from the one before by the
/// derivative rules, whose theorems the recorder cites), and the equation
/// with these in place of the jets is `residual`, which the statement of
/// the identity shows to be zero.
#[derive(Clone, Debug)]
pub struct Certificate {
    pub conditions: Vec<Expr>,
    /// `y', y'', …` along the solution: in `x` when explicit, in `x` and
    /// `y` when implicit, in the parameter when parametric.
    pub derivatives: Vec<Expr>,
    pub residual: Expr,
    /// `None` when another area decided that the residual is zero.
    pub identity: Option<Box<Statement>>,
}

#[derive(Clone, Debug)]
pub enum Verdict {
    Holds(Box<Certificate>),
    /// Not a solution, or defined nowhere.
    Fails,
    NotProved,
}

pub fn verify(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
) -> Result<Verdict, Error> {
    match verify_relation(solver, equation, family) {
        Ok(verdict) => Ok(verdict),
        Err(error) if crate::is_undefined(&error) => Ok(Verdict::Fails),
        // A part outside what the check reads.
        Err(error) if crate::is_recoverable(&error) => Ok(Verdict::NotProved),
        Err(error) => Err(error),
    }
}

fn verify_relation(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
) -> Result<Verdict, Error> {
    let ctx = solver.ctx;
    let mut conditions = Vec::new();
    let mut own = equation.clone();
    for condition in &family.conditions {
        build::add_condition(ctx, &mut conditions, *condition)?;
        // `a = 1` can be put into the equation, and then holds no more
        // than that.
        if let Some(value) = pieces::assignment(solver, *condition)?
            && !pieces::moves(solver, equation, family, *condition)?
        {
            let Some(left) = build::substitute(ctx, own.left, &[value])? else {
                return Ok(Verdict::Fails);
            };
            own.left = build::unguard(ctx, left, &mut own.conditions)?;
        }
    }
    let equation = &own;
    let order = equation.order();
    // The point of the jet space on the solution.
    let (x, mut values) = match family.relation {
        Relation::Explicit(value) => {
            let value = build::unguard(ctx, value, &mut conditions)?;
            if equation.is_real(ctx)? {
                let real =
                    reality::condition(ctx, value, equation.x, &family.constants, &conditions)?;
                build::add_condition(ctx, &mut conditions, real)?;
            }
            (equation.x, vec![value])
        }
        Relation::Implicit(_) => (equation.x, vec![equation.y()]),
        Relation::Parametric { parameter, x, y } => {
            let x = build::unguard(ctx, x, &mut conditions)?;
            let y = build::unguard(ctx, y, &mut conditions)?;
            if equation.is_real(ctx)? {
                for value in [x, y] {
                    let real =
                        reality::condition(ctx, value, parameter, &family.constants, &conditions)?;
                    build::add_condition(ctx, &mut conditions, real)?;
                }
            }
            (x, vec![y])
        }
    };
    let along = Along::new(ctx, equation, family.relation, &mut conditions)?;
    for index in 0..order {
        let next = along.derivative(ctx, values[index], &mut conditions)?;
        values.push(next);
    }
    let mut replacements = vec![(equation.x, x)];
    replacements.extend(equation.jets.iter().copied().zip(values.iter().copied()));
    replacements.retain(|(key, value)| key != value);
    for condition in &equation.conditions {
        let Some(condition) = build::substitute(ctx, *condition, &replacements)? else {
            return Ok(Verdict::Fails);
        };
        let condition = build::unguard(ctx, condition, &mut conditions)?;
        build::add_condition(ctx, &mut conditions, condition)?;
    }
    let mut divisors = Vec::new();
    build::divisors(ctx, equation.left, &mut divisors)?;
    for divisor in divisors {
        let Some(divisor) = build::substitute(ctx, divisor, &replacements)? else {
            return Ok(Verdict::Fails);
        };
        let divisor = build::unguard(ctx, divisor, &mut conditions)?;
        let nonzero = build::nonzero(ctx, divisor)?;
        build::add_condition(ctx, &mut conditions, nonzero)?;
    }
    let Some(residual) = build::substitute(ctx, equation.left, &replacements)? else {
        return Ok(Verdict::Fails);
    };
    let residual = build::unguard(ctx, residual, &mut conditions)?;
    let residual = match family.relation {
        Relation::Implicit(e) => eliminate_constant(solver, e, &family.constants, residual)?,
        _ => residual,
    };
    let residual = build::unguard(ctx, residual, &mut conditions)?;

    let identity = match vanishing_where(ctx, residual, &conditions) {
        Ok(found) => found,
        Err(error) if crate::is_recoverable(&error) && !crate::is_undefined(&error) => {
            Vanishing::Unknown
        }
        Err(error) => return Err(error),
    };
    let identity = match identity {
        Vanishing::Under {
            conditions: needed,
            statement,
        } => {
            for condition in needed {
                build::add_condition(ctx, &mut conditions, condition)?;
            }
            Some(statement)
        }
        Vanishing::Unknown => match solver.services.is_zero(ctx, residual)? {
            Truth::True => None,
            // The point where it is not zero may be outside the conditions.
            Truth::False if conditions.is_empty() => return Ok(Verdict::Fails),
            _ => return Ok(Verdict::NotProved),
        },
    };
    for condition in &conditions {
        if build::decide(ctx, *condition)?.refuted() {
            return Ok(Verdict::Fails);
        }
    }
    let formulas = match family.relation {
        Relation::Explicit(e) => vec![e],
        // The slope must exist too: it is the derivative of the solution.
        Relation::Implicit(e) => vec![e],
        Relation::Parametric { x, y, .. } => vec![x, y],
    };
    let conditions = conditions::shortened(ctx, &conditions, &formulas)?;
    values.remove(0);
    Ok(Verdict::Holds(Box::new(Certificate {
        conditions,
        derivatives: values,
        residual,
        identity,
    })))
}

/// How a function on the solution is differentiated along it.
enum Along {
    /// By `x`.
    Explicit { x: Expr },
    /// `∂/∂x + slope ∂/∂y` with `slope = -eₓ/e_y`.
    Implicit { x: Expr, y: Expr, slope: Expr },
    /// By the parameter, over the speed of `x`.
    Parametric { parameter: Expr, speed: Expr },
}

impl Along {
    fn new(
        ctx: &Ctx<'_>,
        equation: &Equation,
        relation: Relation,
        conditions: &mut Vec<Expr>,
    ) -> Result<Along, Error> {
        Ok(match relation {
            Relation::Explicit(_) => Along::Explicit { x: equation.x },
            Relation::Implicit(e) => {
                let (x, y) = (equation.x, equation.y());
                let e = build::unguard(ctx, e, conditions)?;
                let by_x = partial(ctx, e, x, conditions)?;
                let by_y = partial(ctx, e, y, conditions)?;
                let steep = build::nonzero(ctx, by_y)?;
                build::add_condition(ctx, conditions, steep)?;
                let slope = build::divide(ctx, build::negate(ctx, by_x)?, by_y)?;
                let slope = build::unguard(ctx, slope, conditions)?;
                Along::Implicit { x, y, slope }
            }
            Relation::Parametric { parameter, x, .. } => {
                let speed = partial(ctx, x, parameter, conditions)?;
                let moving = build::nonzero(ctx, speed)?;
                build::add_condition(ctx, conditions, moving)?;
                Along::Parametric { parameter, speed }
            }
        })
    }

    fn derivative(
        &self,
        ctx: &Ctx<'_>,
        e: Expr,
        conditions: &mut Vec<Expr>,
    ) -> Result<Expr, Error> {
        let value = match *self {
            Along::Explicit { x } => partial(ctx, e, x, conditions)?,
            Along::Implicit { x, y, slope } => {
                let by_x = partial(ctx, e, x, conditions)?;
                let by_y = partial(ctx, e, y, conditions)?;
                build::add(ctx, &[by_x, build::multiply(ctx, &[slope, by_y])?])?
            }
            Along::Parametric { parameter, speed } => {
                build::divide(ctx, partial(ctx, e, parameter, conditions)?, speed)?
            }
        };
        build::unguard(ctx, value, conditions)
    }
}

fn partial(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: Expr,
    conditions: &mut Vec<Expr>,
) -> Result<Expr, Error> {
    let value = build::derivative(ctx, e, variable)?;
    build::unguard(ctx, value, conditions)
}

/// On an implicit solution `e = 0` also relates the constants: where `e` is
/// linear in one that the residual still has, its value is put in.
fn eliminate_constant(
    solver: &Solver<'_, '_>,
    e: Expr,
    constants: &[Expr],
    residual: Expr,
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    for &constant in constants {
        if !build::mentions(ctx, residual, constant)? {
            continue;
        }
        let slope = build::derivative(ctx, e, constant)?;
        if build::mentions(ctx, slope, constant)? || build::is_zero(ctx, slope)? {
            continue;
        }
        let zero = build::integer(ctx, 0)?;
        let Some(rest) = build::substitute(ctx, e, &[(constant, zero)])? else {
            continue;
        };
        let value = build::divide(ctx, build::negate(ctx, rest)?, slope)?;
        if let Some(residual) = build::substitute(ctx, residual, &[(constant, value)])? {
            return Ok(residual);
        }
    }
    Ok(residual)
}
