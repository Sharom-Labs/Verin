//! Equations of order one.
//!
//! The equation is solved for `y'` first, and each branch `y' = f(x, y)` is
//! a problem of its own. Lagrange's equation, with Clairaut's as its
//! singular case, is tried on the equation as it is, because there `y'`
//! itself is the good parameter.

mod exact;
mod homogeneous;
mod lagrange;
mod linear;
mod quadrature;
mod riccati;
mod symmetry;

use verin_kernel::{Error, Expr};

use crate::build;
use crate::problem::{
    Answer, Candidates, Completeness, Equation, Family, Found, Method, Outcome, Solver,
};

pub use quadrature::{Change, solve_by_quadrature};
pub use symmetry::{Infinitesimal, infinitesimals};

/// One branch `y' = f(x, y)` of an equation.
#[derive(Clone, Debug)]
pub struct Branch<'e> {
    pub equation: &'e Equation,
    pub slope: Expr,
    pub real: bool,
}

impl Branch<'_> {
    fn x(&self) -> Expr {
        self.equation.x
    }

    fn y(&self) -> Expr {
        self.equation.y()
    }
}

type Step = fn(&Solver<'_, '_>, &Branch<'_>) -> Result<Found, Error>;

/// The methods for a branch, those with the strongest claim first.
const METHODS: [(Method, Step); 9] = [
    (Method::LinearFirstOrder, linear::linear),
    (Method::Separable, quadrature::separable),
    (Method::Bernoulli, linear::bernoulli),
    (Method::Homogeneous, homogeneous::homogeneous),
    (Method::AffineArgument, homogeneous::affine_argument),
    (Method::ShiftedHomogeneous, homogeneous::shifted),
    (Method::Exact, exact::exact),
    (Method::Riccati, riccati::riccati),
    (Method::Symmetry, symmetry::symmetry),
];

pub fn solve(solver: &Solver<'_, '_>, equation: &Equation) -> Result<Answer, Error> {
    let ctx = solver.ctx;
    let mut answer = Answer::default();
    for (method, found) in lagrange::solve(solver, equation)? {
        solver.accept(equation, method, found, &mut answer)?;
    }
    if answer.has_general() {
        return Ok(answer);
    }
    let slopes = solver
        .services
        .solve(ctx, equation.left, equation.highest())?;
    let mut nonzero = Vec::new();
    let mut complete = slopes.complete && !slopes.values.is_empty();
    // Where ∂F/∂y' = 0 branches meet, and a solution can change from one
    // to another.
    if slopes.values.len() > 1 || !is_linear_in_highest(solver, equation)? {
        nonzero.push(build::derivative(ctx, equation.left, equation.highest())?);
    }
    for root in &slopes.values {
        ctx.check()?;
        let branch = Branch {
            equation,
            slope: root.value,
            real: equation.is_real(ctx)?,
        };
        let mut own = Answer::default();
        for (method, step) in METHODS {
            let found = match step(solver, &branch) {
                Ok(Ok(mut candidates)) => {
                    for family in &mut candidates.families {
                        let condition = on_family(solver, equation, family, root.condition)?;
                        if let Some(condition) = condition {
                            build::add_condition(ctx, &mut family.conditions, condition)?;
                        }
                    }
                    Ok(candidates)
                }
                Ok(Err(outcome)) => Err(outcome),
                // An expression outside what a step can read.
                Err(error) if crate::is_recoverable(&error) => {
                    Err(Outcome::NotFound("a step of the method does not apply"))
                }
                Err(error) => return Err(error),
            };
            solver.accept(equation, method, found, &mut own)?;
            if own.has_general() {
                break;
            }
        }
        match &own.completeness {
            Completeness::Complete { nonzero: own } => {
                for e in own {
                    if !nonzero.contains(e) {
                        nonzero.push(*e);
                    }
                }
            }
            Completeness::NotProved => complete = false,
        }
        answer.families.append(&mut own.families);
        answer.unproved.append(&mut own.unproved);
        answer.attempts.append(&mut own.attempts);
    }
    if complete {
        answer.completeness = Completeness::Complete { nonzero };
    }
    Ok(answer)
}

fn is_linear_in_highest(solver: &Solver<'_, '_>, equation: &Equation) -> Result<bool, Error> {
    let ctx = solver.ctx;
    let highest = equation.highest();
    let slope = build::derivative(ctx, equation.left, highest)?;
    Ok(!build::mentions(ctx, slope, highest)?)
}

/// The condition of a branch, on `x` and `y`, for an explicit family. An
/// implicit family keeps `y` in it.
fn on_family(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
    condition: Expr,
) -> Result<Option<Expr>, Error> {
    use crate::problem::Relation;
    let replacements = match family.relation {
        Relation::Explicit(value) => vec![(equation.y(), value)],
        Relation::Implicit(_) => Vec::new(),
        Relation::Parametric { x, y, .. } => vec![(equation.x, x), (equation.y(), y)],
    };
    if replacements.is_empty() {
        return Ok(Some(condition));
    }
    build::substitute(solver.ctx, condition, &replacements)
}

/// `Err(NotApplicable)` as a step returns it.
fn not_applicable() -> Result<Found, Error> {
    Ok(Err(Outcome::NotApplicable))
}

fn not_found(reason: &'static str) -> Result<Found, Error> {
    Ok(Err(Outcome::NotFound(reason)))
}

fn found(candidates: Candidates) -> Result<Found, Error> {
    Ok(Ok(candidates))
}
