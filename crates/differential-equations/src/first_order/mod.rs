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
mod slopes;
mod symmetry;

use verin_kernel::{BuiltinFunction, Error, Expr};

use crate::build;
use crate::check::{self, Verdict};
use crate::problem::{
    Answer, Attempt, Candidates, Completeness, Equation, Family, Found, Kind, Method, Outcome,
    Solver,
};
use crate::services::Root;

use slopes::Slopes;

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
    (Method::Bernoulli, linear::bernoulli),
    (Method::Separable, quadrature::separable),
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
    let found = match lagrange::solve(solver, equation) {
        Err(error) if crate::is_recoverable(&error) => vec![(
            Method::Lagrange,
            Err(Outcome::NotFound("a step of the method does not apply")),
        )],
        found => found?,
    };
    for (method, found) in found {
        solver.accept(equation, method, found, &mut answer)?;
    }
    if answer.has_general() {
        return Ok(answer);
    }
    let Slopes {
        values,
        mut singular,
        mut complete,
    } = match slopes::slopes(solver, equation) {
        Err(error) if crate::is_recoverable(&error) => {
            answer.attempts.push(Attempt {
                method: Method::Discriminant,
                outcome: Outcome::NotFound("the equation was not solved for y'"),
            });
            return Ok(answer);
        }
        found => found?,
    };
    let mut nonzero = Vec::new();
    // Where ∂F/∂y' = 0 branches meet, and a solution can change from one
    // to another. Where F is linear in y', the solved form divides by it:
    // y = x |x| solves x y' = 2 y, and y = C x² gives only its halves.
    let steepness = build::derivative(ctx, equation.left, equation.highest())?;
    let steepness = build::unguard(ctx, steepness, &mut Vec::new())?;
    build::add_nonzero(ctx, &mut nonzero, steepness)?;
    for root in &values {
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
                        // Most solutions of a branch solve the equation
                        // everywhere: y = (x + C)²/4 solves y'² = y, and
                        // the branch y' = √y only for x + C ≥ 0.
                        if let Some(condition) = condition
                            && !matches!(
                                check::verify(solver, equation, family)?,
                                Verdict::Holds(_)
                            )
                        {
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
        for family in own.families {
            answer.add(ctx, family)?;
        }
        answer.unproved.append(&mut own.unproved);
        answer.attempts.append(&mut own.attempts);
    }
    // What is excluded can be a solution: y = 0 for y' = y/x + x² y³.
    for &e in &nonzero {
        if !build::mentions(ctx, e, equation.highest())? {
            slopes::add_curve(solver, equation, e, &mut singular)?;
        }
    }
    if !singular.is_empty() {
        // They solve the equation only if the check says so: the others
        // are where branches meet.
        let mut own = Answer::default();
        let found = Ok(Candidates::of(singular));
        solver.accept(equation, Method::Discriminant, found, &mut own)?;
        for family in own.families {
            answer.add(ctx, family)?;
        }
    }
    if complete {
        answer.completeness = Completeness::Complete { nonzero };
    }
    Ok(answer)
}

/// The general family `y = value` of each root of a relation
/// `R(w, x, C) = 0` with `∂R/∂w ≠ 0` on solutions, `y` from `w` by `lift`.
/// The second value says whether no solution was dropped.
fn families_of_roots(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    roots: &[Root],
    constant: Expr,
    method: Method,
    lift: &dyn Fn(Expr) -> Result<Option<Expr>, Error>,
) -> Result<(Vec<Family>, bool), Error> {
    let ctx = solver.ctx;
    let (mut families, mut all) = (Vec::new(), true);
    for root in roots {
        let mut equal = None;
        for part in build::conjuncts(ctx, root.condition)? {
            if let Some(&[a, b]) = build::arguments_of(ctx, part, BuiltinFunction::Equal)?
                && build::mentions(ctx, part, equation.x)?
            {
                equal = Some((a, b));
            }
        }
        let Some((a, b)) = equal else {
            match lift(root.value)? {
                Some(value) => families.push(
                    Family::explicit(value, &[constant], Kind::General, method)
                        .with_conditions(&[root.condition]),
                ),
                None => all = false,
            }
            continue;
        };
        // Where two roots meet, ∂R/∂w = 0.
        let meets = ctx.construct_builtin(BuiltinFunction::Greater, &[a, b])?;
        let mut is_meeting = false;
        for other in roots {
            let parts = build::conjuncts(ctx, other.condition)?;
            is_meeting = is_meeting || parts.contains(&meets);
        }
        if is_meeting {
            continue;
        }
        // Otherwise it holds on an interval for some constants only.
        let gap = build::subtract(ctx, a, b)?;
        let constants = solver.services.solve(ctx, gap, constant)?;
        all = all && constants.complete;
        for special in &constants.values {
            let value = build::substitute(ctx, root.value, &[(constant, special.value)])?;
            let value = match value {
                Some(value) => lift(value)?,
                None => None,
            };
            match value {
                Some(value) if !build::mentions(ctx, special.value, equation.x)? => {
                    families.push(
                        Family::explicit(value, &[], Kind::Singular, method)
                            .with_conditions(&[special.condition]),
                    );
                }
                Some(_) => {}
                None => all = false,
            }
        }
    }
    Ok((families, all))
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

/// `families` with the claim that they are all where `nonzero` holds, if
/// the antiderivatives in `formula` lose no real solution.
fn complete_if_real(
    solver: &Solver<'_, '_>,
    real: bool,
    formula: Expr,
    assumed: &[Expr],
    families: Vec<Family>,
    nonzero: Vec<Expr>,
) -> Result<Found, Error> {
    found(
        if !real || build::is_real_where(solver.ctx, formula, assumed)? {
            Candidates::complete(families, nonzero)
        } else {
            Candidates::of(families)
        },
    )
}
