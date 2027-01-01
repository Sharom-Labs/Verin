//! Linear equations `Σ cᵢ(x) y⁽ⁱ⁾ = g(x)`.
//!
//! [`bases`] finds all solutions with `g = 0`; variation of parameters
//! gives one with `g`. Where a formula depends on the sign of a parameter
//! or of a function (`cos` or `cosh`), there is one basis for each sign,
//! with the sign as its condition.

pub mod characteristic;
pub mod rational;
pub mod special;
pub mod variation;

use verin_kernel::{Ctx, Error, Expr};

use crate::build;
use crate::field::{Field, FunctionField, ParameterField};
use crate::polynomial::Polynomial;
use crate::problem::{
    Answer, Attempt, Candidates, Completeness, Equation, Family, Found, Kind, Method, Outcome,
    Solver,
};
use crate::reading::{self, Constant, Reader};

use characteristic::{Scale, cases, independent_functions};

/// Independent solutions of a homogeneous equation.
#[derive(Clone, Debug)]
pub struct Basis {
    /// As many as the order, or fewer when others were not found.
    pub functions: Vec<Expr>,
    /// Where these formulas hold and are independent.
    pub conditions: Vec<Expr>,
    /// What must not vanish for the basis to be complete: the leading
    /// coefficient, and polynomials in the parameters that were divided by.
    pub nonzero: Vec<Expr>,
    pub method: Method,
}

/// Why no basis was found.
#[derive(Clone, Debug, PartialEq)]
pub struct NoBasis(pub Outcome);

/// The coefficients of `y, y', …` and the right side, or `None` when the
/// equation is not linear.
pub fn coefficients(
    solver: &Solver<'_, '_>,
    equation: &Equation,
) -> Result<Option<(Vec<Expr>, Expr)>, Error> {
    let ctx = solver.ctx;
    let mut coefficients = Vec::with_capacity(equation.jets.len());
    let mut at_zero = Vec::with_capacity(equation.jets.len());
    let zero = build::integer(ctx, 0)?;
    for &jet in &equation.jets {
        let c = build::derivative(ctx, equation.left, jet)?;
        let c = if equation.is_free_of_unknown(ctx, c)? {
            c
        } else {
            build::rewritten(ctx, "cancel", c)?
        };
        if !equation.is_free_of_unknown(ctx, c)? {
            return Ok(None);
        }
        // Where it has no value, the equation has none.
        let c = build::unguard(ctx, c, &mut Vec::new())?;
        coefficients.push(c);
        at_zero.push((jet, zero));
    }
    let Some(rest) = build::substitute(ctx, equation.left, &at_zero)? else {
        return Ok(None);
    };
    // sign(y) has the derivative 0 wherever it has one.
    let mut whole = vec![rest];
    for (c, jet) in coefficients.iter().zip(&equation.jets) {
        whole.push(build::multiply(ctx, &[*c, *jet])?);
    }
    let whole = build::add(ctx, &whole)?;
    if !solver.is_zero(build::subtract(ctx, equation.left, whole)?)? {
        return Ok(None);
    }
    Ok(Some((coefficients, build::negate(ctx, rest)?)))
}

pub fn solve(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    coefficients: &[Expr],
    right: Expr,
) -> Result<Answer, Error> {
    let ctx = solver.ctx;
    // With complex coefficients the real solutions are among those with
    // complex constants.
    let real = equation.is_real(ctx)? && are_real(ctx, coefficients)?;
    let mut answer = Answer::default();
    let found = match bases(solver, equation.x, coefficients, real) {
        Ok(found) => found,
        Err(error) if crate::is_recoverable(&error) => Err(NoBasis(Outcome::NotFound(
            "a step of the method does not apply",
        ))),
        Err(error) => return Err(error),
    };
    let found = match found {
        Ok(found) => found,
        Err(NoBasis(outcome)) => {
            solver.accept(
                equation,
                Method::RationalCoefficients,
                Err(outcome),
                &mut answer,
            )?;
            if solver.is_zero(right)? {
                answer.special = match special::families(solver, equation.x, coefficients) {
                    Ok(found) => found,
                    Err(error) if crate::is_recoverable(&error) => Vec::new(),
                    Err(error) => return Err(error),
                };
            }
            return Ok(answer);
        }
    };
    // The cases cover the line together, so that the answer is complete
    // only when each of them was solved and proved.
    let mut together = Candidates::complete(Vec::new(), Vec::new());
    let mut method = Method::RationalCoefficients;
    for basis in found {
        method = basis.method;
        let found = match with_right_side(solver, equation, coefficients, right, basis, real) {
            Err(error) if crate::is_recoverable(&error) => Err(Outcome::NotFound(
                "the integrals for the right side are out of reach",
            )),
            found => found?,
        };
        match found {
            Ok(mut own) => {
                together.families.append(&mut own.families);
                together.completeness = together.completeness.and(own.completeness);
            }
            Err(outcome) => {
                together.completeness = Completeness::NotProved;
                answer.attempts.push(Attempt { method, outcome });
            }
        }
    }
    if !together.families.is_empty() {
        solver.accept(equation, method, Ok(together), &mut answer)?;
    }
    Ok(answer)
}

/// Whether every coefficient is real wherever it is defined.
pub(crate) fn are_real(ctx: &Ctx<'_>, coefficients: &[Expr]) -> Result<bool, Error> {
    for &c in coefficients {
        if !build::is_real(ctx, c)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn with_right_side(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    coefficients: &[Expr],
    right: Expr,
    basis: Basis,
    real: bool,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let order = equation.order();
    let constants = solver.symbols(basis.functions.len(), real)?;
    let mut terms = Vec::new();
    for (constant, function) in constants.iter().zip(&basis.functions) {
        terms.push(build::multiply(ctx, &[*constant, *function])?);
    }
    let whole = basis.functions.len() == order;
    if !solver.is_zero(right)? {
        let particular = match rational::particular(solver, equation.x, coefficients, right)? {
            Some(particular) => Some(particular),
            None if whole => variation::particular(
                solver,
                equation.x,
                &basis.functions,
                coefficients[order],
                right,
            )?,
            None => None,
        };
        let Some(particular) = particular else {
            return Ok(Err(Outcome::NotFound(
                "no solution with the right side was found",
            )));
        };
        terms.push(particular);
    }
    let kind = if whole {
        Kind::General
    } else {
        Kind::Particular
    };
    let value = build::add(ctx, &terms)?;
    let family =
        Family::explicit(value, &constants, kind, basis.method).with_conditions(&basis.conditions);
    Ok(Ok(
        if whole && (!real || build::is_real_where(ctx, value, &basis.conditions)?) {
            Candidates::complete(vec![family], basis.nonzero)
        } else {
            Candidates::of(vec![family])
        },
    ))
}

/// Bases of the solutions of `Σ cᵢ y⁽ⁱ⁾ = 0`, one for each case of the
/// signs that the formulas depend on.
pub fn bases(
    solver: &Solver<'_, '_>,
    x: Expr,
    coefficients: &[Expr],
    real: bool,
) -> Result<Result<Vec<Basis>, NoBasis>, Error> {
    let ctx = solver.ctx;
    let order = coefficients.len() - 1;
    let mut scaled = Vec::with_capacity(coefficients.len());
    for (index, c) in coefficients.iter().enumerate() {
        let c = build::divide(ctx, *c, coefficients[order])?;
        scaled.push([
            c,
            build::multiply(ctx, &[c, power_of(ctx, x, order - index)?])?,
        ]);
    }
    // y = exp(r x) for constant coefficients, and y = xʳ where
    // cᵢ xⁿ⁻ⁱ/cₙ is constant.
    for (column, scale) in [(0, Scale::Exponential), (1, Scale::Power)] {
        let mut constant = Vec::with_capacity(scaled.len());
        for pair in &scaled {
            let mut guards = Vec::new();
            let c = build::rewritten(ctx, "cancel", pair[column])?;
            let c = build::unguard(ctx, c, &mut guards)?;
            if build::mentions(ctx, c, x)? {
                break;
            }
            constant.push(c);
        }
        if constant.len() == scaled.len()
            && let Some(found) =
                from_characteristic(solver, x, &constant, coefficients[order], scale, real)?
        {
            return Ok(Ok(found));
        }
    }
    rational::bases(solver, x, coefficients, real)
}

fn power_of(ctx: &Ctx<'_>, x: Expr, n: usize) -> Result<Expr, Error> {
    build::power(ctx, x, n as i64)
}

fn from_characteristic(
    solver: &Solver<'_, '_>,
    x: Expr,
    constant: &[Expr],
    lead: Expr,
    scale: Scale,
    real: bool,
) -> Result<Option<Vec<Basis>>, Error> {
    let ctx = solver.ctx;
    let Some(parameters) = reading::parameters(ctx, x, constant)? else {
        return Ok(None);
    };
    let k = ParameterField::new(ctx, parameters.expressions.len());
    k.recording.set(true);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, x, &parameters)?;
    let mut polynomial: Polynomial<Constant> = Polynomial::zero();
    for (index, c) in constant.iter().enumerate() {
        let value = reader.read(*c)?;
        let value = f
            .constant_value(&value)
            .ok_or_else(|| crate::internal("a constant coefficient depends on x"))?;
        let basis = match scale {
            Scale::Exponential => Polynomial::monomial(&k, k.one(), index),
            Scale::Power => crate::operator::falling_factorial(&k, index)?,
        };
        let term = crate::polynomial::scale(&k, &basis, &value)?;
        polynomial = crate::polynomial::add(&k, &polynomial, &term)?;
    }
    let Some(cases) = cases(solver, &reader, &polynomial, real)? else {
        return Ok(None);
    };
    let method = match scale {
        Scale::Exponential => Method::ConstantCoefficients,
        Scale::Power => Method::Euler,
    };
    let mut nonzero = vec![lead];
    nonzero.extend(reader.recorded()?);
    let mut found = Vec::new();
    for case in cases {
        let mut all = nonzero.clone();
        all.extend(case.nonzero.iter().copied());
        found.push(Basis {
            functions: independent_functions(solver, x, &case.modes, scale, real)?,
            conditions: case.conditions,
            nonzero: all,
            method,
        });
    }
    Ok(Some(found))
}
