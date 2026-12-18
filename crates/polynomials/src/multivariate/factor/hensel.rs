//! Multivariate Hensel lifting modulo p with known leading coefficients
//! (Wang 1978; Geddes, Czapor, and Labahn, algorithm 6.4).
//!
//! The other variables are shifted so the evaluation point is zero; then
//! lifting in `y_j` corrects the factors one power of `y_j` at a time by
//! solving a Diophantine equation in the earlier variables. Each factor's
//! leading coefficient in `x` is imposed up front, which makes the lift
//! unique: when `F` has factors reducing to the starting images, the lift
//! is their image modulo p. A nonzero error after the degree bound means
//! no such factorization exists (a spurious split of the univariate image).

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::diophantine::Levels;
use crate::multivariate::modular::ModularMultivariate;
use crate::{IntegerPolynomial, ModularPolynomial, MultivariateIntegerPolynomial, PolynomialError};

/// The problem: `target = Π factors` with factor `i` reducing to
/// `starts[i]` at `y = point` and having leading coefficient (in `x =
/// x_0`) `leads[i]`.
pub(crate) struct Lifting<'a> {
    pub(crate) target: &'a MultivariateIntegerPolynomial,
    pub(crate) point: &'a [Integer],
    pub(crate) starts: &'a [IntegerPolynomial],
    pub(crate) leads: &'a [MultivariateIntegerPolynomial],
}

/// The lifted factors modulo `prime`, or `None` when the images are not
/// coprime modulo `prime` or the lift does not multiply back.
pub(crate) fn lift(
    problem: &Lifting<'_>,
    prime: u64,
    run: &Run,
) -> Result<Option<Vec<ModularMultivariate>>, PolynomialError> {
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let count = problem.target.variable_count();
    let others = count - 1;
    let shifts = residues(problem.point, modulus);
    let target = translate(
        &ModularMultivariate::from_integer(problem.target, modulus),
        &shifts,
        false,
        run,
    )?;
    let mut leads = Vec::with_capacity(problem.leads.len());
    for lead in problem.leads {
        leads.push(translate(
            &ModularMultivariate::from_integer(lead, modulus),
            &shifts,
            false,
            run,
        )?);
    }
    let mut factors = Vec::with_capacity(problem.starts.len());
    let mut degrees = Vec::with_capacity(problem.starts.len());
    for start in problem.starts {
        let image = ModularPolynomial::from_integer_polynomial(start, modulus);
        degrees.push(image.degree().unwrap_or(0) as u32);
        factors.push(ModularMultivariate::from_univariate(&image, count, 0));
    }
    let mut bounds = vec![0; count];
    let mut variable = 1;
    while variable < count {
        bounds[variable] = target.degree_in(variable);
        variable += 1;
    }
    let mut stage = 1;
    while stage <= others {
        run.check()?;
        let Some(lifted) = lift_stage(&target, &leads, &factors, &degrees, &bounds, stage, run)?
        else {
            return Ok(None);
        };
        factors = lifted;
        stage += 1;
    }
    let mut product = ModularMultivariate::constant(modulus, count, 1);
    for factor in &factors {
        product = product.multiply(factor, run)?;
    }
    if product != target {
        return Ok(None);
    }
    let mut result = Vec::with_capacity(factors.len());
    for factor in &factors {
        result.push(translate(factor, &shifts, true, run)?);
    }
    Ok(Some(result))
}

/// Lifts factors in `x, y_1..y_{stage-1}` to `x, y_1..y_stage`.
fn lift_stage(
    target: &ModularMultivariate,
    leads: &[ModularMultivariate],
    factors: &[ModularMultivariate],
    degrees: &[u32],
    bounds: &[u32],
    stage: usize,
    run: &Run,
) -> Result<Option<Vec<ModularMultivariate>>, PolynomialError> {
    let count = target.variable_count;
    let goal = without_later(target, stage);
    let Some(levels) = Levels::new(factors, stage - 1, bounds, run)? else {
        return Ok(None);
    };
    let mut current = Vec::with_capacity(factors.len());
    let mut index = 0;
    while index < factors.len() {
        let lead = without_later(&leads[index], stage).shift_up(0, degrees[index]);
        let rest = without_top(&factors[index], degrees[index]);
        current.push(rest.add(&lead));
        index += 1;
    }
    let mut error = goal.subtract(&product(&current, target, run)?);
    let mut power = 1;
    while power <= bounds[stage] && !error.is_zero() {
        run.check()?;
        let coefficient = error.coefficient_in(stage, power);
        if !coefficient.is_zero() {
            let delta = levels.solve(&coefficient, stage - 1, run)?;
            let mut index = 0;
            while index < current.len() {
                current[index] = current[index].add(&delta[index].shift_up(stage, power));
                index += 1;
            }
            error = goal.subtract(&product(&current, target, run)?);
        }
        power += 1;
    }
    let _ = count;
    Ok(Some(current))
}

fn product(
    factors: &[ModularMultivariate],
    like: &ModularMultivariate,
    run: &Run,
) -> Result<ModularMultivariate, PolynomialError> {
    let mut result = ModularMultivariate::constant(like.modulus, like.variable_count, 1);
    for factor in factors {
        result = result.multiply(factor, run)?;
    }
    Ok(result)
}

/// `polynomial` with `y_{stage+1}..` set to zero.
fn without_later(polynomial: &ModularMultivariate, stage: usize) -> ModularMultivariate {
    let mut result = polynomial.clone();
    let mut variable = stage + 1;
    while variable < polynomial.variable_count {
        result = result.truncate(variable, 0);
        variable += 1;
    }
    result
}

/// The terms of `x`-degree below `degree`.
fn without_top(polynomial: &ModularMultivariate, degree: u32) -> ModularMultivariate {
    if degree == 0 {
        return ModularMultivariate::zero(polynomial.modulus, polynomial.variable_count);
    }
    polynomial.truncate(0, degree - 1)
}

fn residues(point: &[Integer], modulus: Modulus) -> Vec<u64> {
    let mut result = Vec::with_capacity(point.len());
    for value in point {
        result.push(remainder_u64(value, modulus.value()));
    }
    result
}

/// `y_v -> y_v + point_v` (or `- point_v` when `back`) for `v = 1..`.
fn translate(
    polynomial: &ModularMultivariate,
    shifts: &[u64],
    back: bool,
    run: &Run,
) -> Result<ModularMultivariate, PolynomialError> {
    let modulus = polynomial.modulus;
    let mut result = polynomial.clone();
    let mut index = 0;
    while index < shifts.len() {
        let shift = if back {
            modulus.negate(shifts[index])
        } else {
            shifts[index]
        };
        result = result.translate(index + 1, shift, run)?;
        index += 1;
    }
    Ok(result)
}
