//! Multivariate Hensel lifting modulo p with known leading coefficients
//! (Wang 1978; Geddes, Czapor, and Labahn, algorithm 6.4), in the form of
//! Monagan and Tuncer ("Using sparse interpolation in Hensel lifting",
//! 2016; "Sparse multivariate Hensel lifting", 2018).
//!
//! The variables come back one at a time. To restore `y_s`, the target and
//! the factors are expanded in powers of `y_s - α_s`, the other restored
//! variables staying as they are, so that sparse factors stay sparse. The
//! coefficient of each power follows from a Diophantine equation in the
//! earlier variables. Its solution usually has the monomials of the one
//! before, which [`SparseEquations`] exploits; the dense method of
//! [`Levels`] remains when it doesn't.
//!
//! Each factor's leading coefficient in `x` is imposed up front, which
//! makes the lift unique: when `F` has factors reducing to the starting
//! images, the lift is their image modulo p. Every coefficient of the
//! product is compared with the target's, so a lift that is returned
//! multiplies back modulo p, and one that fails means that no such
//! factorization exists (a spurious split of the univariate image).

use std::collections::{BTreeMap, BTreeSet};

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::diophantine::Levels;
use super::sparse_diophantine::{Form, SparseEquations};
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

/// Coefficients of the powers of `y_s - α_s`, lowest first.
type Expansion = Vec<ModularMultivariate>;

/// The lifted factors modulo `prime`, or `None` when the images are not
/// coprime modulo `prime` or the lift does not multiply back.
pub(crate) fn lift(
    problem: &Lifting<'_>,
    prime: u64,
    run: &Run,
) -> Result<Option<Vec<ModularMultivariate>>, PolynomialError> {
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let count = problem.target.variable_count();
    let shifts: Vec<u64> = problem
        .point
        .iter()
        .map(|value| remainder_u64(value, prime))
        .collect();
    let targets = restrictions(problem.target, &shifts, modulus, run)?;
    let mut leads = Vec::with_capacity(problem.leads.len());
    for lead in problem.leads {
        leads.push(restrictions(lead, &shifts, modulus, run)?);
    }
    let bounds: Vec<u32> = (0..count)
        .map(|variable| targets[count - 1].degree_in(variable))
        .collect();
    let mut factors = Vec::with_capacity(problem.starts.len());
    let mut degrees = Vec::with_capacity(problem.starts.len());
    for start in problem.starts {
        let image = ModularPolynomial::from_integer_polynomial(start, modulus);
        degrees.push(image.degree().unwrap_or(0) as u32);
        factors.push(ModularMultivariate::from_univariate(&image, count, 0));
    }
    for stage in 1..count {
        run.check()?;
        let goal = targets[stage].expand_at(stage, shifts[stage - 1], run)?;
        let mut stage_leads = Vec::with_capacity(leads.len());
        for (lead, &degree) in leads.iter().zip(&degrees) {
            let expansion = lead[stage].expand_at(stage, shifts[stage - 1], run)?;
            stage_leads.push(
                expansion
                    .iter()
                    .map(|coefficient| coefficient.shift_up(0, degree))
                    .collect::<Expansion>(),
            );
        }
        // The leading coefficients at `α_s` replace those of the factors.
        for ((factor, lead), &degree) in factors.iter_mut().zip(&stage_leads).zip(&degrees) {
            let rest = without_top(factor, degree);
            *factor = match lead.first() {
                Some(lead) => rest.add(lead),
                None => rest,
            };
        }
        let equations = Equations::new(&factors, stage - 1, &shifts, &bounds);
        let Some(lifted) = lift_stage(&goal, &stage_leads, &factors, equations, run)? else {
            return Ok(None);
        };
        factors = lifted
            .iter()
            .map(|expansion| {
                ModularMultivariate::contract_at(expansion, stage, shifts[stage - 1], run)
            })
            .collect::<Result<_, _>>()?;
    }
    if count == 1 {
        // Nothing to lift: the images must already multiply to the target.
        let mut product = ModularMultivariate::constant(modulus, count, 1);
        for factor in &factors {
            product = product.multiply(factor, run)?;
        }
        if product != targets[0] {
            return Ok(None);
        }
    }
    Ok(Some(factors))
}

/// `polynomial` modulo p with all but the first `s` of the variables after
/// `x` at the point, for `s = 0, 1, ...`.
fn restrictions(
    polynomial: &MultivariateIntegerPolynomial,
    shifts: &[u64],
    modulus: Modulus,
    run: &Run,
) -> Result<Vec<ModularMultivariate>, PolynomialError> {
    let mut result = vec![ModularMultivariate::from_integer(polynomial, modulus)];
    for variable in (1..=shifts.len()).rev() {
        run.check()?;
        let last = &result[result.len() - 1];
        let next = last.evaluate_variable(variable, shifts[variable - 1]);
        result.push(next);
    }
    result.reverse();
    Ok(result)
}

/// The expansions of the factors whose product has expansion `goal`, or
/// `None` when there are none with these leading coefficients and starts.
fn lift_stage(
    goal: &[ModularMultivariate],
    leads: &[Expansion],
    starts: &[ModularMultivariate],
    mut equations: Equations<'_>,
    run: &Run,
) -> Result<Option<Vec<Expansion>>, PolynomialError> {
    let zero = ModularMultivariate::zero(starts[0].modulus, starts[0].variable_count);
    let at = |expansion: &[ModularMultivariate], power: usize| {
        expansion
            .get(power)
            .cloned()
            .unwrap_or_else(|| zero.clone())
    };
    let mut factors: Vec<Expansion> = starts.iter().map(|start| vec![start.clone()]).collect();
    // products[m]: the expansion of the product of the first m + 1 factors.
    let mut products: Vec<Expansion> = vec![Vec::new(); starts.len()];
    extend_products(&mut products, &factors, 0, &zero, run)?;
    let last = starts.len() - 1;
    if products[last][0] != at(goal, 0) {
        return Ok(None);
    }
    for power in 1..goal.len() {
        run.check()?;
        for (factor, lead) in factors.iter_mut().zip(leads) {
            factor.push(at(lead, power));
        }
        extend_products(&mut products, &factors, power, &zero, run)?;
        let error = goal[power].subtract(&products[last][power]);
        if error.is_zero() {
            continue;
        }
        // The correction σ_m of each factor changes the product of the
        // first m + 1 linearly at this power.
        let correct = |corrections: &[ModularMultivariate]| {
            let mut changes: Vec<ModularMultivariate> = Vec::with_capacity(corrections.len());
            for (index, correction) in corrections.iter().enumerate() {
                let change = match changes.last() {
                    None => correction.clone(),
                    Some(before) => before
                        .multiply(&starts[index], run)?
                        .add(&products[index - 1][0].multiply(correction, run)?),
                };
                changes.push(change);
            }
            Ok::<_, PolynomialError>((changes.last() == Some(&error)).then_some(changes))
        };
        let Some((corrections, changes)) = equations.solve(&error, correct, run)? else {
            return Ok(None);
        };
        for (factor, correction) in factors.iter_mut().zip(&corrections) {
            factor[power] = factor[power].add(correction);
        }
        for (product, change) in products.iter_mut().zip(&changes) {
            product[power] = product[power].add(change);
        }
    }
    // Beyond the target's degree the product must vanish.
    let degree: usize = factors
        .iter()
        .map(|factor| factor.iter().rposition(|c| !c.is_zero()).unwrap_or(0))
        .sum();
    for power in goal.len()..=degree {
        extend_products(&mut products, &factors, power, &zero, run)?;
        if !products[last][power].is_zero() {
            return Ok(None);
        }
    }
    Ok(Some(factors))
}

/// Appends the coefficients at `power`, each from the ones before it.
fn extend_products(
    products: &mut [Expansion],
    factors: &[Expansion],
    power: usize,
    zero: &ModularMultivariate,
    run: &Run,
) -> Result<(), PolynomialError> {
    for index in 0..factors.len() {
        let coefficient = if index == 0 {
            factors[0]
                .get(power)
                .cloned()
                .unwrap_or_else(|| zero.clone())
        } else {
            let mut sum = zero.clone();
            for (low, left) in products[index - 1][..=power].iter().enumerate() {
                let Some(right) = factors[index].get(power - low) else {
                    continue;
                };
                if !left.is_zero() && !right.is_zero() {
                    sum = sum.add(&left.multiply(right, run)?);
                }
            }
            sum
        };
        products[index].push(coefficient);
    }
    Ok(())
}

/// The Diophantine equations of one stage: every right side has the same
/// factors `a_i` in `x, y_1..y_level`.
struct Equations<'a> {
    factors: &'a [ModularMultivariate],
    level: usize,
    shifts: &'a [u64],
    bounds: &'a [u32],
    sparse: SparseEquations,
    dense: Option<Levels>,
    /// The monomials of each factor's last nonzero correction, at first of
    /// the factor itself, and of all corrections so far.
    recent: Vec<Form>,
    seen: Vec<BTreeSet<Vec<u32>>>,
}

impl<'a> Equations<'a> {
    fn new(
        factors: &'a [ModularMultivariate],
        level: usize,
        shifts: &'a [u64],
        bounds: &'a [u32],
    ) -> Equations<'a> {
        let recent: Vec<Form> = factors
            .iter()
            .map(|factor| {
                let degree = factor.degree_in(0);
                factor
                    .terms
                    .iter()
                    .filter(|(exponents, _)| exponents[0] < degree)
                    .map(|(exponents, _)| exponents.clone())
                    .collect()
            })
            .collect();
        let seen = recent
            .iter()
            .map(|form| form.iter().cloned().collect())
            .collect();
        Equations {
            factors,
            level,
            shifts,
            bounds,
            sparse: SparseEquations::new(factors, level),
            dense: None,
            recent,
            seen,
        }
    }

    /// Corrections that `verify` accepts, with what it made of them, or
    /// `None` when the equation has no solution within the degree bounds.
    fn solve<T>(
        &mut self,
        right: &ModularMultivariate,
        verify: impl Fn(&[ModularMultivariate]) -> Result<Option<T>, PolynomialError>,
        run: &Run,
    ) -> Result<Option<(Vec<ModularMultivariate>, T)>, PolynomialError> {
        if self.level > 0 {
            if let Some(found) = self.solve_sparse(right, false, &verify, run)? {
                return Ok(Some(found));
            }
            let recent: usize = self.recent.iter().map(Vec::len).sum();
            let seen: usize = self.seen.iter().map(BTreeSet::len).sum();
            if seen > recent
                && let Some(found) = self.solve_sparse(right, true, &verify, run)?
            {
                return Ok(Some(found));
            }
        }
        let Some(solution) = self.solve_dense(right, run)? else {
            return Ok(None);
        };
        let Some(verified) = verify(&solution)? else {
            return Ok(None);
        };
        self.record(&solution);
        Ok(Some((solution, verified)))
    }

    fn solve_sparse<T>(
        &mut self,
        right: &ModularMultivariate,
        all: bool,
        verify: &impl Fn(&[ModularMultivariate]) -> Result<Option<T>, PolynomialError>,
        run: &Run,
    ) -> Result<Option<(Vec<ModularMultivariate>, T)>, PolynomialError> {
        let union: Vec<Form>;
        let forms = if all {
            union = self
                .seen
                .iter()
                .map(|form| form.iter().cloned().collect())
                .collect();
            &union
        } else {
            &self.recent
        };
        // The dense method solves at most one univariate equation for each
        // monomial in `y` within the degree bounds, the sparse one as many
        // as the widest coefficient of a power of `x` has terms.
        let box_size = self.bounds[1..=self.level]
            .iter()
            .fold(1usize, |size, &bound| {
                size.saturating_mul(bound as usize + 1)
            });
        if forms.iter().map(widest).max().unwrap_or(0) >= box_size {
            return Ok(None);
        }
        let Some(solution) = self.sparse.solve(right, forms, run)? else {
            return Ok(None);
        };
        let Some(verified) = verify(&solution)? else {
            return Ok(None);
        };
        self.record(&solution);
        Ok(Some((solution, verified)))
    }

    fn solve_dense(
        &mut self,
        right: &ModularMultivariate,
        run: &Run,
    ) -> Result<Option<Vec<ModularMultivariate>>, PolynomialError> {
        let shifts = &self.shifts[..self.level];
        let levels = match self.dense.take() {
            Some(levels) => levels,
            None => {
                let mut factors = Vec::with_capacity(self.factors.len());
                for factor in self.factors {
                    factors.push(translate(factor, shifts, false, run)?);
                }
                let Some(levels) = Levels::new(&factors, self.level, self.bounds, run)? else {
                    return Ok(None);
                };
                levels
            }
        };
        let right = translate(right, shifts, false, run)?;
        let solution = levels.solve(&right, self.level, run)?;
        self.dense = Some(levels);
        let mut result = Vec::with_capacity(solution.len());
        for correction in &solution {
            result.push(translate(correction, shifts, true, run)?);
        }
        Ok(Some(result))
    }

    fn record(&mut self, solution: &[ModularMultivariate]) {
        for ((recent, seen), correction) in self.recent.iter_mut().zip(&mut self.seen).zip(solution)
        {
            if correction.is_zero() {
                continue;
            }
            *recent = correction
                .terms
                .iter()
                .map(|(exponents, _)| exponents.clone())
                .collect();
            seen.extend(recent.iter().cloned());
        }
    }
}

/// The largest number of monomials with one power of `x`.
fn widest(form: &Form) -> usize {
    let mut counts = BTreeMap::new();
    for exponents in form {
        *counts.entry(exponents[0]).or_insert(0usize) += 1;
    }
    counts.into_values().max().unwrap_or(0)
}

/// The terms of `x`-degree below `degree`.
fn without_top(polynomial: &ModularMultivariate, degree: u32) -> ModularMultivariate {
    if degree == 0 {
        return ModularMultivariate::zero(polynomial.modulus, polynomial.variable_count);
    }
    polynomial.truncate(0, degree - 1)
}

/// `y_v -> y_v + point_v` (or `- point_v` when `back`) for the variables
/// that `shifts` covers.
fn translate(
    polynomial: &ModularMultivariate,
    shifts: &[u64],
    back: bool,
    run: &Run,
) -> Result<ModularMultivariate, PolynomialError> {
    let modulus = polynomial.modulus;
    let mut result = polynomial.clone();
    for (index, &shift) in shifts.iter().enumerate() {
        let shift = if back { modulus.negate(shift) } else { shift };
        result = result.translate(index + 1, shift, run)?;
    }
    Ok(result)
}
