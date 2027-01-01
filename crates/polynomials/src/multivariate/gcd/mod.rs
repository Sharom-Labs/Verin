//! Greatest common divisors over the integers with cofactors.
//!
//! Integer contents and monomial factors are split off; the variables
//! either polynomial uses are reordered by decreasing degree. One variable
//! uses dense modular gcd only if the span fits. Several first try what is cheap
//! to see: one dividing the other, or a proof that the two are coprime
//! (univariate images modulo a prime); then the heuristic gcd (a few big
//! integer evaluations, fast on sparse inputs and moderate degrees), then
//! Brown's modular algorithm, which finishes up to its degree limits and
//! is undecided beyond them (with sparse images
//! after the first and an early trial division, so a small gcd costs
//! little). Both return only cofactors that multiply back exactly.

mod brown;
mod coprime;
mod dense_division;
mod heuristic;
pub(crate) mod modular;
mod sparse;

pub(crate) use brown::{MAXIMUM_UNUSABLE_PRIMES, combine};

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::exact_division::{confirm_division, divide_exactly};
use super::variables::{
    degrees, divide_coefficients, is_constant, restore_variables, scale, select_variables,
};
use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::{IntegerPolynomial, PolynomialError};

/// From this many variables, or this dense grid size, monomial factors
/// are split off and divisibility is checked first; coprimality only from
/// this grid size.
const MANY_VARIABLES: usize = 4;
const LARGE_GRID: u64 = 10_000;

type Triple = (
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
);

impl MultivariateIntegerPolynomial {
    /// `(g, self / g, other / g)` with `g` the greatest common divisor,
    /// its leading term (in the polynomials' order) positive. When both
    /// are zero, `g` and both cofactors are zero (`0 = 0 * 0`).
    pub fn gcd(
        &self,
        other: &MultivariateIntegerPolynomial,
        run: &Run,
    ) -> Result<Triple, PolynomialError> {
        if self.variable_count() != other.variable_count() || self.order() != other.order() {
            return Err(PolynomialError::DifferentRings);
        }
        run.check()?;
        let count = self.variable_count();
        let order = self.order();
        if self.is_zero() || other.is_zero() {
            return Ok(with_zero(self, other));
        }
        let left_content = self.content(run)?;
        let right_content = other.content(run)?;
        let content = left_content.gcd(&right_content, run)?;
        let left =
            divide_coefficients(self, &left_content, run)?.with_order(MonomialOrder::Lexicographic);
        let right = divide_coefficients(other, &right_content, run)?
            .with_order(MonomialOrder::Lexicographic);
        // Monomial factors: x^k p and x^m q have gcd x^min(k, m) gcd(p, q)
        // when x divides neither p nor q. Dividing them out first keeps
        // high powers of a variable from widening Brown's dense grid; on a
        // small grid it would cost more than it saves.
        let (left_shift, right_shift) = if large(&left, &right) {
            (lowest_exponents(&left), lowest_exponents(&right))
        } else {
            (None, None)
        };
        let left = match &left_shift {
            Some(by) => shift(left, by, false)?,
            None => left,
        };
        let right = match &right_shift {
            Some(by) => shift(right, by, false)?,
            None => right,
        };
        let chosen = choose_variables(&left, &right);
        let (gcd, left, right) = if is_constant(&left) || is_constant(&right) {
            let one = MultivariateIntegerPolynomial::constant(count, order, Integer::ONE);
            (one, left.with_order(order), right.with_order(order))
        } else if chosen.len() == 1 {
            let index = chosen[0];
            let (g, a, b) = univariate(&left, &right, index, run)?;
            if order == g.order() {
                (g, a, b)
            } else {
                (
                    g.with_order(order),
                    a.with_order(order),
                    b.with_order(order),
                )
            }
        } else {
            let left_selected = select_variables(&left, &chosen)?;
            let right_selected = select_variables(&right, &chosen)?;
            let (gcd, left, right) = primitive_gcd(&left_selected, &right_selected, run)?;
            (
                restore_variables(&gcd, &chosen, count, order)?,
                restore_variables(&left, &chosen, count, order)?,
                restore_variables(&right, &chosen, count, order)?,
            )
        };
        let (gcd, left, right) = if left_shift.is_none() && right_shift.is_none() {
            (gcd, left, right)
        } else {
            let zero = vec![0; count];
            let left_shift = left_shift.unwrap_or_else(|| zero.clone());
            let right_shift = right_shift.unwrap_or(zero);
            let common: Vec<u32> = left_shift
                .iter()
                .zip(&right_shift)
                .map(|(a, b)| *a.min(b))
                .collect();
            let rest = |shift: &[u32]| -> Vec<u32> {
                shift.iter().zip(&common).map(|(a, c)| a - c).collect()
            };
            (
                shift(gcd, &common, true)?,
                shift(left, &rest(&left_shift), true)?,
                shift(right, &rest(&right_shift), true)?,
            )
        };
        let left_scale = left_content.divide_floor(&content, run)?.0;
        let right_scale = right_content.divide_floor(&content, run)?.0;
        let negative = gcd.leading_term().is_some_and(|term| term.1.is_negative());
        let sign = if negative {
            Integer::from_i64(-1)
        } else {
            Integer::ONE
        };
        Ok((
            scale(&gcd, &content.multiply(&sign, run)?, run)?,
            scale(&left, &left_scale.multiply(&sign, run)?, run)?,
            scale(&right, &right_scale.multiply(&sign, run)?, run)?,
        ))
    }
}

/// The lowest exponent of each variable over the terms, or `None` when
/// all are zero (allocating nothing then). In lexicographic order the
/// last term is the smallest: a constant term there settles it at once.
pub(super) fn lowest_exponents(polynomial: &MultivariateIntegerPolynomial) -> Option<Vec<u32>> {
    let (last, _) = polynomial.terms().last()?;
    let lowest = |variable: usize| {
        polynomial
            .terms()
            .iter()
            .map(|(monomial, _)| monomial.exponents()[variable])
            .min()
            .unwrap_or(0)
    };
    let count = polynomial.variable_count();
    let first = last
        .exponents()
        .iter()
        .enumerate()
        .position(|(variable, &exponent)| exponent > 0 && lowest(variable) > 0)?;
    Some(
        (0..count)
            .map(|variable| {
                if variable < first {
                    0
                } else {
                    lowest(variable)
                }
            })
            .collect(),
    )
}

/// `polynomial` times (or, without `up`, divided by) the monomial with
/// exponents `by`.
pub(super) fn shift(
    polynomial: MultivariateIntegerPolynomial,
    by: &[u32],
    up: bool,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    if by.iter().all(|&exponent| exponent == 0) {
        return Ok(polynomial);
    }
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = monomial.exponents().to_vec();
        for (exponent, &step) in exponents.iter_mut().zip(by) {
            *exponent = if up {
                exponent
                    .checked_add(step)
                    .ok_or(PolynomialError::ExponentOverflow)?
            } else {
                *exponent - step
            };
        }
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    MultivariateIntegerPolynomial::new(polynomial.variable_count(), polynomial.order(), terms)
}

/// `gcd(0, b) = ±b` with cofactors `0` and `±1`.
fn with_zero(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
) -> Triple {
    let count = left.variable_count();
    let order = left.order();
    let zero = MultivariateIntegerPolynomial::zero(count, order);
    if left.is_zero() && right.is_zero() {
        return (zero.clone(), zero.clone(), zero);
    }
    let nonzero = if left.is_zero() { right } else { left };
    let negative = nonzero
        .leading_term()
        .is_some_and(|term| term.1.is_negative());
    let (gcd, unit) = if negative {
        (
            nonzero.negate(),
            MultivariateIntegerPolynomial::constant(count, order, Integer::from_i64(-1)),
        )
    } else {
        (
            nonzero.clone(),
            MultivariateIntegerPolynomial::constant(count, order, Integer::ONE),
        )
    };
    if left.is_zero() {
        (gcd, zero, unit)
    } else {
        (gcd, unit, zero)
    }
}

/// The variables either polynomial uses, by decreasing degree (ties by
/// index): the first is Brown's main variable.
pub(crate) fn choose_variables(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
) -> Vec<usize> {
    let left_degrees = degrees(left);
    let right_degrees = degrees(right);
    let mut used = Vec::new();
    let mut index = 0;
    while index < left_degrees.len() {
        let degree = left_degrees[index].max(right_degrees[index]);
        if degree > 0 {
            used.push((degree, index));
        }
        index += 1;
    }
    used.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    used.into_iter().map(|(_, index)| index).collect()
}

/// The gcd of primitive nonconstant polynomials using all their
/// variables, lexicographic; sign not normalized.
fn primitive_gcd(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Triple, PolynomialError> {
    let count = left.variable_count();
    let steps = deflation(&[left, right]);
    if steps.iter().any(|&step| step > 1) {
        let left = deflate(left, &steps, false)?;
        let right = deflate(right, &steps, false)?;
        let (gcd, left, right) = primitive_gcd(&left, &right, run)?;
        return Ok((
            deflate(&gcd, &steps, true)?,
            deflate(&left, &steps, true)?,
            deflate(&right, &steps, true)?,
        ));
    }
    // With few variables and a small dense grid the heuristic gcd is fast
    // and these checks would only add to it. Otherwise its evaluation
    // points grow with every level, and the cheap cases are worth seeing
    // first: one dividing the other (equal inputs, a factor and its
    // multiple; the end terms rule most other pairs out, and the division
    // stops at the first term that does not divide), or, on a large grid,
    // a proof from univariate images modulo a prime that the two are
    // coprime.
    let (used, grid) = size(left, right);
    if grid >= 1024
        && let Some(result) = super::factor::linear_projection::try_gcd(left, right, run)?
    {
        return Ok(result);
    }
    // A cheap fraction-free first step can settle dense inputs before
    // paying for evaluation, interpolation, or sparse heap division.
    if grid >= 1024
        && let Some(result) = leading_cancellation(left, right, run)?
    {
        return Ok(result);
    }
    if (used >= MANY_VARIABLES || grid >= LARGE_GRID)
        && left.terms().len().min(right.terms().len()) >= super::linear_division::MIN_TERMS
    {
        match quadratic_remainder(left, right, run) {
            Ok(Some(result)) => return Ok(result),
            Ok(None) | Err(PolynomialError::ExponentOverflow) => {}
            Err(error) => return Err(error),
        }
    }
    if used >= MANY_VARIABLES || grid >= LARGE_GRID {
        let one = || {
            MultivariateIntegerPolynomial::constant(
                count,
                MonomialOrder::Lexicographic,
                Integer::ONE,
            )
        };
        if let Some(quotient) = divides(right, left, run)? {
            return Ok((right.clone(), quotient, one()));
        }
        if let Some(quotient) = divides(left, right, run)? {
            return Ok((left.clone(), one(), quotient));
        }
        if grid >= LARGE_GRID && coprime::coprime(left, right, run)? {
            return Ok((one(), left.clone(), right.clone()));
        }
    }
    if let Some(result) = heuristic::heuristic_gcd(left, right, count, run)? {
        return Ok(result);
    }
    brown::brown_gcd(left, right, run)
}

/// Try the first fraction-free remainder when the leading terms match.
/// Every common divisor divides the difference. If its primitive part
/// divides one input, it also divides the other and is necessarily maximal.
fn leading_cancellation(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    if left.leading_term() != right.leading_term() {
        return Ok(None);
    }
    let difference = left.subtract(right)?;
    if difference.is_zero()
        || difference.total_degree() >= left.total_degree().min(right.total_degree())
    {
        return Ok(None);
    }
    let content = difference.content(run)?;
    let divisor = divide_coefficients(&difference, &content, run)?;
    let left_quotient = match dense_division::quotient(left, &divisor, run)? {
        Some(quotient) => quotient,
        None => match super::linear_division::quotient(left, &divisor, run) {
            Ok(Some(quotient)) => quotient,
            Ok(None) | Err(PolynomialError::ExponentOverflow) => return Ok(None),
            Err(error) => return Err(error),
        },
    };
    let constant =
        MultivariateIntegerPolynomial::constant(left.variable_count(), left.order(), content);
    let right_quotient = left_quotient.subtract(&constant)?;
    Ok(Some((divisor, left_quotient, right_quotient)))
}

/// Over the coefficient ring in all variables but `x`, reduce two
/// monic quadratics by subtraction. A genuine degree-one gcd must be
/// the monic part of the resulting linear polynomial. Dividing there
/// first avoids interpolation on the bounds of the other variables.
fn quadratic_remainder(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    use super::linear_division as blocks;
    let x = blocks::variable(left, None, 2);
    let Some(x) = x.filter(|&x| Some(x) == blocks::variable(right, None, 2)) else {
        return Ok(None);
    };
    let Some([constant, coefficient, _]) = blocks::coefficients(&left.subtract(right)?, x) else {
        return Ok(None);
    };
    if coefficient.is_zero() {
        return Ok(None);
    }
    let Some(h) = confirm_division(&constant, &coefficient, run)? else {
        return Ok(None);
    };
    let power = Monomial::one(left.variable_count()).with_exponent(x, 1);
    let linear = MultivariateIntegerPolynomial::new(
        left.variable_count(),
        left.order(),
        vec![(power, Integer::ONE)],
    )?;
    let divisor = h.add(&linear)?;
    let Some(a) = blocks::quotient_in(left, &divisor, x, run)? else {
        return Ok(None);
    };
    let b = a.subtract(&coefficient)?;
    Ok(Some((divisor, a, b)))
}

/// The number of variables the inputs use and the size of the dense grid
/// they fit in (the product of the degrees plus one).
fn size(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
) -> (usize, u64) {
    let highest = |polynomial: &MultivariateIntegerPolynomial, variable: usize| {
        polynomial
            .terms()
            .iter()
            .map(|(monomial, _)| monomial.exponents()[variable])
            .max()
            .unwrap_or(0)
    };
    let mut used = 0;
    let mut grid = 1u64;
    for variable in 0..left.variable_count() {
        let degree = highest(left, variable).max(highest(right, variable));
        if degree > 0 {
            used += 1;
            grid = grid.saturating_mul(u64::from(degree) + 1);
        }
    }
    (used, grid)
}

/// Whether the inputs use many variables or fill a large dense grid: then
/// the heuristic gcd's evaluation points grow large, and Brown's grid with
/// them.
fn large(left: &MultivariateIntegerPolynomial, right: &MultivariateIntegerPolynomial) -> bool {
    let (used, grid) = size(left, right);
    used >= MANY_VARIABLES || grid >= LARGE_GRID
}

/// `multiple / divisor` when `divisor` divides `multiple`; degrees are
/// compared first.
fn divides(
    divisor: &MultivariateIntegerPolynomial,
    multiple: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<MultivariateIntegerPolynomial>, PolynomialError> {
    // In lexicographic order the first and last terms of a product are
    // the products of the factors' first and last terms.
    let below = |low: &Monomial, high: &Monomial| {
        low.exponents()
            .iter()
            .zip(high.exponents())
            .all(|(low, high)| low <= high)
    };
    let (Some(first), Some(last)) = (divisor.terms().first(), divisor.terms().last()) else {
        return Ok(None);
    };
    let (Some(multiple_first), Some(multiple_last)) =
        (multiple.terms().first(), multiple.terms().last())
    else {
        return Ok(None);
    };
    let fits = divisor.terms().len() <= multiple.terms().len()
        && below(&first.0, &multiple_first.0)
        && below(&last.0, &multiple_last.0)
        && (0..divisor.variable_count()).all(|variable| {
            let highest = |polynomial: &MultivariateIntegerPolynomial| {
                polynomial
                    .terms()
                    .iter()
                    .map(|(monomial, _)| monomial.exponents()[variable])
                    .max()
                    .unwrap_or(0)
            };
            highest(divisor) <= highest(multiple)
        });
    if !fits {
        return Ok(None);
    }
    // Equal leading monomials leave only a constant quotient: the
    // monomials must agree and the coefficients be proportional.
    if first.0 == multiple_first.0 {
        if divisor.terms().len() != multiple.terms().len() {
            return Ok(None);
        }
        for ((monomial, coefficient), (multiple_monomial, multiple_coefficient)) in
            divisor.terms().iter().zip(multiple.terms())
        {
            if monomial != multiple_monomial
                || multiple_coefficient.multiply(&first.1, run)?
                    != coefficient.multiply(&multiple_first.1, run)?
            {
                return Ok(None);
            }
        }
    }
    confirm_division(multiple, divisor, run)
}

/// For each variable, the gcd of its exponents in all the polynomials
/// (1 when absent). A gcd of polynomials in `x^k` is one in `x^k`, so
/// substituting `x^k -> x` first lowers every degree.
fn deflation(polynomials: &[&MultivariateIntegerPolynomial]) -> Vec<u32> {
    let mut steps = vec![0u32; polynomials[0].variable_count()];
    for polynomial in polynomials {
        for (monomial, _) in polynomial.terms() {
            let mut index = 0;
            while index < steps.len() {
                let mut a = steps[index];
                let mut b = monomial.exponents()[index];
                while b != 0 {
                    let rest = a % b;
                    a = b;
                    b = rest;
                }
                steps[index] = a;
                index += 1;
            }
        }
    }
    let mut index = 0;
    while index < steps.len() {
        if steps[index] == 0 {
            steps[index] = 1;
        }
        index += 1;
    }
    steps
}

/// Divides (or, with `inflate`, multiplies) every exponent by `steps`.
fn deflate(
    polynomial: &MultivariateIntegerPolynomial,
    steps: &[u32],
    inflate: bool,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = monomial.exponents().to_vec();
        let mut index = 0;
        while index < exponents.len() {
            exponents[index] = if inflate {
                exponents[index]
                    .checked_mul(steps[index])
                    .ok_or(PolynomialError::ExponentOverflow)?
            } else {
                exponents[index] / steps[index]
            };
            index += 1;
        }
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    MultivariateIntegerPolynomial::new(
        polynomial.variable_count(),
        MonomialOrder::Lexicographic,
        terms,
    )
}

/// The operands are primitive, in lexicographic order, with one active
/// variable. A sparse proof of coprimality needs no quotient expansion.
fn univariate(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
    index: usize,
    run: &Run,
) -> Result<Triple, PolynomialError> {
    let count = left.variable_count();
    let order = left.order();
    let fits = |p: &MultivariateIntegerPolynomial| {
        let degree = p.terms()[0].0.exponents()[index];
        (degree as usize) < super::MAX_SLOTS && !super::prefer_sparse(degree, p.terms().len())
    };
    let dense_gcd = || -> Result<Triple, PolynomialError> {
        let (g, a, b) = dense(left, index).gcd(&dense(right, index), run)?;
        Ok((
            sparse(&g, count, index, order)?,
            sparse(&a, count, index, order)?,
            sparse(&b, count, index, order)?,
        ))
    };
    if fits(left) && fits(right) {
        return dense_gcd();
    }
    let steps = deflation(&[left, right]);
    if steps[index] > 1 {
        let a = deflate(left, &steps, false)?;
        let b = deflate(right, &steps, false)?;
        let (g, a, b) = univariate(&a, &b, index, run)?;
        return Ok((
            deflate(&g, &steps, true)?,
            deflate(&a, &steps, true)?,
            deflate(&b, &steps, true)?,
        ));
    }
    let one = || MultivariateIntegerPolynomial::constant(count, order, Integer::ONE);
    if left == right {
        return Ok((left.clone(), one(), one()));
    }
    if coprime::coprime(left, right, run)? {
        return Ok((one(), left.clone(), right.clone()));
    }
    let degree = |p: &MultivariateIntegerPolynomial| p.terms()[0].0.exponents()[index];
    let result = if degree(left) < degree(right) {
        sparse_reduction(right, left, index, run).map(|(g, b, a)| (g, a, b))
    } else {
        sparse_reduction(left, right, index, run)
    };
    match result {
        Err(PolynomialError::Undecided)
            if (degree(left).max(degree(right)) as usize) < super::MAX_SLOTS =>
        {
            dense_gcd()
        }
        other => other,
    }
}

/// `polynomial`, in `x_index` only, as a dense polynomial.
fn dense(polynomial: &MultivariateIntegerPolynomial, index: usize) -> IntegerPolynomial {
    let degree = degrees(polynomial)[index] as usize;
    let mut coefficients = vec![Integer::ZERO; degree + 1];
    for (monomial, coefficient) in polynomial.terms() {
        coefficients[monomial.exponents()[index] as usize] = coefficient.clone();
    }
    IntegerPolynomial::new(coefficients)
}

fn sparse(
    polynomial: &IntegerPolynomial,
    count: usize,
    index: usize,
    order: MonomialOrder,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(polynomial.coefficients().len());
    let mut power = polynomial.coefficients().len();
    while power > 0 {
        power -= 1;
        let coefficient = &polynomial.coefficients()[power];
        if !coefficient.is_zero() {
            let mut exponents = vec![0; count];
            exponents[index] = power as u32;
            terms.push((Monomial::new(exponents), coefficient.clone()));
        }
    }
    MultivariateIntegerPolynomial::new(count, order, terms)
}

/// Euclid's first step in Z[x]/(small), without filling the gaps in large.
/// The inputs are primitive. A monic divisor gives an integral remainder;
/// bound coefficient growth as well as the degree of every temporary.
fn sparse_reduction(
    large: &MultivariateIntegerPolynomial,
    small: &MultivariateIntegerPolynomial,
    index: usize,
    run: &Run,
) -> Result<Triple, PolynomialError> {
    if small.terms()[0].0.exponents()[index] > 256 || small.terms()[0].1.abs() != Integer::ONE {
        return Err(PolynomialError::Undecided);
    }
    let divisor = dense(small, index);
    let bounded = |p: &IntegerPolynomial| -> Result<(), PolynomialError> {
        if p.coefficients().iter().any(|c| c.bit_length() > 4096) {
            return Err(PolynomialError::Undecided);
        }
        Ok(())
    };
    bounded(&divisor)?;
    let product = |a: &IntegerPolynomial, b: &IntegerPolynomial| -> Result<_, PolynomialError> {
        let r = a.multiply(b, run)?.divide_with_remainder(&divisor, run)?.1;
        bounded(&r)?;
        Ok(r)
    };
    let mut powers = vec![IntegerPolynomial::variable()];
    let mut remainder = IntegerPolynomial::zero();
    let mut previous = large.terms()[0].0.exponents()[index];
    for (power, c) in large
        .terms()
        .iter()
        .map(|(m, c)| (m.exponents()[index], c))
        .chain(std::iter::once((0, &Integer::ZERO)))
    {
        run.check()?;
        let mut gap = previous - power;
        previous = power;
        while gap != 0 {
            let i = gap.trailing_zeros() as usize;
            while powers.len() <= i {
                let last = &powers[powers.len() - 1];
                powers.push(product(last, last)?);
            }
            remainder = product(&remainder, &powers[i])?;
            gap &= gap - 1;
        }
        remainder = remainder.add(&IntegerPolynomial::constant(c.clone()));
        bounded(&remainder)?;
    }
    let (g, b, _) = divisor.gcd(&remainder, run)?;
    let lift = |p| sparse(p, large.variable_count(), index, large.order());
    let g = lift(&g)?;
    let a = divide_exactly(large, &g, run)?.ok_or(PolynomialError::Undecided)?;
    Ok((g, a, lift(&b)?))
}
