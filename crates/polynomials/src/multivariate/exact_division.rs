//! Exact division of sparse integer polynomials with an early exit.
//!
//! Johnson's quotient heap (Johnson 1974; Monagan and Pearce, "Sparse
//! polynomial division using a heap", 2011): the products `q_j * g_i` not
//! yet subtracted wait in a heap keyed by monomial, at most one per quotient
//! term, so each step finds the next term of the running remainder without
//! forming it. When the divisor divides the dividend, every leading term of
//! the remainder is divisible by the divisor's leading term (coefficient
//! included), so the first term that is not proves the division inexact and
//! ends the work. Used to verify candidate gcds, which are usually right but
//! occasionally far off.

use std::cmp::Ordering;
use std::collections::BinaryHeap;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::variables::degrees;
use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::PolynomialError;

/// Heap steps between two cancellation checks.
const STEPS_PER_CHECK: usize = 256;

/// The product `quotient[quotient_index] * divisor[divisor_index]` waiting
/// to be subtracted, ordered by its monomial.
struct Pending {
    monomial: Monomial,
    quotient_index: usize,
    divisor_index: usize,
    order: MonomialOrder,
}

impl PartialEq for Pending {
    fn eq(&self, other: &Pending) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Pending {}

impl PartialOrd for Pending {
    fn partial_cmp(&self, other: &Pending) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Pending {
    fn cmp(&self, other: &Pending) -> Ordering {
        self.monomial
            .compare(&other.monomial, self.order)
            .then(other.quotient_index.cmp(&self.quotient_index))
    }
}

/// `dividend / divisor` when the division is exact, `None` when it is not.
/// Both are in the same ring; `divisor` is nonzero.
pub(crate) fn divide_exactly(
    dividend: &MultivariateIntegerPolynomial,
    divisor: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<MultivariateIntegerPolynomial>, PolynomialError> {
    match divide_heap(dividend, divisor, run) {
        // If a quotient exists, its coordinatewise degrees plus the
        // divisor's are the dividend's. None of their term products can
        // overflow. An overflow in the tentative quotient proves inexactness.
        Err(PolynomialError::ExponentOverflow) => Ok(None),
        result => result,
    }
}

/// [`divide_exactly`] for a guessed divisor: also `None` when the quotient
/// grows too long to decide. The caller may only conclude that the guess is
/// not confirmed.
pub(crate) fn confirm_division(
    dividend: &MultivariateIntegerPolynomial,
    divisor: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<MultivariateIntegerPolynomial>, PolynomialError> {
    match divide_exactly(dividend, divisor, run) {
        Err(PolynomialError::Undecided) => Ok(None),
        result => result,
    }
}

/// Quotient terms from which the degrees are compared as well, unless the
/// dividend is longer: most quotients are shorter than their dividends, and
/// finding the degrees takes up to a twentieth of such a division.
const TERMS_BEFORE_DEGREES: usize = 16;

fn divide_heap(
    dividend: &MultivariateIntegerPolynomial,
    divisor: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<MultivariateIntegerPolynomial>, PolynomialError> {
    if dividend.variable_count() != divisor.variable_count() || dividend.order() != divisor.order()
    {
        return Err(PolynomialError::DifferentRings);
    }
    let order = dividend.order();
    let dividend_terms = dividend.terms();
    let divisor_terms = divisor.terms();
    let Some((leading_monomial, leading_coefficient)) = divisor_terms.first() else {
        return Err(PolynomialError::DivisionByZero);
    };
    run.check()?;
    let mut room = None;
    let mut quotient: Vec<(Monomial, Integer)> = Vec::new();
    let mut heap: BinaryHeap<Pending> = BinaryHeap::new();
    let mut next = 0;
    let mut steps = 0;
    loop {
        steps += 1;
        if steps % STEPS_PER_CHECK == 0 {
            run.check()?;
        }
        let from_dividend = dividend_terms.get(next).map(|term| &term.0);
        let from_heap = heap.peek().map(|pending| &pending.monomial);
        let monomial = match (from_dividend, from_heap) {
            (None, None) => break,
            (Some(monomial), None) | (None, Some(monomial)) => monomial.clone(),
            (Some(left), Some(right)) => {
                if left.compare(right, order) == Ordering::Less {
                    right.clone()
                } else {
                    left.clone()
                }
            }
        };
        let mut coefficient = Integer::ZERO;
        if from_dividend == Some(&monomial) {
            coefficient = dividend_terms[next].1.clone();
            next += 1;
        }
        while heap
            .peek()
            .is_some_and(|pending| pending.monomial == monomial)
        {
            let Some(pending) = heap.pop() else { break };
            let product = quotient[pending.quotient_index]
                .1
                .multiply(&divisor_terms[pending.divisor_index].1, run)?;
            coefficient = coefficient.subtract(&product);
            push_next(
                &mut heap,
                &quotient,
                divisor_terms,
                pending.quotient_index,
                pending.divisor_index + 1,
                order,
            )?;
        }
        if coefficient.is_zero() {
            continue;
        }
        let Some(quotient_monomial) = monomial.divide(leading_monomial) else {
            return Ok(None);
        };
        if quotient.len() >= dividend_terms.len().max(TERMS_BEFORE_DEGREES) {
            let room = room.get_or_insert_with(|| quotient_degrees(dividend, divisor));
            let fits = |(exponent, room): (&u32, &u32)| exponent <= room;
            if !quotient_monomial.exponents().iter().zip(&*room).all(fits) {
                return Ok(None);
            }
        }
        let (quotient_coefficient, rest) = coefficient.divide_floor(leading_coefficient, run)?;
        if !rest.is_zero() {
            return Ok(None);
        }
        // A sparse binomial can have a dense quotient. Bound the actual
        // output, not its degree; do not penalize already-large inputs.
        if quotient.len() >= super::MAX_SLOTS.max(dividend_terms.len()) {
            return Err(PolynomialError::Undecided);
        }
        quotient.push((quotient_monomial, quotient_coefficient));
        push_next(
            &mut heap,
            &quotient,
            divisor_terms,
            quotient.len() - 1,
            1,
            order,
        )?;
    }
    // Quotient terms arrive in decreasing order with nonzero coefficients.
    Ok(Some(MultivariateIntegerPolynomial::from_sorted_terms(
        dividend.variable_count(),
        order,
        quotient,
    )))
}

/// Degrees in each variable add up in a product, so a quotient term beyond
/// the difference of the degrees proves the division inexact. (Where the
/// divisor has the larger degree there is no quotient at all, and any term
/// with that variable may be refused.)
fn quotient_degrees(
    dividend: &MultivariateIntegerPolynomial,
    divisor: &MultivariateIntegerPolynomial,
) -> Vec<u32> {
    degrees(dividend)
        .iter()
        .zip(&degrees(divisor))
        .map(|(have, need)| have.saturating_sub(*need))
        .collect()
}

/// Queues `quotient[quotient_index] * divisor[divisor_index]` when that
/// divisor term exists.
fn push_next(
    heap: &mut BinaryHeap<Pending>,
    quotient: &[(Monomial, Integer)],
    divisor_terms: &[(Monomial, Integer)],
    quotient_index: usize,
    divisor_index: usize,
    order: MonomialOrder,
) -> Result<(), PolynomialError> {
    if let Some((monomial, _)) = divisor_terms.get(divisor_index) {
        heap.push(Pending {
            monomial: quotient[quotient_index].0.multiply(monomial)?,
            quotient_index,
            divisor_index,
            order,
        });
    }
    Ok(())
}
