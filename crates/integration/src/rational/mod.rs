//! Rational functions: the polynomial part term by term, Hermite reduction
//! for the rest of the rational part, and the Rothstein–Trager logarithmic
//! part with the gcd taken over the algebraic extension `K[t]/(q)` of
//! each irreducible factor `q` of the resultant (Trager's form, so no
//! subresultant sequence is needed).
//!
//! Generic over the coefficient field `K` (rationals, or rational
//! functions of the parameters).

pub(crate) mod binomial;
mod factoring;
pub(crate) mod hermite;
pub(crate) mod logarithm;
pub(crate) mod quadratic;

use verin_kernel::Error;

use crate::field::Field;
use crate::polynomial::{self, Pair, Polynomial};

pub(crate) use factoring::Factoring;
pub(crate) use logarithm::LogarithmTerm;

/// `numerator / denominator + Σ (α | q(α) = 0) α log(s(α, x))` over the
/// logarithm terms.
pub(crate) struct Antiderivative<E> {
    pub(crate) numerator: Polynomial<E>,
    pub(crate) denominator: Polynomial<E>,
    pub(crate) logarithms: Vec<LogarithmTerm<E>>,
}

/// The antiderivative of `numerator / denominator` (the denominator
/// nonzero).
pub(crate) fn integrate<K: Factoring>(
    k: &K,
    numerator: &Polynomial<K::Element>,
    denominator: &Polynomial<K::Element>,
) -> Result<Antiderivative<K::Element>, Error> {
    integrate_observing(k, numerator, denominator, None)
}

/// Invariant at the logarithmic boundary: derivative(known) + remaining
/// equals the input rational function. The remaining numerator is proper
/// and the denominator is square-free, so no Hermite work is repeated.
pub(crate) struct Checkpoint<E> {
    pub(crate) known: Pair<E>,
    pub(crate) remaining: Pair<E>,
}

pub(crate) fn integrate_observing<K: Factoring>(
    k: &K,
    numerator: &Polynomial<K::Element>,
    denominator: &Polynomial<K::Element>,
    checkpoint: Option<&mut Option<Checkpoint<K::Element>>>,
) -> Result<Antiderivative<K::Element>, Error> {
    // The polynomial case has no Hermite reduction or logarithmic
    // boundary. Avoid dividing twice by a unit and normalizing it again.
    if denominator.degree() == Some(0) && k.is_one(&denominator.coefficient(k, 0)) {
        return Ok(Antiderivative {
            numerator: polynomial::antiderivative(k, numerator)?,
            denominator: denominator.clone(),
            logarithms: Vec::new(),
        });
    }
    // Lowest terms with a monic denominator.
    let common = polynomial::gcd(k, numerator, denominator)?;
    let mut a = polynomial::divide_with_remainder(k, numerator, &common)?.0;
    let mut d = polynomial::divide_with_remainder(k, denominator, &common)?.0;
    let lead = d.leading_coefficient(k);
    if !k.is_one(&lead) {
        let inverse = k.inverse(&lead)?;
        a = polynomial::scale(k, &a, &inverse)?;
        d = polynomial::scale(k, &d, &inverse)?;
    }
    let (quotient, remainder) = polynomial::divide_with_remainder(k, &a, &d)?;
    let polynomial_part = polynomial::antiderivative(k, &quotient)?;
    let reduced = hermite::reduce(k, &remainder, &d)?;
    // The polynomial part over the rational part's denominator.
    let numerator = polynomial::add(
        k,
        &polynomial::multiply(k, &polynomial_part, &reduced.denominator)?,
        &reduced.numerator,
    )?;
    let (numerator, denominator) = lowest_terms(k, &numerator, &reduced.denominator)?;
    // A polynomial left over by the reduction (none in exact arithmetic,
    // kept for safety) joins the rational part.
    let (extra, remainder) =
        polynomial::divide_with_remainder(k, &reduced.remaining, &reduced.squarefree)?;
    let (numerator, denominator) = if extra.is_zero() {
        (numerator, denominator)
    } else {
        let extra = polynomial::antiderivative(k, &extra)?;
        let sum = polynomial::add(
            k,
            &numerator,
            &polynomial::multiply(k, &extra, &denominator)?,
        )?;
        (sum, denominator)
    };
    if let Some(checkpoint) = checkpoint
        && !numerator.is_zero()
        && !remainder.is_zero()
    {
        *checkpoint = Some(Checkpoint {
            known: (numerator.clone(), denominator.clone()),
            remaining: (remainder.clone(), reduced.squarefree.clone()),
        });
    }
    let logarithms = logarithm::terms(k, &remainder, &reduced.squarefree)?;
    Ok(Antiderivative {
        numerator,
        denominator,
        logarithms,
    })
}

/// `a / b` in lowest terms with `b` monic.
pub(crate) fn lowest_terms<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Pair<K::Element>, Error> {
    if a.is_zero() {
        return Ok((Polynomial::zero(), Polynomial::constant(k, k.one())));
    }
    let common = polynomial::gcd(k, a, b)?;
    let a = polynomial::divide_with_remainder(k, a, &common)?.0;
    let b = polynomial::divide_with_remainder(k, b, &common)?.0;
    let lead = b.leading_coefficient(k);
    if k.is_one(&lead) {
        return Ok((a, b));
    }
    let inverse = k.inverse(&lead)?;
    Ok((
        polynomial::scale(k, &a, &inverse)?,
        polynomial::scale(k, &b, &inverse)?,
    ))
}
