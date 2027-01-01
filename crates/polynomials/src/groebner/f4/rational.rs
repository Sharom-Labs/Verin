//! Bases over the rationals from bases modulo primes.
//!
//! The generators are made homogeneous with a new variable. The steps of the
//! first prime are kept ([`trace`]) and repeated for further ones, until the
//! coefficients can be told from their residues ([`lift`]). [`proof`] proves
//! what results: no answer depends on a prime being lucky.

mod cofactors;
mod fractions;
mod lift;
pub(super) mod number_field;
pub(super) mod parameters;
mod primes;
mod proof;
mod remainders;
mod trace;

use verin_arithmetic::{Integer, Rational};

use super::super::certify::homogeneous;
use super::super::sparse::Sparse;
use super::monomials::{FIELD_WIDTHS, Layout};
use super::pace::{Pace, Stop};
use crate::MonomialOrder;

use cofactors::{Cofactors, cofactors, multiply_back};
use lift::candidate;
use primes::{LANES, Primes};
use proof::{Verdict, prove};
use trace::Trace;

/// How many primes may give a trace that turns out wrong. One in a billion
/// does.
const ATTEMPTS: usize = 3;

/// The reduced basis of the ideal of `inputs`, whose terms decrease in
/// `order`: integer coefficients without a common factor, the leading one
/// positive, by decreasing leading monomial. `None` when an exponent is too
/// large or there is no proof.
pub(super) fn basis(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<Integer>>>, Stop> {
    Ok(any_basis(inputs, width, order, false, pace)?.map(|(basis, _)| basis))
}

/// A basis, and the cofactors of its elements if they were asked for.
pub(super) type WithCofactors = (Vec<Sparse<Integer>>, Cofactors);

/// The same as [`basis`] with the cofactors of the elements divided by their
/// leading coefficients. That these give the elements has been checked. `None`
/// also if the cofactors are too large.
pub(super) fn basis_with_cofactors(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<WithCofactors>, Stop> {
    let Some((basis, mut cofactors)) = any_basis(inputs, width, order, true, pace)? else {
        return Ok(None);
    };
    // The numbers of the generators count no zeros so far.
    let nonzero: Vec<usize> = (0..inputs.len())
        .filter(|&i| !inputs[i].is_zero())
        .collect();
    for (number, _) in cofactors.iter_mut().flatten() {
        *number = nonzero[*number];
    }
    let right = multiply_back(&basis, &cofactors, inputs, pace)?;
    Ok(right.then_some((basis, cofactors)))
}

fn any_basis(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    track: bool,
    pace: &Pace<'_>,
) -> Result<Option<WithCofactors>, Stop> {
    let inputs: Vec<&Sparse<Integer>> = inputs.iter().filter(|p| !p.is_zero()).collect();
    // A constant generates everything, and a homogeneous ideal has none
    // unless it is given.
    if let Some(number) = inputs.iter().position(|p| p.is_constant()) {
        let (mut one, mut cofactor) = (Sparse::zero(width), Sparse::zero(width));
        one.push(&vec![0; width], Integer::ONE);
        let constant = Rational::from_integer(inputs[number].coefficients[0].clone());
        cofactor.push(&vec![0; width], constant.reciprocal()?);
        return Ok(Some((vec![one], vec![vec![(number, cofactor)]])));
    }
    let generators: Vec<Sparse<Integer>> = inputs.iter().map(|p| homogeneous(p)).collect();
    let variables = width - 1;
    for bits in FIELD_WIDTHS {
        let layout = Layout::homogeneous(variables, bits, order);
        let plain = Layout::new(variables, bits, order);
        match attempts(&generators, &layout, &plain, track, pace) {
            Err(Stop::Overflow) => {}
            result => return result,
        }
    }
    Ok(None)
}

/// With how many primes to try again what `primes` did not suffice for. A
/// try costs the square of their number, so all tries cost a few times the
/// last one.
fn more(primes: usize) -> usize {
    primes + (primes / 8).next_multiple_of(LANES).max(LANES)
}

fn attempts(
    generators: &[Sparse<Integer>],
    layout: &Layout,
    plain: &Layout,
    track: bool,
    pace: &Pace<'_>,
) -> Result<Option<WithCofactors>, Stop> {
    let mut primes = Primes::new(generators);
    for _ in 0..ATTEMPTS {
        let Some(prime) = primes.next(pace)? else {
            break;
        };
        let Some(trace) = Trace::new(layout, plain, generators, prime, pace)? else {
            continue;
        };
        // In the order of the engine, whose terms are those given.
        let ordered: Vec<Vec<Integer>> = trace
            .engine
            .origins
            .iter()
            .map(|&origin| generators[origin].coefficients.clone())
            .collect();
        let Some(candidate) = candidate(&trace, &ordered, &mut primes, pace)? else {
            continue;
        };
        match prove(&trace, &candidate, &mut primes, pace)? {
            Verdict::Proved => {
                let parts = if track {
                    cofactors(&trace, plain, &ordered, &mut primes, pace)?
                } else {
                    Some(Vec::new())
                };
                let basis = result(&trace, candidate.polynomials, plain);
                return Ok(basis.zip(parts));
            }
            Verdict::Rejected => {}
            Verdict::TooLarge => break,
        }
    }
    Ok(None)
}

/// The polynomials of a proved candidate that form the reduced basis.
fn result(
    trace: &Trace,
    mut polynomials: Vec<Vec<Integer>>,
    plain: &Layout,
) -> Option<Vec<Sparse<Integer>>> {
    let width = plain.variables + 1;
    let mut basis = Vec::with_capacity(trace.result.len());
    for (number, exponents) in &trace.result {
        let coefficients = std::mem::take(polynomials.get_mut(*number)?);
        if exponents.len() != width * coefficients.len() {
            return None;
        }
        basis.push(Sparse {
            width,
            exponents: exponents.clone(),
            coefficients,
        });
    }
    Some(basis)
}
