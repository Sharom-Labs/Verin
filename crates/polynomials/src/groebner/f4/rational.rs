//! Bases over the rationals from bases modulo primes.
//!
//! The generators are made homogeneous with a new variable. The steps of the
//! first prime are kept ([`trace`]) and repeated for further ones, until the
//! coefficients can be told from their residues ([`lift`]). [`proof`] proves
//! what results: no answer depends on a prime being lucky.

mod lift;
mod primes;
mod proof;
mod remainders;
mod trace;

use verin_arithmetic::Integer;

use super::super::sparse::Sparse;
use super::monomials::{FIELD_WIDTHS, Layout};
use super::pace::{Pace, Stop};
use crate::MonomialOrder;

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
    let inputs: Vec<&Sparse<Integer>> = inputs.iter().filter(|p| !p.is_zero()).collect();
    // A constant generates everything, and a homogeneous ideal has none
    // unless it is given.
    if inputs.iter().any(|p| p.is_constant()) {
        let mut one = Sparse::zero(width);
        one.push(&vec![0; width], Integer::ONE);
        return Ok(Some(vec![one]));
    }
    let Some(generators) = inputs
        .iter()
        .map(|p| homogeneous(p))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let variables = width - 1;
    for bits in FIELD_WIDTHS {
        let layout = Layout::homogeneous(variables, bits, order);
        let plain = Layout::new(variables, bits, order);
        match attempts(&generators, &layout, &plain, pace) {
            Err(Stop::Overflow) => {}
            result => return result,
        }
    }
    Ok(None)
}

/// The polynomial with powers of a new, last variable that give all terms
/// the same degree. The terms stay in order, see [`Layout::homogeneous`].
fn homogeneous(polynomial: &Sparse<Integer>) -> Option<Sparse<Integer>> {
    let top = (0..polynomial.len())
        .map(|index| polynomial.row(index)[0])
        .max()?;
    let width = polynomial.width + 1;
    let mut result = Sparse::with_capacity(width, polynomial.len());
    let mut row = vec![0; width];
    for index in 0..polynomial.len() {
        let own = polynomial.row(index);
        row[..width - 1].copy_from_slice(own);
        row[0] = top;
        row[width - 1] = top - own[0];
        result.push(&row, polynomial.coefficients[index].clone());
    }
    Some(result)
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
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<Integer>>>, Stop> {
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
            Verdict::Proved => return Ok(result(&trace, candidate.polynomials, plain)),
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
