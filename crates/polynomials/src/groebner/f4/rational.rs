//! Bases over the rationals from bases modulo primes.
//!
//! The generators are made homogeneous with a new variable. The steps of the
//! first prime are kept ([`trace`]) and repeated for further ones, until the
//! coefficients can be told from their residues ([`lift`]). [`proof`] proves
//! what results: no answer depends on a prime being lucky.

mod cofactors;
mod fractions;
mod lift;
pub(in crate::groebner) mod number_field;
pub(in crate::groebner) mod parameters;
mod primes;
mod proof;
mod remainders;
mod trace;

use verin_arithmetic::Integer;

use super::super::certify::homogeneous;
use super::super::sparse::Sparse;
use super::hilbert::Hilbert;
use super::monomials::{FIELD_WIDTHS, Layout};
use super::pace::{Pace, Stop};
use crate::MonomialOrder;

pub(in crate::groebner) use cofactors::Cofactor;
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
pub(in crate::groebner) fn basis(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<Integer>>>, Stop> {
    let found = any_basis(inputs, width, order, Wanted::Basis, pace)?;
    Ok(found.map(|(basis, _)| basis))
}

/// The same as [`basis`] by way of another order, whose Hilbert function saves
/// the reductions to zero and their proof.
pub(super) fn basis_by_hilbert_function(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<Integer>>>, Stop> {
    let found = any_basis(inputs, width, order, Wanted::BasisByHilbertFunction, pace)?;
    Ok(found.map(|(basis, _)| basis))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wanted {
    Basis,
    BasisByHilbertFunction,
    BasisWithCofactors,
}

#[derive(Clone, Copy)]
struct Options<'a> {
    /// That of the homogeneous ideal, proved.
    hilbert: Option<&'a Hilbert>,
    /// Whether cofactors are wanted.
    track: bool,
}

/// A basis, and the cofactors of its elements if they were asked for.
pub(in crate::groebner) type WithCofactors = (Vec<Sparse<Integer>>, Cofactors);

/// The same as [`basis`] with the cofactors of the elements divided by their
/// leading coefficients. That these give the elements has been checked. `None`
/// also if the cofactors are too large.
pub(in crate::groebner) fn basis_with_cofactors(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<WithCofactors>, Stop> {
    let Some((basis, mut cofactors)) =
        any_basis(inputs, width, order, Wanted::BasisWithCofactors, pace)?
    else {
        return Ok(None);
    };
    // The numbers of the generators count no zeros so far.
    let nonzero: Vec<usize> = (0..inputs.len())
        .filter(|&i| !inputs[i].is_zero())
        .collect();
    for cofactor in cofactors.iter_mut().flatten() {
        cofactor.generator = nonzero[cofactor.generator];
    }
    let right = multiply_back(&basis, &cofactors, inputs, order, pace)?;
    Ok(right.then_some((basis, cofactors)))
}

fn any_basis(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    wanted: Wanted,
    pace: &Pace<'_>,
) -> Result<Option<WithCofactors>, Stop> {
    let inputs: Vec<&Sparse<Integer>> = inputs.iter().filter(|p| !p.is_zero()).collect();
    // A constant generates everything, and a homogeneous ideal has none
    // unless it is given.
    if let Some(number) = inputs.iter().position(|p| p.is_constant()) {
        let mut one = Sparse::zero(width);
        one.push(&vec![0; width], Integer::ONE);
        let cofactor = Cofactor {
            generator: number,
            denominator: inputs[number].coefficients[0].clone(),
            numerator: one.clone(),
        };
        return Ok(Some((vec![one], vec![vec![cofactor]])));
    }
    let generators: Vec<Sparse<Integer>> = inputs.iter().map(|p| homogeneous(p)).collect();
    let hilbert = match wanted {
        Wanted::BasisByHilbertFunction => hilbert_function(&inputs, width, pace)?,
        Wanted::Basis | Wanted::BasisWithCofactors => None,
    };
    let options = Options {
        hilbert: hilbert.as_ref(),
        track: wanted == Wanted::BasisWithCofactors,
    };
    let variables = width - 1;
    for bits in FIELD_WIDTHS {
        let layout = Layout::homogeneous(variables, bits, order);
        let plain = Layout::new(variables, bits, order);
        match attempts(&generators, &layout, &plain, options, pace) {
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

/// A homogeneous basis with its proof done.
struct Proved {
    trace: Trace,
    /// The generators in the order of the engine, and then the basis.
    polynomials: Vec<Vec<Integer>>,
}

fn attempts(
    generators: &[Sparse<Integer>],
    layout: &Layout,
    plain: &Layout,
    options: Options<'_>,
    pace: &Pace<'_>,
) -> Result<Option<WithCofactors>, Stop> {
    let mut primes = Primes::new(generators);
    let proved = proved(
        generators,
        layout,
        plain,
        options.hilbert,
        &mut primes,
        pace,
    )?;
    let Some(Proved { trace, polynomials }) = proved else {
        return Ok(None);
    };
    let parts = if options.track {
        let generators = &polynomials[..trace.engine.inputs];
        cofactors(&trace, plain, generators, &mut primes, pace)?
    } else {
        Some(Vec::new())
    };
    Ok(result(&trace, polynomials, plain).zip(parts))
}

fn proved(
    generators: &[Sparse<Integer>],
    layout: &Layout,
    plain: &Layout,
    hilbert: Option<&Hilbert>,
    primes: &mut Primes<'_>,
    pace: &Pace<'_>,
) -> Result<Option<Proved>, Stop> {
    for _ in 0..ATTEMPTS {
        let Some(prime) = primes.next(pace)? else {
            break;
        };
        let Some(trace) = Trace::new(layout, plain, generators, prime, hilbert, pace)? else {
            continue;
        };
        // In the order of the engine, whose terms are those given.
        let ordered: Vec<Vec<Integer>> = trace
            .engine
            .origins
            .iter()
            .map(|&origin| generators[origin].coefficients.clone())
            .collect();
        let Some(candidate) = candidate(&trace, &ordered, primes, pace)? else {
            continue;
        };
        match prove(&trace, &candidate, hilbert, primes, pace)? {
            Verdict::Proved => {
                return Ok(Some(Proved {
                    trace,
                    polynomials: candidate.polynomials,
                }));
            }
            Verdict::Rejected => {}
            Verdict::TooLarge => break,
        }
    }
    Ok(None)
}

/// The Hilbert function of the ideal of the homogeneous generators of
/// [`homogeneous`], from a proved basis for the graded reverse lexicographic
/// order, which is mostly the easiest to find. The function does not depend on
/// the order. `None` when there is no such basis.
fn hilbert_function(
    inputs: &[&Sparse<Integer>],
    width: usize,
    pace: &Pace<'_>,
) -> Result<Option<Hilbert>, Stop> {
    let order = MonomialOrder::GradedReverseLexicographic;
    let generators: Vec<Sparse<Integer>> = inputs
        .iter()
        .map(|p| homogeneous(&p.reordered(order)))
        .collect();
    for bits in FIELD_WIDTHS {
        let layout = Layout::homogeneous(width - 1, bits, order);
        let plain = Layout::new(width - 1, bits, order);
        let mut primes = Primes::new(&generators);
        match proved(&generators, &layout, &plain, None, &mut primes, pace) {
            Err(Stop::Overflow) => {}
            Err(stop) => return Err(stop),
            Ok(None) => return Ok(None),
            Ok(Some(proved)) => {
                return Hilbert::of(&proved.trace.engine.basis_leads()?, pace);
            }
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
