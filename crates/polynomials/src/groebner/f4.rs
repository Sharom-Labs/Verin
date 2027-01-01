//! Reduced Gröbner bases by the F4 algorithm (Faugère, "A new efficient
//! algorithm for computing Gröbner bases (F4)", J. Pure and Applied Algebra
//! 139, 1999).
//!
//! All critical pairs of the least degree are reduced at once: the multiples
//! of the basis polynomials that their reduction needs are the rows of a
//! sparse matrix, whose echelon form gives the new polynomials. The reduced
//! basis of an ideal is unique, so the result is that of Buchberger's
//! algorithm.
//!
//! Modulo a prime that is all. Over the rationals the bases modulo several
//! primes give a candidate, and that is proved ([`rational`]). Which
//! algorithm is faster there depends on the coefficients of the basis, which
//! nobody knows in advance: long ones need many primes. So the two take
//! turns ([`pace`]), and the first one to finish gives the basis.

mod engine;
mod extension;
mod field;
mod hilbert;
mod matrix;
mod monomials;
mod pace;
mod pairs;
pub(super) mod rational;

use std::cell::RefCell;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::Modulus;

use crate::{MonomialOrder, PolynomialError};

use super::algorithm::GroebnerAlgorithm;
use super::buchberger::Computation;
use super::coefficients::{Coefficients, Integers};
use super::reduction::Element;
use super::sparse::Sparse;
use super::work::Meter;
use field::{Field, HalfWord, Word};
use monomials::{FIELD_WIDTHS, Layout};
use pace::Rival;
pub(super) use pace::{Pace, Stop};

/// The work that Buchberger's algorithm may do before F4 starts, so that
/// small systems never pay for both. See [`Meter`](super::work::Meter) for
/// the unit; here it is 15 to 30 instructions. Without the head start F4 is
/// the faster one from about a tenth of this on, but by little at first.
pub(super) const LEAST_HEAD_START: u64 = 1 << 22;

/// The same when a coefficient of the input has more than
/// [`SHORT_COEFFICIENT`] bits: a second or two.
const LONG_HEAD_START: u64 = 400_000_000;
const SHORT_COEFFICIENT: u64 = 16;

/// Beyond this length the head start grows no more.
const LONGEST_COEFFICIENT: u64 = 400;

/// The head start of Buchberger's algorithm.
///
/// Over the rationals F4 needs primes for each bit of the basis and of the
/// factors in its proof, and time that grows faster than their number. It
/// wins where the basis has short coefficients, as many systems with short
/// ones have. With long coefficients that depend on nothing it nearly always
/// loses, by a factor of up to a thousand. So the head start grows with the
/// cube of their length. The constants come from measurements of an earlier
/// implementation with random systems of 3 to 1,300 bits, converted to this
/// unit.
fn head_start(inputs: &[Sparse<Integer>]) -> u64 {
    let coefficients = inputs.iter().flat_map(|input| &input.coefficients);
    let longest = coefficients.map(Integer::bit_length).max().unwrap_or(0);
    let least = if longest > SHORT_COEFFICIENT {
        LONG_HEAD_START
    } else {
        LEAST_HEAD_START
    };
    least.saturating_add(75 * longest.min(LONGEST_COEFFICIENT).pow(3))
}

/// The reduced, monic basis modulo a prime, by decreasing leading monomial.
/// `width` is the number of variables and one. `None` when an exponent is
/// too large for the packed monomials.
pub(super) fn modular_basis(
    inputs: &[Sparse<u64>],
    width: usize,
    order: MonomialOrder,
    modulus: Modulus,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<u64>>>, Stop> {
    if modulus.value() >> 32 != 0 {
        return basis_over(Word::new(modulus), inputs, width, order, pace);
    }
    let inputs: Vec<Sparse<u32>> = inputs.iter().map(|f| mapped(f, |&c| c as u32)).collect();
    let basis = basis_over(HalfWord::new(modulus), &inputs, width, order, pace)?;
    Ok(basis.map(|basis| basis.iter().map(|g| mapped(g, |&c| u64::from(c))).collect()))
}

/// The reduced, monic basis over a field, as [`modular_basis`].
fn basis_over<F: Field>(
    field: F,
    inputs: &[Sparse<F::Coefficient>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<F::Coefficient>>>, Stop> {
    for bits in FIELD_WIDTHS {
        let layout = Layout::new(width - 1, bits, order);
        match engine::basis(field, &layout, inputs, pace) {
            Err(Stop::Overflow) => {}
            result => return result.map(Some),
        }
    }
    Ok(None)
}

/// The same monomials with other coefficients, none of them zero.
fn mapped<V: Clone, W: Clone>(polynomial: &Sparse<V>, image: impl FnMut(&V) -> W) -> Sparse<W> {
    Sparse {
        width: polynomial.width,
        exponents: polynomial.exponents.clone(),
        coefficients: polynomial.coefficients.iter().map(image).collect(),
    }
}

/// The winner of a race for a basis.
pub(super) enum Winner<V, T> {
    Buchberger(Vec<Element<V>>),
    F4(T),
}

/// Buchberger's algorithm up to a limit of work, and then F4 in turns with
/// it. With an `algorithm` only that one, and `None` when F4 gives up.
pub(super) fn race<R: Coefficients, T>(
    algorithm: Option<GroebnerAlgorithm>,
    mut computation: Computation<'_, R>,
    head_start: u64,
    run: &Run,
    by_f4: impl FnOnce(&Pace<'_>) -> Result<Option<T>, Stop>,
) -> Result<Option<Winner<R::Value, T>>, PolynomialError> {
    let head_start = match algorithm {
        None => head_start,
        Some(GroebnerAlgorithm::Buchberger) => u64::MAX,
        Some(GroebnerAlgorithm::F4 | GroebnerAlgorithm::Hilbert) => {
            return Ok(settled(by_f4(&Pace::alone(run)))?.map(Winner::F4));
        }
    };
    let meter = Meter::with_limit(head_start);
    if let Some(basis) = computation.advance(&meter)? {
        return Ok(Some(Winner::Buchberger(basis)));
    }
    let rival = RefCell::new(Rival::new(computation, meter));
    let found = settled(by_f4(&Pace::against(run, &rival, head_start)))?;
    let winner = match found {
        Some(found) => Winner::F4(found),
        None => Winner::Buchberger(rival.into_inner().finish()?),
    };
    Ok(Some(winner))
}

/// `None` when F4 gave up or was overtaken.
fn settled<T>(result: Result<Option<T>, Stop>) -> Result<Option<T>, PolynomialError> {
    match result {
        Ok(result) => Ok(result),
        Err(Stop::Failed(error)) => Err(error),
        Err(Stop::Overflow | Stop::Overtaken) => Ok(None),
    }
}

/// The reduced basis over the rationals, each element a primitive integer
/// polynomial with a positive leading coefficient, by decreasing leading
/// monomial: by Buchberger's algorithm or by F4, whichever is faster.
pub(super) fn rational_basis(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Vec<Sparse<Integer>>, PolynomialError> {
    Ok(rational_basis_by(None, inputs, width, order, run)?.expect("one of the two finishes"))
}

/// The same, or by one algorithm alone; `None` when F4 gives up.
pub(super) fn rational_basis_by(
    algorithm: Option<GroebnerAlgorithm>,
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    let ring = Integers { run };
    let computation = Computation::new(&ring, order, width, inputs, false);
    let head_start = head_start(inputs);
    let winner = race(algorithm, computation, head_start, run, |pace| {
        if algorithm == Some(GroebnerAlgorithm::Hilbert) {
            rational::basis_by_hilbert_function(inputs, width, order, pace)
        } else {
            rational::basis(inputs, width, order, pace)
        }
    })?;
    Ok(winner.map(|winner| match winner {
        Winner::Buchberger(basis) => polynomials(basis),
        Winner::F4(basis) => basis,
    }))
}

pub(super) fn polynomials<V>(basis: Vec<Element<V>>) -> Vec<Sparse<V>> {
    basis
        .into_iter()
        .map(|element| element.polynomial)
        .collect()
}
