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
mod rational;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::Modulus;

use crate::{MonomialOrder, MultivariateIntegerPolynomial, PolynomialError, RationalPolynomial};

use super::buchberger::Computation;
use super::coefficients::Integers;
use super::number_field::NumberField;
use super::parameters::ParameterPolynomials;
use super::reduction::Element;
use super::sparse::Sparse;
use field::{Field, HalfWord, Word};
use monomials::{FIELD_WIDTHS, Layout};
use pace::{Outcome, Pace, Rival, Stop};

/// The work that Buchberger's algorithm may do before F4 starts, so that
/// small systems never pay for both. See [`Meter`](super::work::Meter) for
/// the unit, about a nanosecond.
pub(super) const LEAST_HEAD_START: u64 = 1 << 22;

/// The same when a coefficient of the input has more than
/// [`SHORT_COEFFICIENT`] bits: some tenths of a second.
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
    least.max(LEAST_HEAD_START + 75 * longest.min(LONGEST_COEFFICIENT).pow(3))
}

/// The reduced, monic basis modulo a prime, by decreasing leading monomial.
/// `width` is the number of variables and one. `None` when an exponent is
/// too large for the packed monomials.
pub(super) fn modular_basis(
    inputs: &[Sparse<u64>],
    width: usize,
    order: MonomialOrder,
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Vec<Sparse<u64>>>, PolynomialError> {
    let pace = Pace::alone(run);
    if modulus.value() >> 32 != 0 {
        return basis_over(Word::new(modulus), inputs, width, order, &pace);
    }
    let inputs: Vec<Sparse<u32>> = inputs.iter().map(|f| mapped(f, |&c| c as u32)).collect();
    let basis = basis_over(HalfWord::new(modulus), &inputs, width, order, &pace)?;
    Ok(basis.map(|basis| basis.iter().map(|g| mapped(g, |&c| u64::from(c))).collect()))
}

/// The reduced, monic basis over a field, as [`modular_basis`].
fn basis_over<F: Field>(
    field: F,
    inputs: &[Sparse<F::Coefficient>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<F::Coefficient>>>, PolynomialError> {
    for bits in FIELD_WIDTHS {
        let layout = Layout::new(width - 1, bits, order);
        match engine::basis(field, &layout, inputs, pace) {
            Ok(basis) => return Ok(Some(basis)),
            Err(Stop::Failed(error)) => return Err(error),
            Err(Stop::Overflow | Stop::Overtaken) => {}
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

/// The reduced basis over the rationals, each element a primitive integer
/// polynomial with a positive leading coefficient, by decreasing leading
/// monomial: by Buchberger's algorithm or by F4, whichever is faster.
pub(super) fn rational_basis(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Vec<Sparse<Integer>>, PolynomialError> {
    let ring = Integers { run };
    let mut rival = Box::new(Rival::new(Computation::new(
        &ring, order, width, inputs, false,
    )));
    let head_start = head_start(inputs);
    if let Some(basis) = rival.advance(head_start)? {
        return Ok(polynomials(basis));
    }
    let pace = Pace::against(run, rival, head_start);
    match rational::basis(inputs, width, order, &pace) {
        Ok(Some(basis)) => return Ok(basis),
        Err(Stop::Failed(error)) => return Err(error),
        Ok(None) | Err(Stop::Overflow | Stop::Overtaken) => {}
    }
    match pace.outcome().expect("there is a rival") {
        Outcome::Basis(basis) => Ok(polynomials(basis)),
        Outcome::Unfinished(rival) => rival.finish().map(polynomials),
        Outcome::Failed(error) => Err(error),
    }
}

/// [`rational_basis`] by F4 alone; `None` when it gives up.
pub(super) fn rational_basis_alone(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    settled(rational::basis(inputs, width, order, &Pace::alone(run)))
}

/// The same by way of the Hilbert function of the homogeneous ideal, which a
/// basis for the graded reverse lexicographic order gives first.
pub(super) fn rational_basis_by_hilbert_function(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    settled(rational::basis_by_hilbert_function(
        inputs,
        width,
        order,
        &Pace::alone(run),
    ))
}

/// The reduced, monic basis over a number field by F4, by decreasing leading
/// monomial; `None` when it gives up. `defining` has integer coefficients,
/// the constant first. The order is not the graded lexicographic one.
pub(super) fn number_field_basis(
    field: &NumberField<'_>,
    inputs: &[Sparse<RationalPolynomial>],
    width: usize,
    order: MonomialOrder,
    defining: &[Integer],
) -> Result<Option<Vec<Sparse<RationalPolynomial>>>, PolynomialError> {
    let pace = Pace::alone(field.run);
    settled(rational::number_field::basis(
        field, inputs, width, order, defining, &pace,
    ))
}

/// The same over the rational functions in parameters, with the elements free
/// of fractions and of common factors.
pub(super) fn parametric_basis(
    ring: &ParameterPolynomials<'_>,
    inputs: &[Sparse<MultivariateIntegerPolynomial>],
    width: usize,
    order: MonomialOrder,
) -> Result<Option<Vec<Sparse<MultivariateIntegerPolynomial>>>, PolynomialError> {
    let pace = Pace::alone(ring.run);
    settled(rational::parameters::basis(
        ring, inputs, width, order, &pace,
    ))
}

/// The reduced basis as [`rational_basis`], with the cofactors of its elements
/// divided by their leading coefficients: for each element pairs of the number
/// of an input and its cofactor. `None` when F4 gives up.
pub(super) fn rational_basis_with_cofactors(
    inputs: &[Sparse<Integer>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<rational::WithCofactors>, PolynomialError> {
    settled(rational::basis_with_cofactors(
        inputs,
        width,
        order,
        &Pace::alone(run),
    ))
}

/// What a computation without a rival gives.
fn settled<T>(result: Result<Option<T>, Stop>) -> Result<Option<T>, PolynomialError> {
    match result {
        Ok(result) => Ok(result),
        Err(Stop::Failed(error)) => Err(error),
        Err(Stop::Overflow | Stop::Overtaken) => Ok(None),
    }
}

fn polynomials(basis: Vec<Element<Integer>>) -> Vec<Sparse<Integer>> {
    basis
        .into_iter()
        .map(|element| element.polynomial)
        .collect()
}
