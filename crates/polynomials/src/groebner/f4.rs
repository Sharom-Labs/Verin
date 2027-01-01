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

use crate::{MonomialOrder, PolynomialError};

use super::buchberger::Computation;
use super::coefficients::Integers;
use super::reduction::Element;
use super::sparse::Sparse;
use field::{HalfWord, Word};
use monomials::{FIELD_WIDTHS, Layout};
use pace::{Outcome, Pace, Rival, Stop};

/// The work that Buchberger's algorithm may do before F4 starts, so that
/// small systems never pay for both. See [`Meter`](super::work::Meter) for
/// the unit.
const HEAD_START: u64 = 1 << 21;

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
    for bits in FIELD_WIDTHS {
        let layout = Layout::new(width - 1, bits, order);
        let result = if modulus.value() >> 32 == 0 {
            engine::basis(HalfWord::new(modulus), &layout, inputs, &pace)
        } else {
            engine::basis(Word::new(modulus), &layout, inputs, &pace)
        };
        match result {
            Ok(basis) => return Ok(Some(basis)),
            Err(Stop::Failed(error)) => return Err(error),
            Err(Stop::Overflow | Stop::Overtaken) => {}
        }
    }
    Ok(None)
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
    if let Some(basis) = rival.advance(HEAD_START)? {
        return Ok(polynomials(basis));
    }
    let pace = Pace::against(run, rival, HEAD_START);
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
    match rational::basis(inputs, width, order, &Pace::alone(run)) {
        Ok(basis) => Ok(basis),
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
