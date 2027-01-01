//! Gröbner bases over the rationals with cofactors: Buchberger's algorithm
//! carries them through every step, and F4 finds them after the basis.

use verin_arithmetic::Rational;
use verin_execution::Run;

use crate::{MonomialOrder, MultivariateRationalPolynomial, PolynomialError};

use super::algorithm::GroebnerAlgorithm;
use super::buchberger::Computation;
use super::coefficients::Rationals;
use super::sparse::Sparse;
use super::work::Meter;
use super::{convert, f4, rational_ring};

/// A reduced Gröbner basis over the rationals with, for each element, its
/// cofactors: `basis[i] = Σ_k cofactors[i][k] * inputs[k]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroebnerCofactors {
    pub basis: Vec<MultivariateRationalPolynomial>,
    pub cofactors: Vec<Vec<MultivariateRationalPolynomial>>,
}

impl MultivariateRationalPolynomial {
    /// [`groebner_basis`](Self::groebner_basis) with cofactors expressing
    /// each element in `polynomials`. Cofactors are not unique; they
    /// depend on the algorithm. Small systems are computed over the
    /// rationals, carrying the cofactors through every step. Beyond a limit
    /// of counted work they come from a second replay of F4, and the
    /// identity has been checked by multiplying out.
    pub fn groebner_basis_with_cofactors(
        polynomials: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<GroebnerCofactors, PolynomialError> {
        let result = Self::groebner_basis_with_cofactors_by(None, polynomials, run)?;
        Ok(result.expect("Buchberger's algorithm finishes"))
    }

    /// The same by one algorithm alone, for tests. `None` when F4 gives up.
    #[doc(hidden)]
    pub fn groebner_basis_with_cofactors_by(
        algorithm: Option<GroebnerAlgorithm>,
        polynomials: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<Option<GroebnerCofactors>, PolynomialError> {
        let Some((count, order)) = rational_ring(polynomials)? else {
            return Ok(Some(GroebnerCofactors {
                basis: Vec::new(),
                cofactors: Vec::new(),
            }));
        };
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(convert::from_rational(polynomial)?);
        }
        let ring = Rationals { run };
        let mut exact = Computation::new(&ring, order, count + 1, &inputs, true);
        let meter = Meter::with_limit(GroebnerAlgorithm::head_start(
            algorithm,
            COFACTORS_HEAD_START,
        ));
        let mut elements = None;
        while elements.is_none() && !meter.is_exhausted() {
            elements = exact.advance(&meter)?;
        }
        let elements = match elements {
            Some(elements) => elements,
            None => {
                let result = cofactors_by_f4(&inputs, count + 1, order, run)?;
                if result.is_some() || GroebnerAlgorithm::excludes_buchberger(algorithm) {
                    return Ok(result);
                }
                meter.allow(u64::MAX);
                exact
                    .advance(&meter)?
                    .expect("an unlimited computation finishes")
            }
        };
        let mut basis = Vec::with_capacity(elements.len());
        let mut cofactors = Vec::with_capacity(elements.len());
        for element in &elements {
            basis.push(convert::to_rational(&element.polynomial, order, run)?);
            let mut row = Vec::with_capacity(element.cofactors.len());
            for cofactor in &element.cofactors {
                row.push(convert::to_rational(cofactor, order, run)?);
            }
            cofactors.push(row);
        }
        Ok(Some(GroebnerCofactors { basis, cofactors }))
    }
}

/// The work of Buchberger's algorithm with cofactors before F4 takes over.
const COFACTORS_HEAD_START: u64 = 1 << 26;

fn cofactors_by_f4(
    inputs: &[Sparse<Rational>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<GroebnerCofactors>, PolynomialError> {
    let mut integral = Vec::with_capacity(inputs.len());
    for input in inputs {
        integral.push(convert::cleared(input, run)?);
    }
    let found = f4::rational_basis_with_cofactors(&integral, width, order, run)?;
    let Some((elements, parts)) = found else {
        return Ok(None);
    };
    let zero = MultivariateRationalPolynomial::zero(width - 1, order);
    let mut basis = Vec::with_capacity(elements.len());
    let mut cofactors = Vec::with_capacity(elements.len());
    for (element, parts) in elements.iter().zip(parts) {
        basis.push(convert::monic(element, order, run)?);
        let mut row = vec![zero.clone(); inputs.len()];
        for (number, mut cofactor) in parts {
            // The integral input is this multiple of the given one.
            let integral = Rational::from_integer(integral[number].coefficients[0].clone());
            let scale = integral.divide(&inputs[number].coefficients[0], run)?;
            for coefficient in &mut cofactor.coefficients {
                *coefficient = coefficient.multiply(&scale, run)?;
            }
            row[number] = convert::to_rational(&cofactor, order, run)?;
        }
        cofactors.push(row);
    }
    Ok(Some(GroebnerCofactors { basis, cofactors }))
}
