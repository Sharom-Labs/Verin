//! One algorithm alone, to compare the two in tests and measurements. The
//! public operations choose by themselves.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::Modulus;

use super::buchberger::reduced_basis;
use super::coefficients::{Integers, Rationals, Residues};
use super::sparse::Sparse;
use super::{convert, f4, integer_ring, signature};
use crate::{MultivariateIntegerPolynomial, PolynomialError};

#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroebnerAlgorithm {
    Buchberger,
    F4,
    /// F4 over the rationals after a basis for the graded reverse lexicographic
    /// order, whose Hilbert function saves work. Elsewhere the same as F4.
    Hilbert,
    /// With signatures. Modulo a prime, and over the rationals with fractions;
    /// elsewhere the same as Buchberger.
    Signature,
}

impl GroebnerAlgorithm {
    /// The work of Buchberger's algorithm before F4 takes over, where both
    /// take part with `usual`.
    pub(super) fn head_start(algorithm: Option<GroebnerAlgorithm>, usual: u64) -> u64 {
        match algorithm {
            None => usual,
            Some(GroebnerAlgorithm::Buchberger | GroebnerAlgorithm::Signature) => u64::MAX,
            Some(GroebnerAlgorithm::F4 | GroebnerAlgorithm::Hilbert) => 0,
        }
    }

    /// Whether Buchberger's algorithm takes no part at all.
    pub(super) fn excludes_buchberger(algorithm: Option<GroebnerAlgorithm>) -> bool {
        GroebnerAlgorithm::head_start(algorithm, 1) == 0
    }
}

impl MultivariateIntegerPolynomial {
    /// [`groebner_basis`](Self::groebner_basis), or
    /// [`groebner_basis_modulo`](Self::groebner_basis_modulo) with a
    /// modulus, by this algorithm only. `None` when F4 gives up, where the
    /// public operations go on with Buchberger's algorithm.
    #[doc(hidden)]
    pub fn groebner_basis_by(
        algorithm: GroebnerAlgorithm,
        polynomials: &[MultivariateIntegerPolynomial],
        modulus: Option<Modulus>,
        run: &Run,
    ) -> Result<Option<Vec<MultivariateIntegerPolynomial>>, PolynomialError> {
        let Some((count, order)) = integer_ring(polynomials)? else {
            return Ok(Some(Vec::new()));
        };
        let width = count + 1;
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(convert::from_integer(polynomial)?);
        }
        let Some(modulus) = modulus else {
            let basis = match algorithm {
                GroebnerAlgorithm::F4 => f4::rational_basis_alone(&inputs, width, order, run)?,
                GroebnerAlgorithm::Hilbert => {
                    f4::rational_basis_by_hilbert_function(&inputs, width, order, run)?
                }
                GroebnerAlgorithm::Buchberger => {
                    let basis = reduced_basis(&Integers { run }, order, width, &inputs, false)?;
                    Some(basis.into_iter().map(|g| g.polynomial).collect())
                }
                GroebnerAlgorithm::Signature => {
                    let ring = Rationals { run };
                    let inputs: Vec<_> = inputs.iter().map(fractions).collect();
                    let (basis, _) = signature::basis(&ring, order, &inputs)?;
                    let integral = basis.iter().map(|element| convert::cleared(element, run));
                    Some(integral.collect::<Result<_, _>>()?)
                }
            };
            return Ok(basis.map(|basis| {
                basis
                    .iter()
                    .map(|element| convert::to_integer(element, order))
                    .collect()
            }));
        };
        let images: Vec<_> = inputs
            .iter()
            .map(|polynomial| convert::residues(polynomial, modulus))
            .collect();
        let basis = match algorithm {
            GroebnerAlgorithm::F4 | GroebnerAlgorithm::Hilbert => {
                f4::modular_basis(&images, width, order, modulus, run)?
            }
            GroebnerAlgorithm::Buchberger => {
                let ring = Residues { modulus, run };
                let basis = reduced_basis(&ring, order, width, &images, false)?;
                Some(basis.into_iter().map(|g| g.polynomial).collect())
            }
            GroebnerAlgorithm::Signature => {
                let ring = Residues { modulus, run };
                Some(signature::basis(&ring, order, &images)?.0)
            }
        };
        Ok(basis.map(|basis| {
            basis
                .iter()
                .map(|element| convert::residues_to_integer(element, order))
                .collect()
        }))
    }

    /// How many reductions to zero the computation with signatures needs
    /// modulo a prime, for tests.
    #[doc(hidden)]
    pub fn groebner_zero_reductions(
        polynomials: &[MultivariateIntegerPolynomial],
        modulus: Modulus,
        run: &Run,
    ) -> Result<usize, PolynomialError> {
        let Some((_, order)) = integer_ring(polynomials)? else {
            return Ok(0);
        };
        let mut images = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            images.push(convert::residues(
                &convert::from_integer(polynomial)?,
                modulus,
            ));
        }
        let ring = Residues { modulus, run };
        Ok(signature::basis(&ring, order, &images)?.1)
    }
}

/// The same polynomial over the rationals.
fn fractions(polynomial: &Sparse<Integer>) -> Sparse<Rational> {
    Sparse {
        width: polynomial.width,
        exponents: polynomial.exponents.clone(),
        coefficients: polynomial
            .coefficients
            .iter()
            .map(|value| Rational::from_integer(value.clone()))
            .collect(),
    }
}
