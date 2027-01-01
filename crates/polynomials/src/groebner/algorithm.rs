//! One algorithm alone, to compare the two in tests and measurements. The
//! public operations choose by themselves.

use verin_execution::Run;
use verin_number_theory::Modulus;

use super::buchberger::reduced_basis;
use super::coefficients::{Integers, Residues};
use super::{convert, f4, integer_ring};
use crate::{MultivariateIntegerPolynomial, PolynomialError};

#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroebnerAlgorithm {
    Buchberger,
    F4,
}

impl GroebnerAlgorithm {
    /// The work of Buchberger's algorithm before F4 takes over, where both
    /// take part with `usual`.
    pub(super) fn head_start(algorithm: Option<GroebnerAlgorithm>, usual: u64) -> u64 {
        match algorithm {
            None => usual,
            Some(GroebnerAlgorithm::Buchberger) => u64::MAX,
            Some(GroebnerAlgorithm::F4) => 0,
        }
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
                GroebnerAlgorithm::Buchberger => {
                    let basis = reduced_basis(&Integers { run }, order, width, &inputs, false)?;
                    Some(basis.into_iter().map(|g| g.polynomial).collect())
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
            GroebnerAlgorithm::F4 => f4::modular_basis(&images, width, order, modulus, run)?,
            GroebnerAlgorithm::Buchberger => {
                let ring = Residues { modulus, run };
                let basis = reduced_basis(&ring, order, width, &images, false)?;
                Some(basis.into_iter().map(|g| g.polynomial).collect())
            }
        };
        Ok(basis.map(|basis| {
            basis
                .iter()
                .map(|element| convert::residues_to_integer(element, order))
                .collect()
        }))
    }
}
