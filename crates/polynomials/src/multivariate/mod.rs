//! Sparse polynomials in several variables with a monomial order.

mod exact_division;
mod factor;
mod gaussian;
mod gcd;
mod integer;
mod linear_division;
mod modular;
mod monomial;
mod packed;
mod product;
mod rational;
mod resultant;
mod square_free;
mod variables;

/// Amortize dense storage over existing terms, allowing small inputs
/// unconditionally. Cap even a dense input: the algorithms also need
/// several working copies. Compare degrees before adding one for storage.
fn dense_fits(degree: u32, terms: usize) -> bool {
    degree < 16_384 || (degree < 1_048_576 && (degree as usize) < terms.saturating_mul(32))
}

pub use factor::{MultivariateIntegerFactorization, MultivariateIrreducibilityEvidence};
pub use gaussian::MultivariateGaussianPolynomial;
pub use integer::MultivariateIntegerPolynomial;
pub use monomial::{Monomial, MonomialOrder};
pub use rational::MultivariateRationalPolynomial;
