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
mod sparse_interpolation;
mod square_free;
mod variables;

#[path = "../dense_budget.rs"]
mod budget;
use budget::MAX_SLOTS;

// Even below the hard bound, prefer sparse images for large gaps.
fn prefer_sparse(degree: u32, terms: usize) -> bool {
    degree as usize >= MAX_SLOTS / 8 && degree as usize >= terms.saturating_mul(32)
}

pub use factor::{MultivariateIntegerFactorization, MultivariateIrreducibilityEvidence};
pub use gaussian::MultivariateGaussianPolynomial;
pub use integer::MultivariateIntegerPolynomial;
pub use monomial::{Monomial, MonomialOrder};
pub use rational::MultivariateRationalPolynomial;
