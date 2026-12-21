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

pub use factor::{MultivariateIntegerFactorization, MultivariateIrreducibilityEvidence};
pub use gaussian::MultivariateGaussianPolynomial;
pub use integer::MultivariateIntegerPolynomial;
pub use monomial::{Monomial, MonomialOrder};
pub use rational::MultivariateRationalPolynomial;
