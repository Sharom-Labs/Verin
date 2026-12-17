//! Sparse polynomials in several variables with a monomial order.

mod integer;
mod monomial;
mod rational;

pub use integer::MultivariateIntegerPolynomial;
pub use monomial::{Monomial, MonomialOrder};
pub use rational::MultivariateRationalPolynomial;
