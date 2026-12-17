//! Sparse polynomials in several variables with a monomial order.

mod gcd;
mod integer;
mod modular;
mod monomial;
mod rational;
mod square_free;
mod variables;

pub use integer::MultivariateIntegerPolynomial;
pub use monomial::{Monomial, MonomialOrder};
pub use rational::MultivariateRationalPolynomial;
