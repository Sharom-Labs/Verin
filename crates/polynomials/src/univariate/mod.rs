//! Dense polynomials in one variable.

mod integer;
mod modular;
mod rational;

pub use integer::IntegerPolynomial;
pub use modular::ModularPolynomial;
pub use rational::RationalPolynomial;
