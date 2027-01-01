//! Dense polynomials in one variable.

mod integer;
mod modular;
mod rational;
mod transform;

pub use integer::IntegerPolynomial;
pub use modular::ModularPolynomial;
pub use rational::RationalPolynomial;

// The 2^16-th roots in this field allow exact products during half-GCD
// without lifting to two auxiliary primes. Three generates its unit group.
const GCD_TRANSFORM_PRIME: u64 = 65_537;
