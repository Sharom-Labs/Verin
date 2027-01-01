//! Polynomials over the integers, rationals, and integers modulo `m`.
//! Knows nothing about expressions: areas convert to and from these types.
//!
//! The core (representation, add, multiply, divide) is an Aeneas
//! verification target, written as plain monomorphic Rust with simple
//! loops, no outside crates, and no `unsafe`; each coefficient ring has its
//! own copy of the core loops rather than a generic one. Search algorithms
//! (gcd, square-free decomposition, factorization) instead return data a
//! checker can multiply back. A factorization product check does not prove
//! irreducibility; see [`IrreducibilityEvidence`].
//! Long computations take a [`Run`](verin_execution::Run).
//!
//! Every type keeps a unique normal form, so derived equality and hashing
//! are value equality and hashing.

mod error;
mod factor;
mod groebner;
mod multivariate;
mod primes;
mod roots;
mod univariate;

pub use error::PolynomialError;
pub use factor::{
    FactorLayer, FactorProgress, IntegerFactorization, IrreducibilityEvidence,
    RationalFactorization,
};
#[doc(hidden)]
pub use groebner::{GroebnerAlgorithm, GroebnerCase, ParametricGroebnerBasis};
pub use groebner::{GroebnerCofactors, is_zero_dimensional};
pub use multivariate::{
    Monomial, MonomialOrder, MultivariateGaussianPolynomial, MultivariateIntegerFactorization,
    MultivariateIntegerPolynomial, MultivariateIrreducibilityEvidence,
    MultivariateRationalPolynomial,
};
pub use roots::{ComplexBox, RealInterval, RootIsolation, RootLocation, compare_roots};
pub use univariate::{IntegerPolynomial, ModularPolynomial, RationalPolynomial};
