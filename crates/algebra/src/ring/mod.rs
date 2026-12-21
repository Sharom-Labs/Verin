//! Multivariate arithmetic the polynomial core does not provide yet:
//! contents, primitive parts, greatest common divisors, and square-free
//! decomposition over the integers, with a univariate fast path through
//! the core's modular algorithms.

mod bezout;
mod gaussian;
mod gcd;
mod primitive;
mod square_free;
mod univariate;

pub(crate) use bezout::{bezout, dense as rational_dense, sparse as rational_sparse};
pub(crate) use gaussian::{
    NumericRoot, from_gaussian, imaginary_unit, numeric_roots, reduce_roots, to_gaussian,
};
pub(crate) use gcd::gcd;
pub(crate) use primitive::{
    divide_exact, integer_constant, integer_primitive_form, is_constant, primitive_form,
    to_rational,
};
pub(crate) use square_free::square_free_decomposition;
pub(crate) use univariate::{as_univariate, from_univariate, only_variable};

pub(crate) use verin_polynomials::MultivariateIntegerPolynomial as IntegerPolynomial;
