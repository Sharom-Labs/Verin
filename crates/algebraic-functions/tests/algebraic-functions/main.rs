//! Algebraic-function contract tests, one layer at a time: fields of
//! constants, arithmetic on a curve, divisors, Riemann–Roch spaces, torsion,
//! Hermite reduction, and only then whole integrals. Property tests use the
//! seeded generator in `support`.

mod support;

// Installs the counting allocator the test runner reads.
use verin_test_support as _;

mod algebra;
mod confirmation;
mod constants;
mod curves;
mod divisors;
mod hermite;
mod integrals;
mod legendre;
mod parametric;
mod pseudo_elliptic;
mod real;
mod residues;
mod several_roots;
mod torsion;
