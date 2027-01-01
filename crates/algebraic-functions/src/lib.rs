//! Algebraic functions of one variable: function fields with an integral
//! basis, divisors as ideals, Riemann–Roch spaces, and torsion of divisor
//! classes; and with these the integrals of algebraic functions, after
//! Trager (1984), Davenport (1981), and Bronstein (1998). The design, with
//! the proofs and the references, is `docs/design/algebraic-integration.md`.
//!
//! Knows nothing about expressions: areas convert to and from these types.
//! Arithmetic is exact. Long computations stop with the
//! [`Run`](verin_execution::Run) of their field, and searches have
//! [`Limits`]; reaching one is never a statement about the integral.

mod algebra;
mod certificate;
mod cleared;
mod constants;
mod derivation;
mod error;
mod field;
mod fraction;
mod function_field;
mod ideal;
mod images;
mod integral_basis;
mod integrate;
mod lattice;
mod linear;
mod model;
mod outcome;
mod real;
mod riemann_roch;
mod superelliptic;

pub mod confirmation;
pub mod hermite;
pub mod legendre;
pub mod parametric;
pub mod polynomial;
pub mod residues;
pub mod torsion;

pub use algebra::{Algebra, Extension, MonomialCoordinates};
pub use certificate::verify;
pub use constants::{Splitting, factor_over, integer_relations, splitting_field};
pub use derivation::{BasisDerivatives, Derivation, OrdinaryDerivation};
pub use error::{Error, Result};
pub use field::{
    AlgebraicExtension, Allowance, BaseField, Budget, Field, IntegerRelations, NumberField,
    ParameterField, ParameterFraction, PrimeField, RationalField,
};
pub use fraction::Fraction;
pub use function_field::{Element, FunctionField};
pub use ideal::Ideal;
pub use integrate::integrate;
pub use lattice::Coordinates;
pub use model::AlgebraicIntegrand;
pub use outcome::{
    ElementaryIntegral, IncompleteReason, Integral, Limits, LogarithmTerm, Obstruction,
    OrderModulo, Place, TorsionEvidence,
};
pub use polynomial::Polynomial;
pub use real::{Arctangent, RealLogarithm, RealLogarithms, real_logarithms};
pub use riemann_roch::Generator;
pub use superelliptic::Superelliptic;
