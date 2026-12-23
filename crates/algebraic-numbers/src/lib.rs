//! Exact algebraic numbers: the value `root(p, k)`, the root at index `k`
//! (from 0, in root order) of an irreducible primitive integer polynomial
//! `p` with positive leading coefficient, written as the anonymous function
//! `#1 ↦ p(#1)`. See docs/design/algebraic-numbers.md (proposed).
//!
//! - Construction makes the node canonical: rational coefficients are
//!   cleared, a reducible polynomial is factored and the factor owning the
//!   root is kept (roots count with multiplicity), and roots that have a
//!   canonical radical form fold to it: degree 1 (a rational), degree 2
//!   (the quadratic formula), and binomials `a x^n - b` (a radical times a
//!   power of `-1`). Equal values are then the same node.
//! - Root order: real roots ascending, then non-real roots by real part,
//!   then magnitude of the imaginary part, negative imaginary part first.
//! - Facts: real and its sign for real roots, nonzero always.
//! - The registry property [`CONSTANT_ENCLOSURE`] gives guaranteed boxes,
//!   so the checker evaluates expressions containing roots.
//! - Operations `root_of`, `all_roots`, `real_roots`, `minimal_polynomial`
//!   and `to_root` (names proposed).

mod cache;
mod certificates;
mod embeddings;
mod enclosure;
mod facts;
mod function;
mod minimal;
mod operations;
mod order;
mod radicals;
mod reading;

use verin_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

pub use embeddings::{
    compare_real, embedding, factor_coefficients, proves_zero, real_embedding_count,
};
pub use function::ROOT;

/// The per-function registry property of functions whose calls are
/// constants whatever their arguments' form (the arguments are data, such
/// as a polynomial written as an anonymous function): a
/// `PropertyValue::Native` called with `Value::Integer(precision)` and
/// `Value::Expr(call)`, returning the call's guaranteed box in the eight
/// integer form of the `"enclosure"` property.
pub const CONSTANT_ENCLOSURE: &str = "constant_enclosure";

/// A native minimal-polynomial implementation for a non-scalar function
/// head. It receives the original value (with guards) and the variable.
#[doc(hidden)]
pub const MINIMAL_POLYNOMIAL_HOOK: &str = "minimal_polynomial.hook";

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "root_of",
    "all_roots",
    "real_roots",
    "minimal_polynomial",
    "to_root",
];

/// Registers the `root` function, its enclosure, and the operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    function::register(builder)?;
    builder.operation("minimal_polynomial", minimal::polynomial)?;
    builder.operation("to_root", minimal::to_root)?;
    builder.operation("root_of", operations::root_of_operation)?;
    builder.operation("all_roots", operations::all_roots_operation)?;
    builder.operation("real_roots", operations::real_roots_operation)
}

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

/// A polynomial error as a Verin error.
pub(crate) fn polynomial_error(error: verin_polynomials::PolynomialError) -> Error {
    match error {
        verin_polynomials::PolynomialError::Interrupted(interrupt) => interrupt.into(),
        verin_polynomials::PolynomialError::Undecided => Error::new(
            ErrorKind::PrecisionNotReached,
            "the root search could not order two roots within its refinement limit",
        ),
        other => Error::new(ErrorKind::Internal, other.to_string()),
    }
}
