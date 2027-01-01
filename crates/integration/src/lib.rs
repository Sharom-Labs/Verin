//! `integrate`: indefinite integrals, certified by differentiation.
//!
//! So far (see docs/design/integration.md): linearity and the power rule
//! (`c xⁿ`, symbolic `n` split at `n = −1`), and rational functions of the
//! variable over `ℚ` or over rational functions of the parameters, by
//! Hermite reduction and the Rothstein–Trager logarithmic part (Trager's
//! gcd over `K[t]/(q)`), with Rioboo's arctangents for conjugate residues
//! along a real variable. Answers that depend on the parameters are
//! complete case splits; integrands outside these methods are returned
//! as the unevaluated `integral(f, x)`.

mod affine_parts;
mod algebraic;
mod algebraic_function;
mod build;
mod cases;
mod certificates;
mod definite;
mod dependence;
mod field;
mod function;
mod operation;
mod pending;
mod polynomial;
mod power_rule;
mod pullback;
mod rational;
mod reading;
mod risch;
mod rubi;

use verin_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

/// Trager's algorithm on expressions. `integrate` uses only the elementary
/// answers: see the open choices in docs/design/algebraic-integration.md.
#[doc(hidden)]
pub use algebraic_function::{
    AlgebraicAnswer, IncompleteReason, LegendreAnswer, Limits, Obstruction, Scope,
    integrate_algebraic_function, integrate_in_legendre_form,
};
#[doc(hidden)]
pub use definite::integrate_on_closed_path;
#[doc(hidden)]
pub use definite::{NumericLogRay, NumericPath, NumericWavePanel, numeric_path, pending_integral};
pub use function::INTEGRAL;
/// The tower algorithm by itself, without the search of `integrate` and its
/// derivative check.
#[doc(hidden)]
pub use risch::{ExceptionalValues, TowerIntegral, integrate_over_tower};

/// Why a method may take a condition on coefficients of the integrand as
/// settled where it is defined: where a coefficient isn't defined, neither
/// is the integrand, and `integrate` attaches that condition to its answer
/// (`Integrator::parameter_domain`).
pub(crate) const DOMAIN_IS_ATTACHED: &str =
    "integrate attaches the domain of the integrand's parameters to the answer";

/// Private calculus/integration interoperability for an arc-length pullback.
#[doc(hidden)]
pub const CURVE_HEAD: &str = "parametric_curve";
#[doc(hidden)]
pub const CURVE_PULLBACK: &str = "_curve_scalar_pullback";

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &["integrate", ENDPOINT_DERIVATIVE, INTEGRAL_ATTEMPTS];

/// Internal structural query used by calculus, not part of the native API.
#[doc(hidden)]
pub const ENDPOINT_DERIVATIVE: &str = "_definite_endpoint_derivative";

/// Internal structural query used by the incomplete-part observer.
#[doc(hidden)]
pub const INTEGRAL_ATTEMPTS: &str = "_integral_attempts";

/// Registers `integrate` and the function `integral` of its unevaluated
/// results.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    function::register(builder)?;
    definite::register(builder)?;
    builder.operation(INTEGRAL_ATTEMPTS, risch::attempts)?;
    builder.fact_slot(verin_kernel::FactSlotDescriptor {
        name: pending::BODY.into(),
        hook: |_, _| Ok(None),
    })?;
    builder.fact_slot(verin_kernel::FactSlotDescriptor {
        name: pending::VARIABLE.into(),
        hook: |_, _| Ok(None),
    })?;
    builder.operation_with_pending_facts(
        "integrate",
        operation::integrate_operation,
        pending::facts,
    )
}

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(crate) fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

/// A polynomial error as a Verin error.
pub(crate) fn polynomial_error(error: verin_polynomials::PolynomialError) -> Error {
    match error {
        verin_polynomials::PolynomialError::Undecided => {
            Error::new(ErrorKind::SolutionNotFound, error.to_string())
        }
        verin_polynomials::PolynomialError::Interrupted(interrupt) => interrupt.into(),
        other => Error::new(ErrorKind::Internal, other.to_string()),
    }
}
pub use rubi::survey as rubi_survey;
