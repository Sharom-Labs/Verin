//! Calculus: `derivative`, `jacobian`, `series_expansion`, and `limit`.
//!
//! Differentiation is one memoized pass over the input DAG (see
//! [`derivative`](crate)); results are canonical through ordinary
//! construction and keep the input's guards plus any definedness that
//! dropping terms would lose. `verin-checking` confirms results with an
//! independent algorithm: forward-mode Taylor arithmetic on the input at
//! sample points.

#[doc(hidden)]
pub mod asymptotics;
mod certificates;
mod derivative;
#[doc(hidden)]
pub use verin_discrete::{InversePower, NumericSum, numeric_sum, pending_sum};
mod coordinates;
mod jacobian;
mod limit;
mod matrices;
#[doc(hidden)]
pub mod multivariable_limit;
mod oriented_integrals;
mod potential;
mod series;
mod vector_calculus;

use verin_kernel::{Error, ErrorKind, RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "derivative",
    "sum",
    "product",
    "jacobian",
    "gradient",
    "hessian",
    "coordinate_jacobian",
    "vector.is_conservative",
    "vector.potential",
    "curve.parametric",
    "curve.reversed",
    "vector.line_integral",
    verin_integration::CURVE_PULLBACK,
    "coordinates.cartesian",
    "coordinates.cylindrical",
    "coordinates.polar",
    "coordinates.spherical",
    "coordinates_unpack",
    "coordinate_vector",
    "vector.in_coordinates",
    "divergence",
    "curl",
    "laplacian",
    "series_expansion",
    "series_add",
    "series_multiply",
    "without_big_o",
    "big_o",
    "up_to",
    "coefficient_of",
    "general_term",
    "limit",
    "no_limit.left",
    "no_limit.right",
    "no_limit.bounds",
];

/// The head of a series value, `truncated_series(...)` (name proposed).
pub const TRUNCATED_SERIES: &str = series::node::TRUNCATED_SERIES;
pub const SERIES_FROM_PARTS: &str = series::reading::SERIES_FROM_PARTS;
/// The heads of a limit's answer (names proposed): the unevaluated
/// `limit(...)`, the proved nonexistence `no_limit(...)`, and its evidence.
pub use limit::heads::{LIMIT, NO_LIMIT, ONE_SIDED_LIMITS, OSCILLATION_BOUNDS};

/// Immutable calculus rows in registration order.
#[doc(hidden)]
pub const STATIC_NOTATIONS: &[verin_kernel::StaticNotations] = &[
    coordinates::NOTATIONS,
    oriented_integrals::NOTATIONS,
    vector_calculus::NOTATIONS,
];

/// Registers this area's operations (`derivative_of`, the head of a
/// derivative of an undefined function, is registered by `verin-sets`).
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation_with_structural_query("derivative", derivative::derivative_operation)?;
    builder.operation("jacobian", jacobian::jacobian_operation)?;
    for &table in STATIC_NOTATIONS {
        builder.static_notations(table)?;
    }
    verin_discrete::register(builder, |ctx, args| {
        verin_discrete::sum_operation(ctx, args, series::sum_power_series)
    })?;
    series::node::register(builder)?;
    series::reading::register(builder)?;
    limit::heads::register(builder)?;
    builder.operation("limit", limit::operation::limit_operation)?;
    builder.operation_with_cache_filter(
        "series_expansion",
        series::operations::series_expansion_operation,
        series::operations::finite_call,
    )?;
    builder.operation_with_structural_prefix("series_add", series::arithmetic::add, 2)?;
    builder.operation_with_structural_prefix("series_multiply", series::arithmetic::multiply, 2)?;
    builder.operation("without_big_o", series::operations::without_big_o_operation)?;
    builder.operation("big_o", series::operations::big_o_operation)?;
    builder.operation_with_structural_query("up_to", series::operations::up_to_operation)?;
    builder.operation_with_structural_query(
        "general_term",
        series::operations::general_term_operation,
    )?;
    builder.operation_with_structural_query(
        "coefficient_of",
        series::operations::coefficient_of_operation,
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
