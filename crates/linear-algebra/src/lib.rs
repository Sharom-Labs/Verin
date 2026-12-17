//! Matrices: the explicit `matrix` function, its operations (shape, entries,
//! transpose, sums and products, determinant, inverse, linear solves, row
//! reduction, rank, null space, trace, characteristic polynomial), and the
//! dense exact cores they run on.
//!
//! Numbers-only matrices (integer and rational entries) run on the exact
//! cores in [`exact`]. Entries that are polynomials in their symbols with
//! Gaussian rational coefficients (`ⅈ` included) are read once into the
//! entry domain (`domain`: fraction-free elimination and Berkowitz on
//! polynomials over the Gaussian integers) and written back once. Other
//! entries (functions, roots, negative powers) run on expressions, calling
//! `expand` and `cancel` through `ctx` (see `symbolic`).

mod certificates;
mod domain;
pub mod exact;
mod matrix;
mod operations;
mod symbolic;

pub use matrix::MATRIX;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "matrix",
    "identity_matrix",
    "zero_matrix",
    "shape",
    "entry",
    "transpose",
    "matrix_add",
    "matrix_multiply",
    "trace",
    "determinant",
    "inverse",
    "linear_solve",
    "row_reduce",
    "pivot_columns",
    "rank",
    "null_space",
    "characteristic_polynomial",
    "matrix_power",
];

/// Registers the `matrix` function and this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    use operations::*;
    matrix::register(builder)?;
    builder.operation("matrix", construction::matrix_operation)?;
    builder.operation("identity_matrix", construction::identity_matrix_operation)?;
    builder.operation("zero_matrix", construction::zero_matrix_operation)?;
    builder.operation("shape", construction::shape_operation)?;
    builder.operation("entry", construction::entry_operation)?;
    builder.operation("transpose", construction::transpose_operation)?;
    builder.operation("matrix_add", arithmetic::matrix_add_operation)?;
    builder.operation("matrix_multiply", arithmetic::matrix_multiply_operation)?;
    builder.operation("trace", arithmetic::trace_operation)?;
    builder.operation("determinant", determinant::determinant_operation)?;
    builder.operation("inverse", inverse::inverse_operation)?;
    builder.operation("linear_solve", solve::linear_solve_operation)?;
    builder.operation("row_reduce", reduction::row_reduce_operation)?;
    builder.operation("pivot_columns", reduction::pivot_columns_operation)?;
    builder.operation("rank", reduction::rank_operation)?;
    builder.operation("null_space", reduction::null_space_operation)?;
    builder.operation(
        "characteristic_polynomial",
        characteristic::characteristic_polynomial_operation,
    )?;
    builder.operation("matrix_power", power::matrix_power_operation)
}
