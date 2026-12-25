//! Matrices: the explicit `matrix` function, its operations (shape, entries,
//! transpose, sums, products and powers, determinant, cofactors and the
//! adjugate, inverse, linear solves, row reduction and echelon forms, rank,
//! null, row, and column spaces, trace, characteristic polynomial), and the
//! dense exact cores they run on.
//!
//! Numbers-only matrices (integer and rational entries) run on the exact
//! cores in [`exact`]. Entries that are polynomials in their symbols and
//! in function calls and applications (`sin(q(t))`, `q(t)`, read as
//! opaque generators) with Gaussian rational coefficients (`ⅈ` included)
//! are read once into the entry domain (`domain`: fraction-free
//! elimination and Berkowitz on polynomials over the Gaussian integers) and
//! written back once. Other entries (roots, negative powers) run on
//! expressions, calling `expand` and `cancel` through `ctx` (see
//! `symbolic`).

mod certificates;
mod deferred;
mod domain;
pub mod exact;
mod geometry;
mod matrix;
mod operations;
mod symbolic;

#[doc(hidden)]
pub use geometry::{GeometryArithmetic, geometry_binary, transform_binary};
pub use matrix::MATRIX;

use verin_kernel::{Ctx, Error, Expr, RegistrationError, RegistryBuilder, Value};

/// Row reduction for an internal caller that handles exceptional pivots
/// itself. The result is a matrix guarded by the relevant pivot conditions;
/// this does not compute any of the complementary parameter cases.
#[doc(hidden)]
pub fn guarded_row_reduce(ctx: &Ctx<'_>, matrix: Expr) -> Result<Expr, Error> {
    let (dense, mut guards) =
        operations::elimination_argument(ctx, "row_reduce", &[Value::Expr(matrix)], 0)?;
    let reduced = operations::reduction::reduce(ctx, &dense, false)?;
    guards.extend_from_slice(reduced.guards());
    matrix::with_guards(ctx, reduced.reduced(ctx)?, &guards)
}

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "matrix",
    "exp",
    "identity_matrix",
    "zero_matrix",
    "shape",
    "entry",
    "row",
    "column",
    "transpose",
    "matrix_add",
    "matrix_multiply",
    "trace",
    "norm",
    "determinant",
    "inverse",
    "is_invertible",
    "linear_solve",
    "row_reduce",
    "pivot_columns",
    "rank",
    "null_space",
    "characteristic_polynomial",
    "matrix_power",
    "echelon_form",
    "row_space",
    "column_space",
    "cofactor",
    "cofactor_matrix",
    "adjugate",
    "is_nilpotent",
    "vector",
    "point",
    "frame.world",
    "frame.tree",
    "rotation.angle",
    "rotation.axis",
    "rotation.slerp",
    "rotation.to_axis_angle",
    "rotation.to_euler",
    "rotation.to_quaternion",
    "rotation.to_reflections",
    "vector.slerp",
    "affine_transform",
    "affine_transform.inverse",
    "affine_transform.linear",
    "affine_transform.to_homogeneous_matrix",
    "affine_transform.translation",
    "affine_transform_apply",
    "transform_apply_collection",
    "reflection",
    "rigid_transform.linear",
    "rigid_transform.to_homogeneous_matrix",
    "rotation.to_homogeneous_matrix",
    "rotation.translation",
    "scaling",
    "scaling.along",
    "frame",
    "frame.ancestors",
    "frame.axis",
    "frame.origin",
    "frame.parent",
    "frame.pose_in",
    "frame.x_axis",
    "frame.y_axis",
    "frame.z_axis",
    "rigid_transform",
    "rigid_transform.identity",
    "rigid_transform.inverse",
    "rigid_transform.rotation",
    "rigid_transform.translation",
    "rigid_transform_apply",
    "rigid_transform_translation_only",
    "rotation.axis_angle",
    "rotation.euler",
    "rotation.from_reflections",
    "rotation.from_to",
    "rotation.identity",
    "rotation.inverse",
    "rotation.linear",
    "rotation.matrix",
    "rotation.planar",
    "rotation.quaternion",
    "rotation.to_matrix",
    "rotation_apply",
    "vector.components",
    "point.coordinates",
    "vector.dimension",
    "vector.component",
    "vector.dot",
    "vector.cross",
    "vector.norm",
    "vector.inner",
    "vector.normalize",
    "vector.filled",
    "vector.outer",
    "point.distance",
    "point.midpoint",
    "vector.angle_to",
    "vector.lerp",
    "vector.apply_each",
    "point.angle_to",
    "point.lerp",
    "point.apply_each",
    "eigenvalues",
    "eigenvectors",
    "is_diagonalizable",
    "decomposition",
    "decomposition.kind_of",
    "sequence.prefix",
    "sequence.len",
    "minimum",
    "maximum",
    "eigenvalue",
    "contains",
    "decomposition.solve",
    "decomposition.factor",
    "algebraic_multiplicity",
    "basis",
    "dimension",
    "matrix_cases",
    "matrix_condition",
    "matrix_generic",
    "matrix_when",
    "row_reduction.matrix",
    "row_reduction.pivot_columns",
    "eigenvector_matrix",
    "diagonal_matrix",
    "jordan.p",
    "jordan.j",
];

#[doc(hidden)]
pub const STATIC_NOTATIONS: &[verin_kernel::StaticNotations] = &[
    geometry::NOTATIONS,
    geometry::AFFINE_NOTATIONS,
    geometry::FRAME_NOTATIONS,
    geometry::ROTATION_NOTATIONS,
    operations::construction::NOTATIONS,
    operations::inverse::NOTATIONS,
    operations::norm::NOTATIONS,
    operations::spectral::NOTATIONS,
    operations::parameter_cases::NOTATIONS,
    operations::decomposition::NOTATIONS,
    matrix::NOTATIONS,
];

/// Registers the `matrix` function and this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    use operations::*;
    macro_rules! strict {
        ($op:literal, $ordinary:path) => {
            |ctx, args| match matrix::strict::dispatch(ctx, $op, args)? {
                Some(value) => Ok(value),
                None => $ordinary(ctx, args),
            }
        };
    }
    matrix::register(builder)?;
    for &table in STATIC_NOTATIONS {
        builder.static_notations(table)?;
    }
    builder.operation_with_pending_facts(
        "exp",
        strict!("exp", deferred::exp),
        operations::pending::facts,
    )?;
    builder.operation("matrix", construction::matrix_operation)?;
    builder.operation("identity_matrix", construction::identity_matrix_operation)?;
    builder.operation("zero_matrix", construction::zero_matrix_operation)?;
    builder.operation_with_structural_query("shape", construction::shape_operation)?;
    builder.operation_with_structural_query(
        "entry",
        strict!("entry", construction::entry_operation),
    )?;
    builder.operation(
        "transpose",
        strict!("transpose", construction::transpose_operation),
    )?;
    builder.operation(
        "matrix_add",
        strict!("matrix_add", arithmetic::matrix_add_operation),
    )?;
    builder.operation_with_structural_query(
        "matrix_multiply",
        strict!("matrix_multiply", arithmetic::matrix_multiply_operation),
    )?;
    builder.operation("trace", strict!("trace", arithmetic::trace_operation))?;
    builder.operation_with_pending_query(
        "determinant",
        strict!("determinant", determinant::determinant_operation),
        operations::pending::facts,
    )?;
    builder.operation_with_pending_query(
        "inverse",
        strict!("inverse", inverse::inverse_operation),
        operations::pending::facts,
    )?;
    builder.operation_with_pending_facts(
        "linear_solve",
        strict!("linear_solve", solve::linear_solve_operation),
        operations::pending::facts,
    )?;
    builder.operation("row_reduce", reduction::row_reduce_operation)?;
    // Existing declared cache and checker policies require registry-local entries.
    builder.operation("row_space", operations::spaces::row_space)?;
    builder.operation("column_space", operations::spaces::column_space)?;
    builder.operation(
        "pivot_columns",
        strict!("pivot_columns", reduction::pivot_columns_operation),
    )?;
    builder.operation("rank", reduction::rank_operation)?;
    builder.operation("null_space", reduction::null_space_operation)?;
    builder.operation_with_pending_facts(
        "characteristic_polynomial",
        strict!(
            "characteristic_polynomial",
            characteristic::characteristic_polynomial_operation
        ),
        operations::pending::facts,
    )?;
    builder.operation_with_pending_facts(
        "matrix_power",
        strict!("matrix_power", power::matrix_power_operation),
        operations::pending::facts,
    )?;
    builder.operation_with_pending_facts(
        "echelon_form",
        strict!("echelon_form", echelon::echelon_form_operation),
        operations::pending::facts,
    )?;
    builder.operation(
        "cofactor",
        strict!("cofactor", cofactor::cofactor_operation),
    )?;
    builder.operation_with_pending_facts(
        "cofactor_matrix",
        strict!("cofactor_matrix", cofactor::cofactor_matrix_operation),
        operations::pending::facts,
    )?;
    builder.operation_with_pending_facts(
        "adjugate",
        strict!("adjugate", cofactor::adjugate_operation),
        operations::pending::facts,
    )?;
    builder.operation(
        "is_nilpotent",
        strict!("is_nilpotent", nilpotent::is_nilpotent_operation),
    )
}
