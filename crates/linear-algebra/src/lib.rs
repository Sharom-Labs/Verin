//! Matrices: the explicit `matrix` function, its operations (shape, entries,
//! transpose, sums and products, determinant, inverse, linear solves, row
//! reduction, rank, null space, trace, characteristic polynomial), and the
//! dense exact cores they run on.
//!
//! Numbers-only matrices (integer and rational entries) run on the exact
//! cores in [`exact`]; matrices with symbolic entries run on expressions,
//! calling `expand` and `cancel` through `ctx` (see `symbolic`).

pub mod exact;
mod matrix;

pub use matrix::MATRIX;

use cedar_kernel::{RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[];

/// Registers the `matrix` function and this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    matrix::register(builder)
}
