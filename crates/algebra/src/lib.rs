//! Rings and fields, PolynomialRing, FiniteField, and the bridge between
//! expressions and polynomials.
//!
//! So far: the bridge (see [`convert`](crate)) and the polynomial
//! operations on expressions: `expand`, `factor`, `cancel`, `together`,
//! `gcd`, and in a main variable `pseudo_remainder`, `subresultants`,
//! `resultant`, and `discriminant`. Each keeps the input's guards and adds one for any definedness
//! it removes.

mod certificates;
mod compact;
#[doc(hidden)]
pub use compact::{compact, compact_zero, polynomial_coefficient};
mod convert;
mod error;
mod guards;
mod operations;
mod ring;
mod scoped;
#[doc(hidden)]
pub mod zero;

#[doc(hidden)]
pub use scoped::ring_equality;
#[doc(hidden)]
pub use scoped::{Domain as CoefficientDomain, formal_polynomial, rational_scoped_coefficients};

use verin_kernel::{RegistrationError, RegistryBuilder};

/// The operations [`register`] adds, for registries built from a subset of
/// crates (tests): pass them to `RegistryBuilder::finish`.
pub const OPERATIONS: &[&str] = &[
    "polynomial_ring",
    "finite_field",
    "ring",
    "polynomial_ring.apply",
    "polynomial_ring.evaluate",
    "expand",
    "factor",
    "cancel",
    "together",
    "apart",
    "gcd",
    "pseudo_remainder",
    "subresultants",
    "resultant",
    "discriminant",
    "degree",
    "groebner_basis",
    "reduce",
    "is_in_ideal",
    "is_zero_dimensional",
];

/// Registers this area's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    scoped::register(builder)?;
    builder.fact_slot(verin_kernel::FactSlotDescriptor {
        name: "expand.source".into(),
        hook: |_, _| Ok(None),
    })?;
    builder.operation_with_pending_facts(
        "expand",
        operations::expand::expand_operation,
        |ctx, _, args| {
            let mut facts = verin_kernel::Facts::default();
            if let [verin_kernel::Value::Expr(e)] = args
                && let Some(id) = ctx.fact_slot("expand.source")
            {
                facts.domain = ctx.facts(*e)?.domain.clone();
                facts.slots.push((id, verin_kernel::FactValue(e.to_bits())));
            }
            Ok(facts)
        },
    )?;
    builder.operation("factor", operations::factor::factor_operation)?;
    builder.operation("cancel", operations::cancel::cancel_operation)?;
    builder.operation("together", operations::together::together_operation)?;
    builder.operation("apart", operations::apart::operation)?;
    builder.operation("gcd", operations::gcd::gcd_operation)?;
    use operations::resultant as r;
    builder.operation("pseudo_remainder", r::pseudo_remainder_operation)?;
    builder.operation("subresultants", r::subresultants_operation)?;
    builder.operation("resultant", r::resultant_operation)?;
    builder.operation("discriminant", r::discriminant_operation)?;
    builder.operation_with_structural_query("degree", operations::degree::degree_operation)?;
    use operations::groebner as g;
    builder.operation("groebner_basis", g::groebner_basis_operation)?;
    builder.operation("reduce", g::reduce_operation)?;
    builder.operation("is_in_ideal", g::is_in_ideal_operation)?;
    builder.operation("is_zero_dimensional", g::is_zero_dimensional_operation)
}
