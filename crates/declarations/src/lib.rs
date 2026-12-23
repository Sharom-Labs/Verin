//! One declaration per public operation: pure data, read only by
//! `verin-generate` at build time. No engine crate depends on this crate.
//!
//! A declaration states an operation's exact name, the area that owns it,
//! its parameters (with types, defaults, and documentation), its result
//! type, whether it has a lazy form, what its result claims, and how that
//! claim is certified and checked (or why it is not). From these the
//! generator writes the typed Rust API, the Python layer, and later the C
//! functions and documentation skeletons.
//!
//! ```
//! use verin_declarations::*;
//!
//! const SIMPLIFY: Operation = Operation {
//!     name: "simplify",
//!     area: Area::Simplification,
//!     style: CallStyle::Method,
//!     parameters: &[Parameter::required("expression", Type::Expression, "The expression to simplify.")],
//!     result: Type::Expression,
//!     lazy: LazyForm::Yes,
//!     cacheable: true,
//!     claim: Claim::Kind {
//!         kind: "equivalence",
//!         statement: "The result equals `expression` wherever `expression` is defined.",
//!     },
//!     certificate: Certification::Kind { kind: "rewrite_chain", checker: "rewrite_chain" },
//!     documentation: "Returns a simpler expression equal to this one.",
//! };
//! assert!(validate(&[&SIMPLIFY]).is_empty());
//! ```

mod area;
pub mod areas;
mod operation;
mod types;
mod validate;

pub use area::Area;
pub use operation::{CallStyle, Certification, Claim, LazyForm, Operation, Parameter};
pub use types::{DefaultValue, Type};
pub use validate::{Problem, validate};

/// Every declared operation, area file by area file, in a fixed order.
pub fn operations() -> Vec<&'static Operation> {
    [
        areas::rewriting::OPERATIONS,
        areas::printing::OPERATIONS,
        areas::parsing::OPERATIONS,
        areas::units::OPERATIONS,
        areas::sets::OPERATIONS,
        areas::numeric::OPERATIONS,
        areas::number_theory::OPERATIONS,
        areas::elementary_functions::OPERATIONS,
        areas::special_functions::OPERATIONS,
        areas::conditions::OPERATIONS,
        areas::algebra::OPERATIONS,
        areas::algebraic_numbers::OPERATIONS,
        areas::linear_algebra::OPERATIONS,
        areas::linear_algebra::geometry::OPERATIONS,
        areas::linear_algebra::geometry::PLACEMENTS,
        areas::linear_algebra::geometry::COMPLETION,
        areas::calculus::OPERATIONS,
        areas::calculus::COORDINATE_OPERATIONS,
        areas::calculus::ORIENTED_INTEGRAL_OPERATIONS,
        areas::simplification::OPERATIONS,
        areas::solving::OPERATIONS,
        areas::integration::OPERATIONS,
    ]
    .into_iter()
    .flatten()
    .collect()
}

pub mod session;
