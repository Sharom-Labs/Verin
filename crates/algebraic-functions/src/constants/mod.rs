//! Fields of constants that contain given algebraic numbers, and the
//! relations of those numbers over the integers.

mod factoring;
mod relations;
mod splitting;

pub use factoring::factor_over;
pub(crate) use factoring::factor_over_rationals;
pub use relations::{IntegerRelations, integer_relations};
pub use splitting::{Splitting, splitting_field};
