//! Fields of constants that contain given algebraic numbers, and the
//! relations of those numbers over the integers.

mod factoring;
mod modular_roots;
mod relations;
mod splitting;

pub use factoring::factor_over;
pub(crate) use modular_roots::modular_roots;
pub use relations::integer_relations;
pub use splitting::{Splitting, splitting_field};
