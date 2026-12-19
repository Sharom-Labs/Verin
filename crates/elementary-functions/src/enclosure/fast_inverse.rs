//! Reuse the inverse-function branch and interval formulas with the fast
//! numerical primitives. The original modules (and their callees) remain
//! the entry points for extraction, with no runtime dispatch in their call
//! graph. Only the enclosure hooks choose between the two instantiations.

#![allow(
    clippy::duplicate_mod,
    reason = "the extracted and runtime formulas are deliberately instantiated with different primitives"
)]

use super::{balls, complex, constants, near_zero};

mod intervals {
    pub(super) use super::super::fast_root::positive_root as root;
    pub(super) use super::super::intervals::*;

    use verin_arithmetic::Ball;
    use verin_execution::Run;

    pub(super) fn log_positive(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
        super::super::fast_logarithm::positive(x, precision, run)
    }
}

mod inverse_tangent {
    pub(super) use super::super::fast_atan::atan as inverse_tangent;
}

mod point_angle {
    pub(super) use super::super::fast_atan::angle as point_angle;
}

mod square_root {
    pub(super) use super::super::fast_root::complex as square_root;
}

#[path = "inverse_hyperbolic.rs"]
mod inverse_hyperbolic;
#[path = "inverse_hyperbolic_tangent.rs"]
mod inverse_hyperbolic_tangent;
#[path = "inverse_trigonometric.rs"]
mod inverse_trigonometric;

pub(super) use inverse_hyperbolic::{arcosh, arsinh};
pub(super) use inverse_hyperbolic_tangent::{arctan, artanh};
pub(super) use inverse_trigonometric::{arccos, arcsin};
