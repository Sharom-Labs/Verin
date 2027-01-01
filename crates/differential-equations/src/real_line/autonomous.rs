//! What becomes of the solution of `y' = p(y)`, `y(x₀) = y₀`, for a
//! polynomial `p` over `ℚ`, without solving it.
//!
//! `p` is smooth, so that the solution is unique and two solutions never
//! meet. If `p(y₀) ≠ 0` the solution is strictly monotone between the roots
//! of `p` next to `y₀`. Toward a root it exists for all time and has the
//! root as its limit. Without a root on that side it grows without bound:
//! for all time when `p` has degree one, and to infinity at a finite `x` for
//! a higher degree, since `∫ dy/p(y)` converges there.
//!
//! G. Teschl, Ordinary Differential Equations and Dynamical Systems, 2012,
//! sections 1.3 and 6.

use verin_kernel::{Ctx, Error, Rational};
use verin_polynomials::RationalPolynomial;

use super::{End, neighbors};

#[derive(Clone, Debug, PartialEq)]
pub enum Fate {
    /// Exists for all time and tends to this root of `p`.
    TendsTo(Box<End>),
    /// Exists for all time and is unbounded.
    Unbounded,
    /// `|y| → ∞` at a finite `x`.
    FiniteTime,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Behavior {
    /// `p(y₀) = 0`: the solution is constant.
    Equilibrium,
    Moving {
        increasing: bool,
        /// For growing and for falling `x`.
        forward: Fate,
        backward: Fate,
    },
}

pub fn behavior(
    ctx: &Ctx<'_>,
    p: &RationalPolynomial,
    initial: &Rational,
) -> Result<Behavior, Error> {
    let speed = p.evaluate(initial, ctx.run())?;
    if speed.is_zero() {
        return Ok(Behavior::Equilibrium);
    }
    let Some([below, above]) = neighbors(ctx, p, initial)? else {
        return Err(crate::internal("a root without the value zero"));
    };
    let degree = p.degree().unwrap_or(0);
    let fate = |end: End| match end {
        End::Root { .. } => Fate::TendsTo(Box::new(end)),
        End::Infinite if degree <= 1 => Fate::Unbounded,
        End::Infinite => Fate::FiniteTime,
    };
    let increasing = speed.signum() > 0;
    let (ahead, behind) = if increasing {
        (above, below)
    } else {
        (below, above)
    };
    Ok(Behavior::Moving {
        increasing,
        forward: fate(ahead),
        backward: fate(behind),
    })
}
