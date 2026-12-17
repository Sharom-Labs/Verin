//! Where an expansion is taken, and the variable `t → 0` it is written in.
//!
//! | Point, side | `x` in terms of `t` | `t` | path of `t` |
//! |---|---|---|---|
//! | `a`, `"both"` | `a + t` | `x - a` | a punctured neighborhood of 0 (real if `x` is real) |
//! | `a`, `"right"` | `a + t` | `x - a` | `t > 0` |
//! | `a`, `"left"` | `a - t` | `a - x` | `t > 0` |
//! | `∞` | `1/t` | `1/x` | `t > 0` |
//! | `-∞` | `-1/t` | `-1/x` | `t > 0` |
//!
//! On a one-sided path `t` is a positive real, so `t^v` is a positive real
//! and splitting it off a power or a logarithm never changes the branch.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Side {
    Both,
    Left,
    Right,
}

impl Side {
    pub(crate) fn from_name(name: &str) -> Option<Side> {
        match name {
            "both" => Some(Side::Both),
            "left" => Some(Side::Left),
            "right" => Some(Side::Right),
            _ => None,
        }
    }

    /// The integer stored in a series node: `0`, `-1`, `1`.
    pub(crate) fn code(self) -> i64 {
        match self {
            Side::Both => 0,
            Side::Left => -1,
            Side::Right => 1,
        }
    }

    pub(crate) fn from_code(code: i64) -> Option<Side> {
        match code {
            0 => Some(Side::Both),
            -1 => Some(Side::Left),
            1 => Some(Side::Right),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Point {
    Finite(Expr),
    /// `x → +∞` along the reals.
    PositiveInfinity,
    /// `x → -∞` along the reals.
    NegativeInfinity,
}

/// The point and side of one expansion, and the expressions built from
/// them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Place {
    pub(crate) variable: Expr,
    pub(crate) point: Point,
    pub(crate) side: Side,
}

impl Place {
    /// Whether `t` stays a positive real.
    pub(crate) fn one_sided(&self) -> bool {
        self.side != Side::Both || !matches!(self.point, Point::Finite(_))
    }

    /// `t` as an expression in the variable.
    pub(crate) fn basis(&self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        let x = self.variable;
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        match self.point {
            Point::Finite(a) => match self.side {
                Side::Left => {
                    let negative_x = ctx.multiply(minus_one, x)?;
                    ctx.add(a, negative_x)
                }
                _ => {
                    let negative_a = ctx.multiply(minus_one, a)?;
                    ctx.add(x, negative_a)
                }
            },
            Point::PositiveInfinity => ctx.power(x, minus_one),
            Point::NegativeInfinity => {
                let reciprocal = ctx.power(x, minus_one)?;
                ctx.multiply(minus_one, reciprocal)
            }
        }
    }

    /// `log t`, written so it is defined along the path: `log(x - a)`,
    /// `log(a - x)`, `-log(x)` at `∞`, `-log(-x)` at `-∞`.
    pub(crate) fn log_basis(&self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let log = |e: Expr| ctx.construct_builtin(BuiltinFunction::Log, &[e]);
        match self.point {
            Point::Finite(_) => log(self.basis(ctx)?),
            Point::PositiveInfinity => ctx.multiply(minus_one, log(self.variable)?),
            Point::NegativeInfinity => {
                let negative_x = ctx.multiply(minus_one, self.variable)?;
                ctx.multiply(minus_one, log(negative_x)?)
            }
        }
    }
}
