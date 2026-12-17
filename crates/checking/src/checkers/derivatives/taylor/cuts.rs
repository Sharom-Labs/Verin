//! Branch cuts. A recurrence gives the one-sided derivative on a cut, but
//! the derivative exists there only if the path stays where the branch is
//! continuous, which a truncated jet cannot see (`log(-2 + i t⁵)` jumps at
//! `t = 0` although its first coefficients are real). So a jet whose
//! function's cut value `w` lies on `(-∞, 0]` at the point is undefined
//! beyond its value: the point is skipped, and nothing is claimed there.
//!
//! The cut does not matter when the argument does not depend on the
//! variable, or when the variable is real and the argument real by its
//! facts (the path stays on the real line, where each function is
//! continuous wherever it is defined). These are the conditions under which
//! `derivative` adds no cut guard, read from the expression independently
//! of its rules.

use std::cmp::Ordering;

use cedar_kernel::{Ctx, Error, Expr, NodeView, StandardDomain};

use super::{Jet, Taylor};
use crate::checkers::compare::sign;
use crate::checkers::evaluate::Evaluation;

/// Whether `value` lies on `(-∞, 0]`: `None` when a box cannot tell.
fn on_cut(value: &Evaluation) -> Option<bool> {
    match value {
        Evaluation::Value(exact) => Some(exact.is_real() && exact.real.signum() <= 0),
        Evaluation::Approximate(boxed) => {
            if !boxed.imaginary.contains_zero() || sign(&boxed.real) == Some(Ordering::Greater) {
                Some(false)
            } else if boxed.is_real() && sign(&boxed.real).is_some_and(Ordering::is_le) {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether `value` is zero: `None` when a box cannot tell.
fn zero(value: &Evaluation) -> Option<bool> {
    match value {
        Evaluation::Value(exact) => Some(exact.is_zero()),
        Evaluation::Approximate(boxed) if boxed.is_zero() => Some(true),
        Evaluation::Approximate(boxed) if !boxed.contains_zero() => Some(false),
        _ => None,
    }
}

/// What a jet holds beyond its value when the cut is met, or `None` when
/// the point is off the cut.
fn beyond(on: Option<bool>, value: &Evaluation) -> Option<Evaluation> {
    match on {
        Some(false) => None,
        Some(true) => Some(Evaluation::Undefined),
        None => Some(match value {
            Evaluation::Unknown => Evaluation::Unknown,
            Evaluation::Undefined => Evaluation::Undefined,
            _ => Evaluation::Undecided,
        }),
    }
}

impl Taylor {
    /// Whether the cut of a function of `argument` matters: the argument
    /// depends on the variable, along a complex variable or with an
    /// argument not real by its facts.
    pub(super) fn cut_matters(&mut self, ctx: &Ctx<'_>, argument: Expr) -> Result<bool, Error> {
        if !self.varies(ctx, argument)? {
            return Ok(false);
        }
        let real = ctx
            .facts(argument)?
            .domain
            .standard
            .contains(StandardDomain::REALS);
        Ok(!(self.real && real))
    }

    /// Whether `e` depends on the variable (structurally, as `derivative`
    /// reads it: guards included).
    pub(super) fn varies(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        if e == self.variable {
            return Ok(true);
        }
        if let Some(&known) = self.varying.get(&e) {
            return Ok(known);
        }
        let mut varies = false;
        match ctx.view(e)? {
            NodeView::Call { arguments, .. } | NodeView::Apply { arguments, .. } => {
                for &argument in arguments {
                    if self.varies(ctx, argument)? {
                        varies = true;
                        break;
                    }
                }
            }
            NodeView::Guarded { value, conditions } => {
                varies = self.varies(ctx, value)?;
                for &condition in conditions {
                    if varies {
                        break;
                    }
                    varies = self.varies(ctx, condition)?;
                }
            }
            _ => {}
        }
        self.varying.insert(e, varies);
        Ok(varies)
    }

    /// The jet `value, undefined, ...` when `w` (the function's cut value
    /// at the point) lies on `(-∞, 0]`; `None` when it does not.
    pub(super) fn on_cut(&self, value: &Evaluation, w: &Evaluation) -> Option<Jet> {
        let filler = beyond(on_cut(w), w)?;
        Some(self.after(value.clone(), filler))
    }

    /// `arctan2(y, x)` (real values) on its cut `y = 0, x ≤ 0`.
    pub(super) fn on_point_angle_cut(
        &self,
        value: &Evaluation,
        y: &Evaluation,
        x: &Evaluation,
    ) -> Option<Jet> {
        let on = match (zero(y), on_cut(x)) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        };
        let filler = beyond(on, y)?;
        Some(self.after(value.clone(), filler))
    }

    /// `value`, then `filler` for every other coefficient.
    fn after(&self, value: Evaluation, filler: Evaluation) -> Jet {
        let mut jet = vec![filler; self.order + 1];
        jet[0] = value;
        jet
    }
}
