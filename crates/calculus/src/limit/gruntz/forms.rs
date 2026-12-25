//! Exact forms that Gruntz's algorithm can compare or cancel, for calls it
//! can't read as they are:
//!
//! | Call | Form | Where |
//! |---|---|---|
//! | `sinh u`, `cosh u`, `tanh u` | exponentials | everywhere |
//! | `arctan u` | `±π/2 - arctan(1/u)` | real `u → ±∞` |
//! | `arsinh u` | `±log(√(u² + 1) ± u)` | real `u → ±∞` |
//! | `arcosh u` | `log(u + √(u² - 1))` | real `u → ∞` |
//! | `artanh u` | `(log(1 + u) - log(1 - u))/2` | real `u → ±1` with `-1 < u < 1` |
//! | `Γ(u + n)`, `log_gamma(u + n)` | from `Γ(u)`, `log_gamma(u)` by the recurrence | real `u → ∞`, both present |

use verin_kernel::{BuiltinFunction as F, Expr, IdSet, Integer, NodeView, Rational};
use verin_rewriting::substitute_exact;

use super::{Gruntz, positive_symbol};
use crate::derivative::named::Named;
use crate::limit::outcome::{Outcome, Stop, is_real, soften};

/// The largest difference of two arguments of `Γ` that is written out.
const LARGEST_SHIFT: i64 = 32;
/// The first index of the symbols standing for values of `Γ`.
const GAMMA_SYMBOLS: u32 = 300;

/// Calls whose arguments differ by integers.
struct Shifts {
    head: Named,
    base: Expr,
    least: i64,
    calls: Vec<(Expr, i64)>,
}

impl Gruntz<'_, '_> {
    /// `e` with the calls of the table written in their forms.
    pub(crate) fn exact_form(&mut self, e: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let calls = self.calls(e, |head| {
            matches!(
                head,
                Named::Sinh
                    | Named::Cosh
                    | Named::Tanh
                    | Named::Arctan
                    | Named::Arsinh
                    | Named::Arcosh
                    | Named::Artanh
                    | Named::GammaFunction
                    | Named::LogGamma
            )
        })?;
        let gamma = |head: Named| matches!(head, Named::GammaFunction | Named::LogGamma);
        let gammas = calls.iter().filter(|&&(_, head, _)| gamma(head)).count();
        let mut replacements: Vec<(Expr, Expr)> = Vec::with_capacity(calls.len());
        for (call, head, u) in calls {
            if gamma(head) {
                continue;
            }
            let real = is_real(ctx, u)?;
            let u = if replacements.is_empty() {
                u
            } else {
                substitute_exact(ctx, u, &replacements)?
            };
            if let Some(form) = self.form(head, u, real)? {
                replacements.push((call, form));
            }
        }
        let written = if replacements.is_empty() {
            e
        } else {
            substitute_exact(ctx, e, &replacements)?
        };
        if gammas < 2 {
            return Ok(written);
        }
        self.shifted_gammas(written)
    }

    /// The calls `head(u)` that mention `y`, children before containers.
    fn calls(
        &mut self,
        e: Expr,
        wanted: impl Fn(Named) -> bool,
    ) -> Result<Vec<(Expr, Named, Expr)>, Stop> {
        let ctx = self.ctx;
        let mut calls = Vec::new();
        let mut seen = IdSet::default();
        let mut stack = vec![(e, None)];
        while let Some((node, done)) = stack.pop() {
            if let Some((head, u)) = done {
                calls.push((node, head, u));
                continue;
            }
            if !seen.insert(node) || !self.mentions(node)? {
                continue;
            }
            if let NodeView::Call {
                function,
                arguments: &[u],
            } = ctx.view(node)?
                && let Some(head) = self.named.of(ctx, function)
                && wanted(head)
            {
                stack.push((node, Some((head, u))));
            }
            let mut children = Vec::new();
            super::rewrite::push_children(ctx, node, &mut children)?;
            stack.extend(children.into_iter().map(|child| (child, None)));
        }
        Ok(calls)
    }

    fn form(&mut self, head: Named, u: Expr, real: bool) -> Result<Option<Expr>, Stop> {
        let ctx = self.ctx;
        let n = |k: i64| ctx.integer(Integer::from_i64(k));
        let half =
            ctx.rational(Rational::from_i128_ratio(1, 2).map_err(verin_kernel::Error::from)?)?;
        let negative = |e: Expr| ctx.multiply(n(-1)?, e);
        let log = |e: Expr| ctx.construct_builtin(F::Log, &[e]);
        if matches!(head, Named::Sinh | Named::Cosh | Named::Tanh) {
            let grows = ctx.construct_builtin(F::Exp, &[u])?;
            let decays = ctx.construct_builtin(F::Exp, &[negative(u)?])?;
            let difference = ctx.add(grows, negative(decays)?)?;
            let sum = ctx.add(grows, decays)?;
            return Ok(Some(match head {
                Named::Sinh => ctx.multiply(half, difference)?,
                Named::Cosh => ctx.multiply(half, sum)?,
                _ => ctx.multiply(difference, ctx.power(sum, n(-1)?)?)?,
            }));
        }
        if !real {
            return Ok(None);
        }
        let up = match soften(self.limit(u))? {
            Some(Outcome::PositiveInfinity) => true,
            Some(Outcome::NegativeInfinity) => false,
            Some(Outcome::Value(_)) if head == Named::Artanh => {
                let above = ctx.add(n(1)?, u)?;
                let below = ctx.add(n(1)?, negative(u)?)?;
                if soften(self.sign(above))? != Some(1) || soften(self.sign(below))? != Some(1) {
                    return Ok(None);
                }
                let difference = ctx.add(log(above)?, negative(log(below)?)?)?;
                return Ok(Some(ctx.multiply(half, difference)?));
            }
            _ => return Ok(None),
        };
        // √(u² + c)
        let root =
            |c: i64| ctx.construct_builtin(F::Sqrt, &[ctx.add(ctx.power(u, n(2)?)?, n(c)?)?]);
        Ok(match head {
            Named::Arctan => {
                let pi = ctx.construct(
                    ctx.registry().function("pi").expect("registered constant"),
                    &[],
                )?;
                let at_infinity = ctx.multiply(half, pi)?;
                let rest = Named::Arctan.call(ctx, &[ctx.power(u, n(-1)?)?])?;
                Some(ctx.add(
                    if up {
                        at_infinity
                    } else {
                        negative(at_infinity)?
                    },
                    negative(rest)?,
                )?)
            }
            Named::Arsinh if up => Some(log(ctx.add(u, root(1)?)?)?),
            // arsinh is odd.
            Named::Arsinh => Some(negative(log(ctx.add(negative(u)?, root(1)?)?)?)?),
            Named::Arcosh if up => Some(log(ctx.add(u, root(-1)?)?)?),
            _ => None,
        })
    }

    /// `e` with values of `Γ` (and of `log_gamma`) at arguments that differ
    /// by integers written with the one at the least argument `u → ∞`:
    /// `Γ(u + n) = u·(u + 1)⋯(u + n - 1)·Γ(u)`.
    fn shifted_gammas(&mut self, e: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let calls = self.calls(e, |head| {
            matches!(head, Named::GammaFunction | Named::LogGamma)
        })?;
        if calls.len() < 2 {
            return Ok(e);
        }
        let n = |k: i64| ctx.integer(Integer::from_i64(k));
        let mut groups: Vec<Shifts> = Vec::new();
        for (call, head, u) in calls {
            if !is_real(ctx, u)? || soften(self.limit(u))? != Some(Outcome::PositiveInfinity) {
                continue;
            }
            let mut found = false;
            for group in &mut groups {
                if group.head != head {
                    continue;
                }
                let difference = ctx.add(u, ctx.multiply(n(-1)?, group.base)?)?;
                if let NodeView::Integer(shift) = ctx.view(difference)?
                    && let Some(shift) = shift.to_i64()
                    && shift.abs() <= LARGEST_SHIFT
                {
                    group.least = group.least.min(shift);
                    group.calls.push((call, shift));
                    found = true;
                    break;
                }
            }
            if !found {
                groups.push(Shifts {
                    head,
                    base: u,
                    least: 0,
                    calls: vec![(call, 0)],
                });
            }
        }
        let mut replacements = Vec::new();
        // `Γ(u)` and `log_gamma(u)`, positive on a tail, stand as positive
        // symbols, so that they cancel.
        let mut values = Vec::new();
        for group in &groups {
            if group.calls.len() < 2 {
                continue;
            }
            let least = ctx.add(group.base, n(group.least)?)?;
            let gamma = group.head == Named::GammaFunction;
            let value = positive_symbol(ctx, GAMMA_SYMBOLS + values.len() as u32)?;
            values.push((value, group.head.call(ctx, &[least])?));
            for &(call, shift) in &group.calls {
                let mut parts = vec![value];
                for k in 0..shift - group.least {
                    let factor = ctx.add(least, n(k)?)?;
                    parts.push(if gamma {
                        factor
                    } else {
                        ctx.construct_builtin(F::Log, &[factor])?
                    });
                }
                let form = match parts.as_slice() {
                    [single] => *single,
                    _ => ctx.construct_builtin(if gamma { F::Multiply } else { F::Add }, &parts)?,
                };
                if form != call {
                    replacements.push((call, form));
                }
            }
        }
        if replacements.is_empty() {
            return Ok(e);
        }
        let written = substitute_exact(ctx, e, &replacements)?;
        Ok(substitute_exact(ctx, written, &values)?)
    }
}
