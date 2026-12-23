//! Preserve all real magnitude comparisons against a nonnegative rational:
//! squaring is strictly increasing on nonnegative reals.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, NodeView, StandardDomain};

use crate::build;

#[derive(Clone, Copy)]
pub(crate) struct Comparison {
    argument: Expr,
    bound: Expr,
    reversed: bool,
}

fn read(
    ctx: &Ctx<'_>,
    magnitude: Expr,
    bound: Expr,
    reversed: bool,
) -> Result<Option<Comparison>, Error> {
    let Some(&[argument]) = build::builtin_arguments(ctx, magnitude, F::Magnitude)? else {
        return Ok(None);
    };
    Ok(build::rational_value(ctx, bound)?
        .filter(|q| q.signum() >= 0)
        .map(|_| Comparison {
            argument,
            bound,
            reversed,
        }))
}

/// Recover the same comparison when the caller supplied an equality as a
/// residual `scale * |argument| + offset = bound`.
fn affine(ctx: &Ctx<'_>, e: Expr, bound: Expr) -> Result<Option<Comparison>, Error> {
    if build::rational_value(ctx, bound)?.is_none() {
        return Ok(None);
    }
    let (term, offset) = match build::builtin_arguments(ctx, e, F::Add)? {
        Some(&[a, b]) if build::rational_value(ctx, a)?.is_some() => (b, Some(a)),
        Some(&[a, b]) if build::rational_value(ctx, b)?.is_some() => (a, Some(b)),
        _ => (e, None),
    };
    let (magnitude, scale) = match build::builtin_arguments(ctx, term, F::Multiply)? {
        Some(&[a, b]) if build::rational_value(ctx, a)?.is_some() => (b, Some(a)),
        Some(&[a, b]) if build::rational_value(ctx, b)?.is_some() => (a, Some(b)),
        _ => (term, None),
    };
    if !build::is_builtin(ctx, magnitude, F::Magnitude)? {
        return Ok(None);
    }
    let mut threshold = match offset {
        Some(q) => build::subtract(ctx, bound, q)?,
        None => bound,
    };
    if let Some(q) = scale {
        if build::is_zero(ctx, q)? {
            return Ok(None);
        }
        threshold = build::divide(ctx, threshold, q)?;
    }
    read(ctx, magnitude, threshold, false)
}

impl Comparison {
    pub(crate) fn equation(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Option<Self>, Error> {
        if let Some(comparison) = Self::read(ctx, left, right)? {
            return Ok(Some(comparison));
        }
        if let Some(comparison) = affine(ctx, left, right)? {
            return Ok(Some(comparison));
        }
        affine(ctx, right, left)
    }

    pub(crate) fn read(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Option<Self>, Error> {
        if let Some(comparison) = read(ctx, left, right, false)? {
            return Ok(Some(comparison));
        }
        read(ctx, right, left, true)
    }

    pub(crate) fn squares(
        self,
        ctx: &Ctx<'_>,
        local: &[(Expr, Expr)],
    ) -> Result<Option<(Expr, Expr)>, Error> {
        let argument = if local.is_empty() {
            self.argument
        } else {
            verin_rewriting::substitute_exact(ctx, self.argument, local)?
        };
        let facts = ctx.stored_facts(argument)?;
        if !facts.is_finite_scalar() || !facts.domain.standard.contains(StandardDomain::REALS) {
            // |z|² is not z² in general.
            return Ok(None);
        }
        let two = build::integer(ctx, 2)?;
        let a = ctx.power(argument, two)?;
        let b = ctx.power(self.bound, two)?;
        Ok(Some(if self.reversed { (b, a) } else { (a, b) }))
    }
}

/// A bounded, innermost-first search through arithmetic and scalar tests.
/// Do not pull a magnitude out of a binder or a conditional expression:
/// its operand need not be defined on an inactive path.
pub(crate) fn innermost(
    ctx: &Ctx<'_>,
    expression: Expr,
    variable: Expr,
    fuel: &mut usize,
) -> Result<Option<(Expr, Expr)>, Error> {
    let Some(remains) = fuel.checked_sub(1) else {
        return Ok(None);
    };
    *fuel = remains;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(expression)?
    else {
        return Ok(None);
    };
    if function == F::Magnitude.id()
        && let &[argument] = arguments
    {
        if let Some(inner) = innermost(ctx, argument, variable, fuel)? {
            return Ok(Some(inner));
        }
        let facts = ctx.stored_facts(argument)?;
        return Ok((facts.is_finite_scalar()
            && facts.domain.standard.contains(StandardDomain::REALS)
            && build::mentions(ctx, argument, &[variable])?)
        .then_some((expression, argument)));
    }
    if [
        F::Add,
        F::Multiply,
        F::And,
        F::Equal,
        F::NotEqual,
        F::Less,
        F::LessOrEqual,
        F::Greater,
        F::GreaterOrEqual,
    ]
    .iter()
    .any(|f| f.id() == function)
    {
        for &argument in arguments {
            if let Some(found) = innermost(ctx, argument, variable, fuel)? {
                return Ok(Some(found));
            }
        }
    }
    Ok(None)
}
