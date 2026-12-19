//! Local checked-rule moves. Unlike a Fu pass they never call whole-tree
//! expansion, factorization, cancellation, or another simplifier.

use verin_kernel::{BuiltinFunction as B, Error, Expr, FunctionId, NodeView};

use super::{Method, Tools, fu_chains};
use crate::rewrite::{integer, power_parts, sign, small_integer, sum};

#[derive(Clone, Copy)]
pub(crate) enum Move {
    Guarded(&'static Method),
    Kronecker(&'static Method),
    Bessel(&'static Method),
    Angle,
    ProductToSum,
    SumToProduct,
    LogOfExp,
    LogOfPower,
    Distribute,
}

/// The argument shape only needed by a subset of search moves.
pub(crate) fn argument_head(
    ctx: &verin_kernel::Ctx<'_>,
    head: FunctionId,
    args: &[Expr],
) -> Result<Option<FunctionId>, Error> {
    if head == B::Log.id()
        && let [arg] = args
    {
        return Ok(match ctx.view(*arg)? {
            NodeView::Call { function, .. } => Some(function),
            _ => None,
        });
    }
    super::base_head(ctx, head, args)
}

impl Move {
    pub(crate) fn for_method(method: &'static Method, moves: &mut Vec<Self>) {
        match method.name {
            "trig.fu" | "trig" => {
                if !moves.iter().any(|rule| matches!(rule, Self::Angle)) {
                    moves.extend([Self::Angle, Self::ProductToSum, Self::SumToProduct]);
                }
                if method.name == "trig" {
                    moves.push(Self::Guarded(method));
                }
            }
            "trig.matching"
            | "powers.combine"
            | "powers.denest"
            | "logs"
            | "components"
            | "piecewise"
            | "radicals.denest"
            | "radicals.rationalize"
            | "gamma.recurrence"
            | "gamma.reflection"
            | "gamma.duplication" => {
                moves.push(Self::Guarded(method));
                if method.name == "logs" {
                    moves.extend([Self::LogOfExp, Self::LogOfPower]);
                }
            }
            "kronecker" => moves.push(Self::Kronecker(method)),
            "bessel" => moves.push(Self::Bessel(method)),
            "rational" => moves.push(Self::Distribute),
            _ => {} // In particular, no algorithm runs inside the e-graph.
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Guarded(method) | Self::Kronecker(method) | Self::Bessel(method) => method.name,
            Self::Angle => "angle-expansion",
            Self::ProductToSum => "product-to-sum",
            Self::SumToProduct => "sum-to-product",
            Self::LogOfExp => "log-exp",
            Self::LogOfPower => "log-power",
            Self::Distribute => "distribute",
        }
    }

    pub(crate) fn search_shape(
        self,
        circular: bool,
        waves: bool,
        binary_sum: bool,
        binary_product: bool,
    ) -> bool {
        match self {
            Self::ProductToSum | Self::SumToProduct => circular,
            Self::Distribute if binary_product => binary_sum,
            Self::Guarded(method) if matches!(method.name, "trig" | "trig.matching") => waves,
            _ => true,
        }
    }

    pub(crate) fn needs_argument_head(self) -> bool {
        match self {
            Self::Guarded(method) => method.base_head.is_some(),
            Self::Kronecker(_) | Self::Distribute | Self::LogOfExp | Self::LogOfPower => true,
            _ => false,
        }
    }

    pub(crate) fn applies(
        self,
        function: FunctionId,
        base: Option<FunctionId>,
        named: Option<FunctionId>,
        bessel: Option<FunctionId>,
    ) -> bool {
        let is = |b: B| function == b.id();
        match self {
            Self::Bessel(_) => is(B::Add) || Some(function) == bessel,
            Self::Kronecker(_) => {
                named.is_some() && (Some(function) == named || (is(B::Power) && base == named))
            }
            Self::Guarded(method) => {
                method.has_head(function)
                    && method.base_head.is_none_or(|head| base == Some(head.id()))
            }
            Self::Angle => is(B::Sin) || is(B::Cos),
            Self::ProductToSum => is(B::Multiply),
            Self::SumToProduct => is(B::Add),
            Self::LogOfExp => is(B::Log) && base == Some(B::Exp.id()),
            Self::LogOfPower => is(B::Log) && base == Some(B::Power.id()),
            Self::Distribute => is(B::Multiply) || (is(B::Power) && base == Some(B::Add.id())),
        }
    }

    pub(crate) fn run(self, tools: &mut Tools<'_, '_>, e: Expr) -> Result<Expr, Error> {
        let ctx = tools.ctx;
        match self {
            Self::Guarded(method) | Self::Kronecker(method) | Self::Bessel(method) => {
                if let Some(applies) = method.applies
                    && let NodeView::Call {
                        function,
                        arguments,
                    } = ctx.view(e)?
                    && !applies(tools, function, arguments)?
                {
                    return Ok(e);
                }
                Ok((method.run)(tools, e, true)?.map_or(e, |r| r.output))
            }
            Self::Angle => fu_chains::expand_angle(ctx, e),
            Self::ProductToSum => fu_chains::multiply_to_sum(ctx, e),
            Self::SumToProduct => fu_chains::sum_to_product(ctx, e),
            Self::Distribute => {
                // Bounded distributivity is a local ring identity, not a
                // recursive call to the expansion algorithm.
                if let NodeView::Call {
                    function,
                    arguments: [a, b],
                } = ctx.view(e)?
                {
                    if function == B::Multiply.id() {
                        for (factor, added) in [(*a, *b), (*b, *a)] {
                            if let Some(&[x, y]) =
                                crate::rewrite::arguments_of(ctx, added, B::Add.id())?
                            {
                                return ctx.add(ctx.multiply(factor, x)?, ctx.multiply(factor, y)?);
                            }
                        }
                    } else if function == B::Power.id()
                        && small_integer(ctx, *b)? == Some(2)
                        && let Some(&[x, y]) = crate::rewrite::arguments_of(ctx, *a, B::Add.id())?
                    {
                        return sum(
                            ctx,
                            &[
                                ctx.power(x, *b)?,
                                crate::rewrite::product(ctx, &[integer(ctx, 2)?, x, y])?,
                                ctx.power(y, *b)?,
                            ],
                        );
                    }
                }
                Ok(e)
            }
            Self::LogOfExp | Self::LogOfPower => {
                let Some(arg) = crate::rewrite::argument_of(ctx, e, B::Log.id())? else {
                    return Ok(e);
                };
                if matches!(self, Self::LogOfExp) {
                    if let Some(u) = crate::rewrite::argument_of(ctx, arg, B::Exp.id())?
                        && sign(ctx, u)?.real
                        && ctx.facts(u)?.is_finite_scalar()
                    {
                        return Ok(u);
                    }
                } else if let (base, Some(power)) = power_parts(ctx, arg)?
                    && sign(ctx, base)?.positive
                    && ctx.facts(base)?.is_finite_scalar()
                    && sign(ctx, power)?.real
                    && ctx.facts(power)?.is_finite_scalar()
                {
                    return ctx.multiply(power, ctx.construct_builtin(B::Log, &[base])?);
                }
                Ok(e)
            }
        }
    }
}

/// Shallow powers of symbols with numeric exponents cannot start a search
/// unless a power rule can fire. There is no sum, log, or trig call to
/// move here (and no exponential to combine). This is a saturation test,
/// not an extraction bound: it excludes no proposed candidates.
pub(crate) fn inert_powers(
    ctx: &verin_kernel::Ctx<'_>,
    input: Expr,
    best: Expr,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [x, y],
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    if function == B::Power.id() && crate::rewrite::is_number(ctx, *y)? {
        if input == best
            && let Some((base, _)) = bare_power(ctx, *x)?
        {
            return Ok(!sign(ctx, base)?.real);
        }
        // Local moves on a power of left and right bare factors cannot
        // denest, distribute, or contract components. If passes combined
        // separate powers of those same factors, the input's sole possible
        // move leads to the already-known incumbent.
        if let NodeView::Call {
            function,
            arguments: [a, b],
        } = ctx.view(*x)?
            && function == B::Multiply.id()
            && matches!(ctx.view(*a)?, NodeView::Symbol(_))
            && matches!(ctx.view(*b)?, NodeView::Symbol(_))
        {
            if input == best {
                return Ok(true);
            }
            if let Some(&[p, q]) = crate::rewrite::arguments_of(ctx, input, B::Multiply.id())?
                && let Some((left, pe)) = bare_power(ctx, p)?
                && let Some((right, qe)) = bare_power(ctx, q)?
                && pe == *y
                && qe == *y
            {
                return Ok((left == *a && right == *b) || (left == *b && right == *a));
            }
        }
    } else if function == B::Multiply.id()
        && input == best
        && let Some((a, p)) = bare_power(ctx, *x)?
        && let Some((b, q)) = bare_power(ctx, *y)?
    {
        return Ok(p != q
            || small_integer(ctx, p)?.is_some()
            || !sign(ctx, a)?.nonnegative
            || !sign(ctx, b)?.nonnegative);
    }
    Ok(false)
}

fn bare_power(ctx: &verin_kernel::Ctx<'_>, e: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    let (base, Some(exponent)) = power_parts(ctx, e)? else {
        return Ok(None);
    };
    Ok((matches!(ctx.view(base)?, NodeView::Symbol(_))
        && crate::rewrite::is_number(ctx, exponent)?)
    .then_some((base, exponent)))
}
