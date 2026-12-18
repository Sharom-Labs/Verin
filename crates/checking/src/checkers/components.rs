//! Exact instantiation of `Verin.Rules.simplifyConjugateNorm`. This checks
//! the claim from the output, without calling the proposing simplify rule.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

pub(super) fn identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [z],
    } = ctx.view(output)?
    else {
        return Ok(false);
    };
    if function != B::Magnitude.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [radicand, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*radicand)?
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() {
        return Ok(false);
    }
    let other = if a == z {
        *b
    } else if b == z {
        *a
    } else {
        return Ok(false);
    };
    // Neither side drops z's definedness; multiplication and conjugation
    // are strict and the nonnegative real radicand includes zero.
    Ok(
        matches!(ctx.view(other)?, NodeView::Call { function, arguments: [w] }
        if w == z && Some(function) == ctx.registry().function("conjugate"))
            && ctx.facts(*z)?.is_finite_scalar(),
    )
}
