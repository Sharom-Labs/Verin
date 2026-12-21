//! Exact instantiation of the complex-component identities, without
//! calling the proposing simplify rules.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

pub(super) fn norm_identity(ctx: &Ctx<'_>, input: Expr, z: Expr) -> Result<bool, Error> {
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
    let other = if *a == z {
        *b
    } else if *b == z {
        *a
    } else {
        return Ok(false);
    };
    // Neither side drops z's definedness; multiplication and conjugation
    // are strict and the nonnegative real radicand includes zero.
    Ok(
        matches!(ctx.view(other)?, NodeView::Call { function, arguments: [w] }
        if *w == z && Some(function) == ctx.registry().function("conjugate"))
            && ctx.facts(z)?.is_finite_scalar(),
    )
}

/// Verify a single instance, in its outer multiplicative context. Neither
/// the magnitude nor the sign can erase the definedness of their argument.
pub(super) fn sign_identity(ctx: &Ctx<'_>, factors: &[Expr], output: Expr) -> Result<bool, Error> {
    let Some(sign) = ctx.registry().function("sign") else {
        return Ok(false);
    };
    let matches_sign = |e, z| -> Result<bool, Error> {
        Ok(
            matches!(ctx.view(e)?, NodeView::Call { function, arguments: [a] }
            if function == sign && *a == z),
        )
    };
    for (i, &norm) in factors.iter().enumerate() {
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments: [z],
        } = ctx.view(norm)?
        else {
            continue;
        };
        if function != B::Magnitude.id() || !ctx.facts(*z)?.is_finite_scalar() {
            continue;
        }
        for (j, &factor) in factors.iter().enumerate() {
            if i == j {
                continue;
            }
            let value = if matches_sign(factor, *z)? {
                *z
            } else if let NodeView::Call {
                function,
                arguments,
            } = ctx.view(factor)?
                && function == B::Add.id()
            {
                let mut rest = Vec::with_capacity(arguments.len());
                let mut found = false;
                for &t in arguments {
                    if !found && matches_sign(t, *z)? {
                        found = true;
                    } else {
                        rest.push(t);
                    }
                }
                if !found {
                    continue;
                }
                let rest = ctx.construct_builtin(B::Add, &rest)?;
                if ctx.may_be_infinite(rest)? {
                    continue;
                }
                ctx.add(*z, ctx.multiply(norm, rest)?)?
            } else {
                continue;
            };
            let mut proposed = Vec::with_capacity(factors.len() - 1);
            proposed.push(value);
            proposed.extend(
                factors
                    .iter()
                    .enumerate()
                    .filter_map(|(k, &f)| (k != i && k != j).then_some(f)),
            );
            if ctx.construct_builtin(B::Multiply, &proposed)? == output {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
