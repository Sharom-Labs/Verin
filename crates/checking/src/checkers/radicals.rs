//! Check a proposed denesting by squaring its output and proving its sign,
//! not by recomputing a candidate from the input's coefficients.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, Integer, NodeView, Rational};

pub(super) fn identity(ctx: &Ctx<'_>, input: Expr, output: &[Expr]) -> Result<bool, Error> {
    let [a, b] = output else { return Ok(false) };
    let NodeView::Call {
        function,
        arguments: [radicand, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id() {
        return Ok(false);
    }
    if matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64() == Some(-1)) {
        return inverse_product(ctx, *radicand, *a, *b);
    }
    if !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(false);
    }
    let two = ctx.integer(Integer::from_i64(2))?;
    let square_and_sign = |value| -> Result<Option<_>, Error> {
        if !closed_surd_term(ctx, value)? {
            return Ok(None);
        }
        let facts = ctx.facts(value)?;
        let positive = facts.bits.contains(FactBits::POSITIVE | FactBits::ZERO);
        let negative = facts.bits.contains(FactBits::NEGATIVE);
        if !positive && !negative {
            return Ok(None);
        }
        let square = ctx.power(value, two)?;
        let q = match ctx.view(square)? {
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            NodeView::Rational(q) => q.clone(),
            _ => return Ok(None),
        };
        Ok(Some((square, q, positive)))
    };
    let (Some((aa, qa, pos_a)), Some((bb, qb, pos_b))) =
        (square_and_sign(*a)?, square_and_sign(*b)?)
    else {
        return Ok(false);
    };
    let nonnegative = match (pos_a, pos_b) {
        (true, true) => true,
        (true, false) => qa >= qb,
        (false, true) => qa <= qb,
        (false, false) => false,
    };
    if !nonnegative {
        return Ok(false);
    }
    let cross = ctx.construct_builtin(B::Multiply, &[two, *a, *b])?;
    Ok(ctx.construct_builtin(B::Add, &[aa, bb, cross])? == *radicand)
}

/// Confirm that the result is a multiplicative inverse, without reading
/// or reusing the generator's norm calculation.
fn inverse_product(ctx: &Ctx<'_>, denominator: Expr, a: Expr, b: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [c, d],
    } = ctx.view(denominator)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() {
        return Ok(false);
    }
    for e in [a, b, *c, *d] {
        if !closed_surd_term(ctx, e)? {
            return Ok(false);
        }
    }
    let product = ctx.construct_builtin(
        B::Add,
        &[
            ctx.multiply(a, *c)?,
            ctx.multiply(a, *d)?,
            ctx.multiply(b, *c)?,
            ctx.multiply(b, *d)?,
        ],
    )?;
    Ok(matches!(ctx.view(product)?, NodeView::Integer(n) if n.to_i64() == Some(1)))
}

/// A real rational or a rational multiple of the positive root of a
/// positive rational. These leaves are defined everywhere.
fn closed_surd_term(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let rational = |value| -> Result<bool, Error> {
        Ok(matches!(
            ctx.view(value)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ))
    };
    if rational(e)? {
        return Ok(true);
    }
    let radical = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [a, b],
        } if function == B::Multiply.id() => {
            if rational(*a)? {
                *b
            } else if rational(*b)? {
                *a
            } else {
                return Ok(false);
            }
        }
        _ => e,
    };
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(radical)?
    else {
        return Ok(false);
    };
    Ok(function == B::Power.id()
        && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
        && rational(*base)?
        && ctx.facts(*base)?.bits.contains(FactBits::POSITIVE))
}
