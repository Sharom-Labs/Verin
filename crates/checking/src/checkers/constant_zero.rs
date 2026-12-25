//! A three-valued zero test for closed arithmetic. A ball can exclude
//! zero, but only an exact relation can establish zero.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView, Rational, Truth, Value,
};

use super::roots::{minimal, quotient};

pub(super) fn check(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(e)] = args else {
        unreachable!("the zero test takes one expression")
    };
    decide(ctx, *e).map(Value::Truth)
}

fn decide(ctx: &Ctx<'_>, e: Expr) -> Result<Truth, Error> {
    ctx.check()?;
    if let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(e)?
        && function == B::Power.id()
        && let NodeView::Integer(n) = ctx.view(*exponent)?
        && n > &verin_kernel::Integer::ZERO
    {
        // Positive integral powers have exactly the base's zeros, even if
        // the annihilator of the full power would exceed its budget.
        return decide(ctx, *base);
    }
    // Positive rational logarithm identities are exact, including reciprocal
    // arguments. Do not apply the product law across a principal branch cut.
    if let Some(result) = logarithms(ctx, e)? {
        return Ok(result);
    }
    for precision in [48, 96, 192, 384] {
        if let Some(z) = minimal::enclosure(ctx, e, precision)?
            && !z.contains_zero()
        {
            return Ok(Truth::False);
        }
        if precision == 48 {
            if super::roots::zero::proves(ctx, e)? {
                return Ok(Truth::True);
            }
            // The general exact quotient also handles deep compositions and
            // powers that are outside the small residual checker's grammar.
            match quotient::bounded_annihilator(ctx, e, 1) {
                Ok(relation) if relation.degree() == Some(1) => {
                    return Ok(if relation.coefficient(0).is_zero() {
                        Truth::True
                    } else {
                        Truth::False
                    });
                }
                Err(error) if is_refusal(&error) => ctx.check()?,
                Err(error) => return Err(error),
                _ => {}
            }
            if super::roots::zero::select_zero(ctx, e)? {
                return Ok(Truth::True);
            }
        }
    }
    Ok(Truth::Unknown)
}

fn is_refusal(error: &Error) -> bool {
    matches!(
        error.kind,
        ErrorKind::PrecisionNotReached
            | ErrorKind::SolutionNotFound
            | ErrorKind::InvalidArgument { .. }
    )
}

fn rational(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

/// Multiplying the positive arguments to integer powers clears rational
/// weights without an equality decision on transcendental numbers.
fn logarithms(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Truth>, Error> {
    let terms = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => return Ok(None),
    };
    if terms.len() > 32 {
        return Ok(None);
    }
    let mut logs = Vec::with_capacity(terms.len());
    let mut scale: i64 = 1;
    for &e in terms {
        let (weight, log) = if let NodeView::Call {
            function,
            arguments: [a, b],
        } = ctx.view(e)?
            && function == B::Multiply.id()
            && let Some(weight) = rational(ctx, *a)?
        {
            (weight, *b)
        } else {
            (Rational::ONE, e)
        };
        let NodeView::Call {
            function,
            arguments: [arg],
        } = ctx.view(log)?
        else {
            return Ok(None);
        };
        if function != B::Log.id() {
            return Ok(None);
        }
        let Some(q) = rational(ctx, *arg)?.filter(|q| {
            *q > Rational::ZERO
                && q.numerator().bit_length() <= 256
                && q.denominator().bit_length() <= 256
        }) else {
            return Ok(None);
        };
        let (Some(p), Some(d)) = (weight.numerator().to_i64(), weight.denominator().to_i64())
        else {
            return Ok(None);
        };
        let Some(s) = scale.checked_mul(d).filter(|&s| s <= 1024) else {
            return Ok(None);
        };
        scale = s;
        logs.push((q, p, d));
    }
    let mut product = Rational::ONE;
    for (q, p, d) in logs {
        let Some(power) = p
            .checked_mul(scale / d)
            .filter(|k| k.unsigned_abs() <= 1024)
        else {
            return Ok(None);
        };
        product = product.multiply(&q.power(power, ctx.run())?, ctx.run())?;
    }
    Ok(Some(if product == Rational::ONE {
        Truth::True
    } else {
        Truth::False
    }))
}
