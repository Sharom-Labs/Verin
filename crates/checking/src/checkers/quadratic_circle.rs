//! Prove that a homogeneous quadratic on one sine/cosine pair is constant.
//! Read the coefficients from the original factored terms, independently of
//! the producer's expansion and trigonometric reduction.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView};

pub(super) fn identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    if !literal(ctx, output)? {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: terms,
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() || !(2..=8).contains(&terms.len()) {
        return Ok(false);
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::from_i64(1))?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let mut angle = None;
    let (mut ss, mut sc, mut cc) = (zero, zero, zero);
    let mut binomial = false;
    for &term in terms {
        ctx.check()?;
        let (mut weight, mut square) = (one, term);
        if let NodeView::Call {
            function,
            arguments: [a, b],
        } = ctx.view(term)?
            && function == B::Multiply.id()
        {
            if literal(ctx, *a)? {
                (weight, square) = (*a, *b);
            } else if literal(ctx, *b)? {
                (weight, square) = (*b, *a);
            }
        }
        let NodeView::Call {
            function,
            arguments: [base, exponent],
        } = ctx.view(square)?
        else {
            return Ok(false);
        };
        if function != B::Power.id() || *exponent != two {
            return Ok(false);
        }
        let linear = match ctx.view(*base)? {
            NodeView::Call {
                function,
                arguments: parts @ [_, _],
            } if function == B::Add.id() => {
                binomial = true;
                parts
            }
            _ => std::slice::from_ref(base),
        };
        let mut coefficients = [zero; 2];
        for &part in linear {
            let (mut coefficient, mut wave) = (one, None);
            let factors = match ctx.view(part)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == B::Multiply.id() && arguments.len() <= 4 => arguments,
                _ => std::slice::from_ref(&part),
            };
            for &factor in factors {
                if let NodeView::Call {
                    function,
                    arguments: [u],
                } = ctx.view(factor)?
                    && (function == B::Sin.id() || function == B::Cos.id())
                {
                    if wave.is_some() || angle.is_some_and(|seen| seen != *u) || !total(ctx, *u)? {
                        return Ok(false);
                    }
                    angle = Some(*u);
                    wave = Some(usize::from(function == B::Cos.id()));
                } else if literal(ctx, factor)? || surd(ctx, factor)? {
                    coefficient = ctx.multiply(coefficient, factor)?;
                } else {
                    return Ok(false);
                }
            }
            let Some(i) = wave else {
                return Ok(false);
            };
            coefficients[i] = ctx.add(coefficients[i], coefficient)?;
        }
        let [s, c] = coefficients;
        ss = ctx.add(ss, ctx.multiply(weight, ctx.power(s, two)?)?)?;
        cc = ctx.add(cc, ctx.multiply(weight, ctx.power(c, two)?)?)?;
        sc = ctx.add(sc, ctx.multiply(weight, ctx.multiply(s, c)?)?)?;
    }
    // The cross coefficient is two times sc; it must vanish. Equal
    // diagonal coefficients then multiply sin(u)^2 + cos(u)^2 = 1.
    Ok(binomial && sc == zero && ss == output && cc == output)
}

fn literal(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

fn surd(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?, NodeView::Call { function, arguments: [base, exponent] }
        if function == B::Power.id() && literal(ctx, *base)?
            && ctx.facts(*base)?.bits.contains(verin_kernel::FactBits::POSITIVE)
            && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
                if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))),
    )
}

fn total(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if literal(ctx, e)? {
        return Ok(true);
    }
    if !matches!(ctx.view(e)?, NodeView::Symbol(_)) {
        return Ok(false);
    }
    let facts = ctx.stored_facts(e)?;
    Ok(facts.is_finite_scalar() && !facts.bits.contains(verin_kernel::FactBits::HAS_SLOT_VALUE))
}
