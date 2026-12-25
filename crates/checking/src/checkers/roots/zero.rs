//! Prove an algebraic constant is zero by a rational relation and exclusion
//! of its nonzero roots, never by a small numerical residual alone.

use verin_arithmetic::{Ball, Dyadic};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

use super::super::boxes::ComplexBox;
use super::{minimal::enclosure, quotient::residual_relation, trig_relation};

/// A bounded, total grammar. Only a rational-angle call or a nontrivial
/// algebraic radicand justifies elimination. Ordinary numeric or symbolic
/// sums do not enter the ball evaluator or the quotient arithmetic.
fn scan(
    ctx: &Ctx<'_>,
    e: Expr,
    weight: u32,
    budget: &mut u32,
    interesting: &mut bool,
) -> Result<bool, Error> {
    let Some(left) = budget.checked_sub(weight) else {
        return Ok(false);
    };
    *budget = left;
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => n.bit_length() <= 48,
        NodeView::Rational(q) => {
            q.numerator().bit_length() <= 48 && q.denominator().bit_length() <= 48
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &arg in arguments {
                if !scan(ctx, arg, weight, budget, interesting)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let (n, fractional) = match ctx.view(*exponent)? {
                NodeView::Integer(n) => (n.to_i64(), false),
                NodeView::Rational(q) if q.denominator().bit_length() <= 4 => {
                    (q.numerator().to_i64(), true)
                }
                _ => return Ok(false),
            };
            let Some(n) = n.filter(|n| (1..=8).contains(n)) else {
                return Ok(false);
            };
            *interesting |= fractional && matches!(ctx.view(*base)?, NodeView::Call { .. });
            scan(ctx, *base, weight * n as u32, budget, interesting)?
        }
        NodeView::Call {
            function,
            arguments: [angle],
        } if function == B::Sin.id() || function == B::Cos.id() || function == B::Tan.id() => {
            let supported = trig_relation::eligible(ctx, function, *angle)?;
            *interesting |= supported;
            supported
        }
        _ => false,
    })
}

/// The exact checker reconstructs the relation rather than taking one from
/// the rewriter. All admitted operations are defined at these constants.
pub(crate) fn proves(ctx: &Ctx<'_>, input: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() || arguments.len() > 8 {
        return Ok(false);
    }
    let mut interesting = false;
    if !scan(ctx, input, 1, &mut 32, &mut interesting)? || !interesting {
        return Ok(false);
    }
    select_zero(ctx, input)
}

/// Find the exact zero root of a relation, independently of the shape of
/// the expression. Bound the quotient separately from the small checker.
pub(in crate::checkers) fn select_zero(ctx: &Ctx<'_>, input: Expr) -> Result<bool, Error> {
    let bits = 48;
    let Some(z) = enclosure(ctx, input, bits)? else {
        return Ok(false);
    };
    if !z.contains_zero() {
        return Ok(false);
    }
    let relation = match residual_relation(ctx, input) {
        Ok(relation) => relation,
        Err(_) => {
            ctx.check()?;
            return Ok(false);
        }
    };
    // Once P(input)=0 is known, only the cofactor needs an enclosure.
    // P = X^k Q, Q(0) ≠ 0. Excluding 0 from Q(z) proves input = 0.
    let Some(k) = relation.iter().position(|q| !q.is_zero()) else {
        return Ok(false);
    };
    if k == 0 {
        return Ok(false);
    }
    if k + 1 == relation.len() {
        return Ok(true);
    }
    let mut value = ComplexBox::real(Ball::from_dyadic(Dyadic::ZERO));
    for q in relation[k..].iter().rev() {
        let constant = ComplexBox::real(Ball::from_rational(q, bits, ctx.run())?);
        value = value.multiply(&z, bits, ctx.run())?.add(&constant, bits)?;
    }
    Ok(!value.contains_zero())
}
