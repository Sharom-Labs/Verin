//! Normalize exact one-symbol real comparisons without rebuilding the
//! expression or touching its guards. This is not a general linear solver.
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational, StandardDomain,
};

use super::bounds::literal;

pub(super) fn relation(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, F, Rational)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[left, right],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let Some((op, reverse)) = [
        (F::Less, F::Greater),
        (F::Greater, F::Less),
        (F::LessOrEqual, F::GreaterOrEqual),
        (F::GreaterOrEqual, F::LessOrEqual),
        (F::Equal, F::Equal),
        (F::NotEqual, F::NotEqual),
    ]
    .into_iter()
    .find(|(op, _)| op.id() == function) else {
        return Ok(None);
    };
    // Literal/symbol bounds already have a cheaper path.
    let composite = |e| {
        Ok::<_, Error>(matches!(ctx.view(e)?, NodeView::Call { function, .. }
        if function == F::Add.id() || function == F::Multiply.id()))
    };
    if !composite(left)? && !composite(right)? {
        return Ok(None);
    }
    let mut form = Affine {
        symbol: None,
        scale: Rational::from_integer(Integer::ZERO),
        offset: Rational::from_integer(Integer::ZERO),
        remaining: 16,
    };
    let one = Rational::from_integer(Integer::ONE);
    if !form.read(ctx, left, &one)? || !form.read(ctx, right, &one.negate())? {
        return Ok(None);
    }
    let Some(x) = form.symbol else {
        return Ok(None);
    };
    if form.scale.is_zero() {
        return Ok(None);
    }
    let cut = form.offset.negate().divide(&form.scale, ctx.run())?;
    Ok(Some((
        x,
        if form.scale.signum() > 0 { op } else { reverse },
        cut,
    )))
}

struct Affine {
    symbol: Option<Expr>,
    scale: Rational,
    offset: Rational,
    remaining: usize,
}

impl Affine {
    fn read(&mut self, ctx: &Ctx<'_>, e: Expr, weight: &Rational) -> Result<bool, Error> {
        if self.remaining == 0 {
            return Ok(false);
        }
        self.remaining -= 1;
        ctx.check()?;
        if let Some(q) = literal(ctx, e)? {
            if !small(&q) {
                return Ok(false);
            }
            self.offset = self
                .offset
                .add(&q.multiply(weight, ctx.run())?, ctx.run())?;
            return Ok(true);
        }
        match ctx.view(e)? {
            NodeView::Symbol(_)
                if self.symbol.is_none_or(|s| s == e)
                    && ctx
                        .facts(e)?
                        .domain
                        .standard
                        .contains(StandardDomain::REALS) =>
            {
                self.symbol = Some(e);
                self.scale = self.scale.add(weight, ctx.run())?;
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() => {
                for &a in arguments {
                    if !self.read(ctx, a, weight)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: &[a, b],
            } if function == F::Multiply.id() => {
                for (factor, operand) in [(a, b), (b, a)] {
                    if let Some(q) = literal(ctx, factor)?
                        && small(&q)
                    {
                        return self.read(ctx, operand, &weight.multiply(&q, ctx.run())?);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }
}

fn small(q: &Rational) -> bool {
    q.numerator().bit_length() <= 64 && q.denominator().bit_length() <= 64
}
