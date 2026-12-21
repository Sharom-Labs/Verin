//! Recognize a bounded, oscillatory factor independently of the amplitude.
//! This only runs after normalizing to a positive real at infinity (also
//! for one-sided limits), never on a transverse complex path.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::derivative::dependence::Dependence;

/// A product of the remaining factors, if at least one factor has a
/// uniform bound and contains a real sine or cosine of the variable.
pub(super) fn amplitude(ctx: &Ctx<'_>, e: Expr, y: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let mut dependence = Dependence::new(ctx, vec![y])?;
    let mut found = false;
    let mut amplitude = Vec::new();
    for &factor in arguments {
        if bounded(ctx, factor, &mut dependence, 0)? == Bound::Oscillatory {
            found = true;
        } else {
            amplitude.push(factor);
        }
    }
    if found {
        ctx.construct_builtin(BuiltinFunction::Multiply, &amplitude)
            .map(Some)
    } else {
        Ok(None)
    }
}

#[derive(PartialEq, Eq)]
enum Bound {
    Unknown,
    Constant,
    Oscillatory,
}

fn bounded(ctx: &Ctx<'_>, e: Expr, dependence: &mut Dependence, depth: u8) -> Result<Bound, Error> {
    if depth == 24 {
        return Ok(Bound::Unknown);
    }
    ctx.check()?;
    if !dependence.mentions(ctx, e, 0)? {
        return Ok(if ctx.facts(e)?.is_finite_scalar() {
            Bound::Constant
        } else {
            Bound::Unknown
        });
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(Bound::Unknown);
    };
    match arguments {
        [phase]
            if function == BuiltinFunction::Sin.id() || function == BuiltinFunction::Cos.id() =>
        {
            if super::outcome::is_real(ctx, *phase)? && super::exp_log(ctx, *phase)? {
                return Ok(Bound::Oscillatory);
            }
        }
        [base, exponent]
            if function == BuiltinFunction::Power.id()
                && matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.signum() > 0) =>
        {
            return bounded(ctx, *base, dependence, depth + 1);
        }
        _ if function == BuiltinFunction::Add.id()
            || function == BuiltinFunction::Multiply.id() =>
        {
            let mut result = Bound::Constant;
            for &argument in arguments {
                match bounded(ctx, argument, dependence, depth + 1)? {
                    Bound::Constant => {}
                    Bound::Oscillatory => result = Bound::Oscillatory,
                    Bound::Unknown => return Ok(Bound::Unknown),
                }
            }
            return Ok(result);
        }
        _ => {}
    }
    Ok(Bound::Unknown)
}
