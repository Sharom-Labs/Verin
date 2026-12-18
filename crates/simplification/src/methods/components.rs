//! Contract the principal square root of a conjugate product to its norm.

use verin_kernel::{BuiltinFunction as B, Error, Expr, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, argument_of};

pub(crate) fn simplify(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        arguments: [product, exponent],
        ..
    } = ctx.view(input)?
    else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*product)?
    else {
        return Ok(None);
    };
    if function != B::Multiply.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(None);
    }
    let Some(conjugate) = ctx.registry().function("conjugate") else {
        return Ok(None);
    };
    for (z, w) in [(*a, *b), (*b, *a)] {
        if argument_of(ctx, w, conjugate)? == Some(z) && ctx.facts(z)?.is_finite_scalar() {
            let output = ctx.construct_builtin(B::Magnitude, &[z])?;
            return tools.best(
                input,
                vec![Rewrite::new(output, &["Verin.Rules.simplifyConjugateNorm"])],
            );
        }
    }
    Ok(None)
}
