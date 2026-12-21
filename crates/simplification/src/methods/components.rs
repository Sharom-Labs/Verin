//! Contractions involving magnitude and the complex components.

use verin_kernel::{BuiltinFunction as B, Error, Expr, FunctionId, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, argument_of, arguments_of, product, sum};

pub(crate) fn simplify(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    if let Some(factors) = arguments_of(ctx, input, B::Multiply.id())? {
        return sign_product(tools, input, factors);
    }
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

/// Isolate just the summand with a matching sign. Expanding a whole
/// product would duplicate every remaining factor and obscure the contraction.
fn sign_product(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    factors: &[Expr],
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let mut candidates = Vec::new();
    let mut sign = None;
    for (i, &magnitude) in factors.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let Some(z) = argument_of(ctx, magnitude, B::Magnitude.id())? else {
            continue;
        };
        let Some(sign) = *sign.get_or_insert_with(|| ctx.registry().function("sign")) else {
            break;
        };
        if !ctx.facts(z)?.is_finite_scalar() {
            continue;
        }
        for (j, &other) in factors.iter().enumerate() {
            super::checkpoint(ctx, j)?;
            if i == j {
                continue;
            }
            let (value, theorem) = if argument_of(ctx, other, sign)? == Some(z) {
                (z, "Verin.Rules.absTimesSign")
            } else if let Some(v) = sign_sum(tools, magnitude, other, sign, z)? {
                (v, "Verin.Rules.absTimesSignSum")
            } else {
                continue;
            };
            let mut out = Vec::with_capacity(factors.len() - 1);
            out.extend(
                factors
                    .iter()
                    .enumerate()
                    .filter_map(|(k, &factor)| (k != i && k != j).then_some(factor)),
            );
            out.push(value);
            candidates.push(Rewrite::new(product(ctx, &out)?, &[theorem]));
        }
    }
    tools.best(input, candidates)
}

fn sign_sum(
    tools: &Tools<'_, '_>,
    magnitude: Expr,
    other: Expr,
    sign: FunctionId,
    z: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    let Some(terms) = arguments_of(ctx, other, B::Add.id())? else {
        return Ok(None);
    };
    for (i, &term) in terms.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        if argument_of(ctx, term, sign)? == Some(z) {
            let rest: Vec<_> = terms
                .iter()
                .enumerate()
                .filter_map(|(k, &t)| (k != i).then_some(t))
                .collect();
            let rest = sum(ctx, &rest)?;
            if !ctx.may_be_infinite(rest)? {
                return Ok(Some(ctx.add(z, ctx.multiply(magnitude, rest)?)?));
            }
        }
    }
    Ok(None)
}
