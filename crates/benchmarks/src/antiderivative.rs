//! Reference comparison for indefinite integrals. This is a benchmark
//! check, not a certificate or an additional engine proof rule.

use verin::*;

/// Check the derivative on the branch stated by the primitive and integrand.
/// A constant difference between two primitives does not matter. An
/// inconclusive independent check is not itself a wrong result, but a
/// refutation cannot be overridden by the symbolic comparison.
pub fn agrees(ctx: &Ctx<'_>, f: Expr, x: Expr, primitive: Expr) -> Result<bool, Error> {
    if !ctx.is_complete(primitive, IsCompleteOptions::default())? {
        return Ok(false);
    }
    let operation = ctx.operation("integrate").expect("registered operation");
    let check = ctx.registry().checkers(operation)[0];
    let evidence = match check(
        ctx,
        &[Value::Expr(f), Value::Expr(x)],
        &Value::Expr(primitive),
    ) {
        Ok(evidence) => evidence,
        Err(error) if matches!(error.kind, ErrorKind::ClaimRefuted { .. }) => return Ok(false),
        Err(error) => return Err(error),
    };
    match evidence {
        EvidenceLevel::Failed => Ok(false),
        EvidenceLevel::LeanCertified | EvidenceLevel::VerinProved => Ok(true),
        EvidenceLevel::NumericallyChecked
        | EvidenceLevel::Inconclusive
        | EvidenceLevel::Unsupported => by_differentiation(ctx, f, x, primitive),
    }
}

fn split<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<(Expr, &'w [Expr]), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[]),
    })
}

fn by_differentiation(ctx: &Ctx<'_>, f: Expr, x: Expr, primitive: Expr) -> Result<bool, Error> {
    // Keep the guards on the original expressions. An algebraic cancellation
    // must not silently introduce a new assumption on the variable.
    let (f, f_guards) = split(ctx, f)?;
    let (_, primitive_guards) = split(ctx, primitive)?;
    let stated = [f_guards, primitive_guards].concat();
    let derivative = ctx.force(ctx.derivative(primitive, x, Default::default())?)?;
    let (derivative, derivative_guards) = split(ctx, derivative)?;
    if !covered(ctx, derivative_guards, &stated)? {
        return Ok(false);
    }
    let negative = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, f)?;
    let delta = ctx.add(derivative, negative)?;
    let zero = |e| Ok::<_, Error>(matches!(ctx.view(e)?, NodeView::Integer(n) if n.is_zero()));
    let (delta, guards) = split(ctx, delta)?;
    if !covered(ctx, guards, &stated)? {
        return Ok(false);
    }
    if zero(delta)? {
        return Ok(true);
    }
    let expanded = ctx.force(ctx.expand(delta, Default::default())?)?;
    let (expanded, guards) = split(ctx, expanded)?;
    if !covered(ctx, guards, &stated)? {
        return Ok(false);
    }
    if zero(expanded)? {
        return Ok(true);
    }
    let cancelled = ctx.force(ctx.cancel(expanded, Default::default())?)?;
    let (cancelled, guards) = split(ctx, cancelled)?;
    Ok(zero(cancelled)? && covered(ctx, guards, &stated)?)
}

fn covered(ctx: &Ctx<'_>, needed: &[Expr], stated: &[Expr]) -> Result<bool, Error> {
    for &guard in needed {
        if stated.contains(&guard) {
            continue;
        }
        // `log(u)` uses the slit plane; in particular its argument is not
        // zero. Rational normalization can restate that weaker obligation.
        if let Some(u) = nonzero_argument(ctx, guard)? {
            let mut implied = false;
            for &given in stated {
                if excludes_cut(ctx, given, u)? {
                    implied = true;
                    break;
                }
            }
            if implied {
                continue;
            }
        }
        if ctx.always(guard, Default::default())? != Truth::True {
            return Ok(false);
        }
    }
    Ok(true)
}

fn nonzero_argument(ctx: &Ctx<'_>, condition: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(condition)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::NotEqual.id() {
        return Ok(None);
    }
    for (zero, argument) in [(*a, *b), (*b, *a)] {
        if matches!(ctx.view(zero)?, NodeView::Integer(n) if n.is_zero()) {
            return Ok(Some(argument));
        }
    }
    Ok(None)
}

fn excludes_cut(ctx: &Ctx<'_>, condition: Expr, u: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [member],
    } = ctx.view(condition)?
    else {
        return Ok(false);
    };
    if function != BuiltinFunction::Not.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [argument, set],
    } = ctx.view(*member)?
    else {
        return Ok(false);
    };
    Ok(function == BuiltinFunction::Element.id()
        && *argument == u
        && matches!(
            ctx.view(*set)?,
            NodeView::Call { function, arguments: [] }
                if Some(function) == ctx.registry().function("NonpositiveReals")
        ))
}
