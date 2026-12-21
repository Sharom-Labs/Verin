//! Code-form predicates for one real unknown's explicit point/interval sets.
//! Unlike printing an ImageSet alone, this keeps its parameter's domain.

use verin::{
    BuiltinFunction as F, Ctx, Error, Expr, NodeView, SolutionSetOptions, SolvingOperations,
};

fn call_is(ctx: &Ctx<'_>, e: Expr, function: F) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Call { function: id, .. } if id == function.id()))
}

fn combine(ctx: &Ctx<'_>, op: F, terms: &[Expr]) -> Result<Option<Expr>, Error> {
    let value = match terms {
        &[only] => only,
        _ => ctx.construct_builtin(op, terms)?,
    };
    Ok(Some(value))
}

pub(super) fn predicate(ctx: &Ctx<'_>, solution: Expr, x: Expr) -> Result<Option<Expr>, Error> {
    if matches!(ctx.view(solution)?, NodeView::Guarded { .. }) {
        return Ok(None);
    }
    let set = ctx.force(ctx.solution_set(solution, SolutionSetOptions::default())?)?;
    set_predicate(ctx, set, x)
}

fn set_predicate(ctx: &Ctx<'_>, set: Expr, x: Expr) -> Result<Option<Expr>, Error> {
    ctx.check()?;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
    else {
        return Ok(None);
    };
    let named = |name| ctx.registry().function(name) == Some(function);
    if named("FiniteSet") {
        let parts = arguments
            .iter()
            .map(|&point| ctx.construct_builtin(F::Equal, &[x, point]))
            .collect::<Result<Vec<_>, _>>()?;
        return combine(ctx, F::Or, &parts);
    }
    if named("union") {
        let mut parts = Vec::with_capacity(arguments.len());
        for &part in arguments {
            let Some(test) = set_predicate(ctx, part, x)? else {
                return Ok(None);
            };
            parts.push(test);
        }
        return combine(ctx, F::Or, &parts);
    }
    let &[body, parameter] = arguments else {
        return Ok(None);
    };
    if !named("ImageSet") || body != parameter {
        return Ok(None);
    }
    let NodeView::Symbol(parameter) = ctx.view(parameter)? else {
        return Ok(None);
    };
    let Some(domain) = ctx.symbol_definition(parameter)?.domain else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(domain)?
    else {
        return Ok(None);
    };
    if ctx.registry().function("Reals") == Some(function) && arguments.is_empty() {
        return Ok(Some(ctx.construct_builtin(F::True, &[])?));
    }
    let &[left, right, open_left, open_right] = arguments else {
        return Ok(None);
    };
    if ctx.registry().function("Interval") != Some(function) {
        return Ok(None);
    }
    let mut parts = Vec::new();
    for (a, b, endpoint, unbounded, open) in [
        (left, x, left, F::NegativeInfinity, open_left),
        (x, right, right, F::Infinity, open_right),
    ] {
        if call_is(ctx, endpoint, unbounded)? {
            continue;
        }
        let relation = if call_is(ctx, open, F::True)? {
            F::Less
        } else if call_is(ctx, open, F::False)? {
            F::LessOrEqual
        } else {
            return Ok(None);
        };
        parts.push(ctx.construct_builtin(relation, &[a, b])?);
    }
    combine(ctx, F::And, &parts)
}
