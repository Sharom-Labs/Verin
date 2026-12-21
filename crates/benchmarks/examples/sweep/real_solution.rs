//! Code-form predicates for finite tuples, real intervals and supported
//! conditional solution sets. The predicates retain the sets' domains.

use verin::{
    BuiltinFunction as F, Ctx, Error, Expr, NodeView, SolutionCasesOptions, SolutionSetOptions,
    SolvingOperations,
};

fn call_is(ctx: &Ctx<'_>, e: Expr, function: F) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Call { function: id, .. } if id == function.id()))
}

fn combine(ctx: &Ctx<'_>, op: F, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] if op == F::Or => ctx.construct_builtin(F::False, &[]),
        [] if op == F::And => ctx.construct_builtin(F::True, &[]),
        &[only] => Ok(only),
        _ => ctx.construct_builtin(op, terms),
    }
}

pub(super) fn predicate(ctx: &Ctx<'_>, solution: Expr, x: Expr) -> Result<Option<Expr>, Error> {
    if matches!(ctx.view(solution)?, NodeView::Guarded { .. }) {
        return Ok(None);
    }
    let set = ctx.force(ctx.solution_set(solution, SolutionSetOptions::default())?)?;
    set_predicate(ctx, set, &[x], true)
}

fn set_predicate(
    ctx: &Ctx<'_>,
    set: Expr,
    variables: &[Expr],
    assume_real: bool,
) -> Result<Option<Expr>, Error> {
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
        let mut parts = Vec::with_capacity(arguments.len());
        for &point in arguments {
            let Some(test) = tuple_predicate(ctx, point, variables)? else {
                return Ok(None);
            };
            parts.push(test);
        }
        return combine(ctx, F::Or, &parts).map(Some);
    }
    if named("union") {
        let mut parts = Vec::with_capacity(arguments.len());
        for &part in arguments {
            let Some(test) = set_predicate(ctx, part, variables, assume_real)? else {
                return Ok(None);
            };
            parts.push(test);
        }
        return combine(ctx, F::Or, &parts).map(Some);
    }
    let &[x] = variables else {
        return Ok(None);
    };
    let &[body, parameter] = arguments else {
        return Ok(None);
    };
    if !named("ImageSet") || body != parameter {
        return Ok(None);
    }
    let NodeView::Symbol(parameter) = ctx.view(parameter)? else {
        return Ok(None);
    };
    let domain = match ctx.symbol_definition(parameter)?.domain {
        Some(domain) => domain,
        None if !assume_real => return Ok(Some(ctx.construct_builtin(F::True, &[])?)),
        None => return Ok(None),
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(domain)?
    else {
        return Ok(None);
    };
    if assume_real && ctx.registry().function("Reals") == Some(function) && arguments.is_empty() {
        return Ok(Some(ctx.construct_builtin(F::True, &[])?));
    }
    if !assume_real
        && ["Reals", "Complexes", "Integers"]
            .iter()
            .any(|name| ctx.registry().function(name) == Some(function))
        && arguments.is_empty()
    {
        return Ok(Some(ctx.construct_builtin(F::Element, &[x, domain])?));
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
    combine(ctx, F::And, &parts).map(Some)
}

fn tuple_predicate(ctx: &Ctx<'_>, point: Expr, variables: &[Expr]) -> Result<Option<Expr>, Error> {
    if let [x] = variables {
        return Ok(Some(ctx.construct_builtin(F::Equal, &[*x, point])?));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(point)?
    else {
        return Ok(None);
    };
    if function != F::Tuple.id() || arguments.len() != variables.len() {
        return Ok(None);
    }
    let tests = variables
        .iter()
        .zip(arguments)
        .map(|(&x, &value)| ctx.construct_builtin(F::Equal, &[x, value]))
        .collect::<Result<Vec<_>, _>>()?;
    combine(ctx, F::And, &tests).map(Some)
}

/// Export a relation and its case coverage separately. The caller must check
/// that the cases cover the comparison domain, not treat a gap as no roots.
pub(super) fn case_predicate(
    ctx: &Ctx<'_>,
    solution: Expr,
    variables: &[Expr],
) -> Result<Option<(Expr, Expr)>, Error> {
    if matches!(ctx.view(solution)?, NodeView::Guarded { .. }) {
        return Ok(None);
    }
    let cases = ctx.solution_cases(solution, SolutionCasesOptions::default())?;
    if cases.len() <= 1 {
        return Ok(None);
    }
    let mut tests = Vec::with_capacity(cases.len());
    let mut conditions = Vec::with_capacity(cases.len());
    let mut excluded = Vec::with_capacity(cases.len());
    for case in cases {
        let [condition, branch] = case.as_slice() else {
            return Ok(None);
        };
        let set = ctx.force(ctx.solution_set(*branch, SolutionSetOptions::default())?)?;
        let Some(membership) = set_predicate(ctx, set, variables, false)? else {
            return Ok(None);
        };
        // Piecewise selects the first true case even when its set is empty.
        if !call_is(ctx, membership, F::False)? {
            let mut terms = excluded.clone();
            terms.extend([*condition, membership]);
            tests.push(combine(ctx, F::And, &terms)?);
        }
        conditions.push(*condition);
        excluded.push(ctx.construct_builtin(F::Not, &[*condition])?);
    }
    Ok(Some((
        combine(ctx, F::Or, &tests)?,
        combine(ctx, F::Or, &conditions)?,
    )))
}
