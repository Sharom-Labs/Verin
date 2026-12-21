//! Code-form predicates for finite tuples, real intervals and supported
//! conditional solution sets. The predicates retain the sets' domains.

use verin::{
    BuiltinFunction as F, Ctx, Error, Expr, NodeView, RewritingOperations, SolutionCasesOptions,
    SolutionSetOptions, SolvingOperations,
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
    if named("ImageSet") {
        return graph_predicate(ctx, arguments, variables, assume_real);
    }
    Ok(None)
}

/// An image is a graph when every parameter occurs unchanged in a result
/// coordinate. Those coordinates uniquely recover the parameters; the
/// other coordinates, parameter domains and any restriction all remain tests.
fn graph_predicate(
    ctx: &Ctx<'_>,
    arguments: &[Expr],
    variables: &[Expr],
    assume_real: bool,
) -> Result<Option<Expr>, Error> {
    let Some((&body, mut parameters)) = arguments.split_first() else {
        return Ok(None);
    };
    let restriction = match parameters.split_last() {
        Some((&last, rest)) if !matches!(ctx.view(last)?, NodeView::Symbol(_)) => {
            parameters = rest;
            Some(last)
        }
        _ => None,
    };
    if parameters.is_empty() {
        return Ok(None);
    }
    let Some(coordinates) = coordinates(ctx, body, variables.len())? else {
        return Ok(None);
    };
    let mut replacements = Vec::with_capacity(parameters.len());
    let mut domains = Vec::with_capacity(parameters.len());
    for &parameter in parameters {
        let NodeView::Symbol(id) = ctx.view(parameter)? else {
            return Ok(None);
        };
        let Some(index) = coordinates.iter().position(|&part| part == parameter) else {
            return Ok(None);
        };
        replacements.push((parameter, variables[index]));
        domains.push(ctx.symbol_definition(id)?.domain);
    }
    // Refuse any free unknown that is not a parameter of this image.
    // Otherwise replacing parameters by the result coordinates could
    // inadvertently identify two independent quantities.
    for e in coordinates
        .iter()
        .copied()
        .chain(domains.iter().flatten().copied())
        .chain(restriction)
    {
        if ctx
            .free_symbols(e, Default::default())?
            .iter()
            .any(|s| variables.contains(s) && !parameters.contains(s))
        {
            return Ok(None);
        }
    }
    let replace = |e| ctx.substitute(e, &replacements, Default::default());
    let mut parts = Vec::new();
    for (&part, &variable) in coordinates.iter().zip(variables) {
        let value = replace(part)?;
        if value != variable {
            parts.push(ctx.construct_builtin(F::Equal, &[variable, value])?);
        }
    }
    for (&(_, x), domain) in replacements.iter().zip(domains) {
        let Some(domain) = domain else {
            if assume_real {
                return Ok(None);
            }
            continue;
        };
        let Some(test) = domain_predicate(ctx, x, replace(domain)?, assume_real)? else {
            return Ok(None);
        };
        parts.push(test);
    }
    if let Some(test) = restriction {
        parts.push(replace(test)?);
    }
    combine(ctx, F::And, &parts).map(Some)
}

fn domain_predicate(
    ctx: &Ctx<'_>,
    x: Expr,
    domain: Expr,
    assume_real: bool,
) -> Result<Option<Expr>, Error> {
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
    if !assume_real {
        let Some(reals) = ctx.registry().function("Reals") else {
            return Ok(None);
        };
        let reals = ctx.construct(reals, &[])?;
        parts.push(ctx.construct_builtin(F::Element, &[x, reals])?);
    }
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

fn coordinates(ctx: &Ctx<'_>, point: Expr, arity: usize) -> Result<Option<Vec<Expr>>, Error> {
    if arity == 1 {
        return Ok(Some(vec![point]));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(point)?
    else {
        return Ok(None);
    };
    if function != F::Tuple.id() || arguments.len() != arity {
        return Ok(None);
    }
    Ok(Some(arguments.to_vec()))
}

fn tuple_predicate(ctx: &Ctx<'_>, point: Expr, variables: &[Expr]) -> Result<Option<Expr>, Error> {
    let Some(values) = coordinates(ctx, point, variables.len())? else {
        return Ok(None);
    };
    let tests = variables
        .iter()
        .zip(&values)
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
    let mut tests = Vec::with_capacity(cases.len());
    let mut conditions = Vec::with_capacity(cases.len());
    let mut excluded = Vec::with_capacity(cases.len());
    for case in &cases {
        let [condition, branch] = case.as_slice() else {
            return Ok(None);
        };
        let set = ctx.force(ctx.solution_set(*branch, SolutionSetOptions::default())?)?;
        // Keep using the finite point-set path for ordinary single-case
        // answers. The relation path adds graph and conditional coverage.
        if cases.len() == 1
            && matches!(ctx.view(set)?, NodeView::Call { function, .. }
                if ctx.registry().function("FiniteSet") == Some(function))
        {
            return Ok(None);
        }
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
