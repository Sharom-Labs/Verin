//! The value `solve` returns, and the sets in its cases.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::build::{self, call, is_call};
use crate::function::{SOLUTION, UNSOLVED};

pub(crate) const FINITE_SET: &str = "FiniteSet";
pub(crate) const UNION: &str = "union";
pub(crate) const IMAGE_SET: &str = "ImageSet";

/// One case: a condition on the parameters and the solution set under it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Case {
    pub(crate) condition: Expr,
    pub(crate) set: Expr,
}

/// The case that holds for every parameter value.
pub(crate) fn always(ctx: &Ctx<'_>, set: Expr) -> Result<Vec<Case>, Error> {
    Ok(vec![Case {
        condition: build::truth(ctx, true)?,
        set,
    }])
}

/// A solution: one unknown's value, or a tuple in the unknowns' order.
pub(crate) fn element(ctx: &Ctx<'_>, values: &[Expr]) -> Result<Expr, Error> {
    match values {
        [value] => Ok(*value),
        _ => build::tuple(ctx, values),
    }
}

/// The values of a solution `element` for `count` unknowns.
pub(crate) fn element_values(
    ctx: &Ctx<'_>,
    element: Expr,
    count: usize,
) -> Result<Vec<Expr>, Error> {
    if count == 1 {
        return Ok(vec![element]);
    }
    match build::builtin_arguments(ctx, element, BuiltinFunction::Tuple)? {
        Some(values) if values.len() == count => Ok(values.to_vec()),
        _ => Err(crate::internal("a solution has the wrong number of values")),
    }
}

pub(crate) fn finite_set(ctx: &Ctx<'_>, elements: &[Expr]) -> Result<Expr, Error> {
    call(ctx, FINITE_SET, elements)
}

pub(crate) fn empty_set(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    finite_set(ctx, &[])
}

pub(crate) fn union(ctx: &Ctx<'_>, sets: &[Expr]) -> Result<Expr, Error> {
    match sets {
        [] => empty_set(ctx),
        [set] => Ok(*set),
        _ => call(ctx, UNION, sets),
    }
}

/// `{element : symbols ∈ their domains}`; without symbols, `{element}`.
pub(crate) fn image_set(ctx: &Ctx<'_>, element: Expr, symbols: &[Expr]) -> Result<Expr, Error> {
    image_set_where(ctx, element, symbols, None)
}

pub(crate) fn image_set_where(
    ctx: &Ctx<'_>,
    element: Expr,
    symbols: &[Expr],
    restriction: Option<Expr>,
) -> Result<Expr, Error> {
    if symbols.is_empty() {
        return finite_set(ctx, &[element]);
    }
    let mut arguments = vec![element];
    arguments.extend_from_slice(symbols);
    arguments.extend(restriction);
    call(ctx, IMAGE_SET, &arguments)
}

/// The parts of a set: a union's sets, or the set itself.
pub(crate) fn union_parts(ctx: &Ctx<'_>, set: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(set)? {
        NodeView::Call { arguments, .. } if is_call(ctx, set, UNION)? => arguments.to_vec(),
        _ => vec![set],
    })
}

/// The members of a finite set, or `None` for any other set.
pub(crate) fn finite_members(ctx: &Ctx<'_>, set: Expr) -> Result<Option<Vec<Expr>>, Error> {
    Ok(match ctx.view(set)? {
        NodeView::Call { arguments, .. } if is_call(ctx, set, FINITE_SET)? => {
            Some(arguments.to_vec())
        }
        _ => None,
    })
}

/// An image set's element and symbols, with its restriction separately.
pub(crate) type ImageParts<'w> = (&'w [Expr], Option<Expr>);

pub(crate) fn image_parts<'w>(ctx: &Ctx<'w>, set: Expr) -> Result<Option<ImageParts<'w>>, Error> {
    let NodeView::Call { arguments, .. } = ctx.view(set)? else {
        return Ok(None);
    };
    if !is_call(ctx, set, IMAGE_SET)? {
        return Ok(None);
    }
    if let Some((&last, symbols)) = arguments.split_last()
        && !matches!(ctx.view(last)?, NodeView::Symbol(_))
    {
        return Ok(Some((symbols, Some(last))));
    }
    Ok(Some((arguments, None)))
}

pub(crate) fn is_unsolved(ctx: &Ctx<'_>, set: Expr) -> Result<bool, Error> {
    is_call(ctx, set, UNSOLVED)
}

/// `solution(equations, unknowns, cases)`.
pub(crate) fn solution(
    ctx: &Ctx<'_>,
    equations: &[Expr],
    unknowns: &[Expr],
    cases: &[Case],
) -> Result<Expr, Error> {
    let equations = build::tuple(ctx, equations)?;
    let unknowns = build::tuple(ctx, unknowns)?;
    let cases = cases_value(ctx, cases)?;
    call(ctx, SOLUTION, &[equations, unknowns, cases])
}

/// The cases as one value: the set alone when one case holds everywhere,
/// otherwise a piecewise value of sets.
pub(crate) fn cases_value(ctx: &Ctx<'_>, cases: &[Case]) -> Result<Expr, Error> {
    if let [case] = cases
        && build::is_builtin(ctx, case.condition, BuiltinFunction::True)?
    {
        return Ok(case.set);
    }
    if cases.is_empty() {
        return Err(crate::internal("a solution needs at least one case"));
    }
    let mut arguments = Vec::with_capacity(2 * cases.len());
    for case in cases {
        arguments.push(case.set);
        arguments.push(case.condition);
    }
    ctx.construct_builtin(BuiltinFunction::Piecewise, &arguments)
}

/// The parts of a solution value: its equations, unknowns, and cases.
pub(crate) struct Parts {
    pub(crate) equations: Vec<Expr>,
    pub(crate) unknowns: Vec<Expr>,
    pub(crate) cases: Vec<Case>,
    pub(crate) guards: Vec<Expr>,
}

pub(crate) fn parts(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Parts>, Error> {
    let (value, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    };
    let NodeView::Call { arguments, .. } = ctx.view(value)? else {
        return Ok(None);
    };
    if !is_call(ctx, value, SOLUTION)? {
        return Ok(None);
    }
    let [equations, unknowns, cases] = *arguments else {
        return Ok(None);
    };
    let items = |e: Expr| -> Result<Vec<Expr>, Error> {
        Ok(build::builtin_arguments(ctx, e, BuiltinFunction::Tuple)?
            .map(<[Expr]>::to_vec)
            .unwrap_or_default())
    };
    Ok(Some(Parts {
        equations: items(equations)?,
        unknowns: items(unknowns)?,
        cases: read_cases(ctx, cases)?,
        guards,
    }))
}

fn read_cases(ctx: &Ctx<'_>, cases: Expr) -> Result<Vec<Case>, Error> {
    match build::builtin_arguments(ctx, cases, BuiltinFunction::Piecewise)? {
        Some(arguments) => Ok(arguments
            .chunks(2)
            .filter_map(|pair| match pair {
                [set, condition] => Some(Case {
                    condition: *condition,
                    set: *set,
                }),
                _ => None,
            })
            .collect()),
        None => always(ctx, cases),
    }
}
