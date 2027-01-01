//! Rules: `Rule(pattern, becomes=..., where=...)` as a pure expression.

mod canonical;
mod equation;

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdHasher, IdMap, NodeView};

pub use equation::as_equation;

use crate::functions::Functions;
use crate::substitute::{placeholders, replace_placeholders};
use crate::variable::{self, Placeholder};

/// Builds the rule "`pattern` becomes `becomes` where `condition` holds".
///
/// Placeholders are bound by the rule: the result is the same node for any
/// renaming of them. Inside one rule a name ties all its occurrences
/// together; two different placeholders with one name raise, and so does a
/// placeholder in `becomes` or `condition` that the pattern does not bind.
pub fn rule(
    ctx: &Ctx<'_>,
    pattern: Expr,
    becomes: Expr,
    condition: Option<Expr>,
) -> Result<Expr, Error> {
    let functions = Functions::of(ctx)?;
    let condition = match condition {
        Some(condition) => condition,
        None => ctx.construct_builtin(BuiltinFunction::True, &[])?,
    };
    for (name, side) in [
        ("pattern", pattern),
        ("becomes", becomes),
        ("where", condition),
    ] {
        validate_sequences(ctx, functions, name, side)?;
    }
    let bound = collect(ctx, functions, pattern, &mut IdMap::default())?;
    let mut others = bound.clone();
    for side in [becomes, condition] {
        collect(ctx, functions, side, &mut others)?;
    }
    if let Some(extra) = others.values().find(|p| !bound.contains_key(&p.name)) {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "becomes".into(),
            },
            format!(
                "placeholder '{}' is used in becomes= or where= but not in the pattern, so nothing binds it",
                variable::display_name(ctx, extra)
            ),
        ));
    }
    let mut numbering = canonical::Numbering::new(ctx, functions)?;
    let mut best: Option<Expr> = None;
    for order in numbering.candidates(pattern)? {
        ctx.check()?;
        let candidate = build(
            ctx,
            functions,
            &bound,
            &order,
            [pattern, becomes, condition],
        )?;
        if best.is_none_or(|best| ctx.compare(candidate, best).is_lt()) {
            best = Some(candidate);
        }
    }
    best.ok_or_else(|| Error::new(ErrorKind::Internal, "a rule had no numbering"))
}

fn validate_sequences(
    ctx: &Ctx<'_>,
    functions: Functions,
    side: &str,
    root: Expr,
) -> Result<(), Error> {
    use verin_kernel::{FactBits, IdSet};
    let mut seen = IdSet::default();
    let mut pending = vec![(root, false)];
    while let Some((e, is_argument)) = pending.pop() {
        if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE)
            || !seen.insert((e, is_argument))
        {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Call { function, .. } if function == functions.sequence_pattern_variable => {
                if !is_argument || variable::read(ctx, functions, e).is_none() {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: side.into(),
                        },
                        "a sequence pattern variable belongs in an argument list, such as f(x, tail)",
                    ));
                }
            }
            NodeView::Call { arguments, .. } => {
                pending.extend(arguments.iter().map(|&e| (e, true)))
            }
            NodeView::Apply { head, arguments } => {
                pending.push((head, false));
                pending.extend(arguments.iter().map(|&e| (e, true)));
            }
            NodeView::Guarded { value, conditions } => {
                pending.push((value, false));
                pending.extend(conditions.iter().map(|&e| (e, false)));
            }
            NodeView::Lambda { body, .. } => pending.push((body, false)),
            _ => {}
        }
    }
    Ok(())
}

/// The free placeholders of `e`, by name, checking that each name has one
/// set of constraints.
fn collect(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
    found: &mut IdMap<Expr, Placeholder>,
) -> Result<IdMap<Expr, Placeholder>, Error> {
    for node in placeholders(ctx, functions, e)? {
        let Some(placeholder) = variable::read(ctx, functions, node) else {
            continue;
        };
        if placeholder.slot(ctx).is_some() {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "pattern".into(),
                },
                "this placeholder is bound by another rule; build the pattern from free placeholders",
            ));
        }
        match found.get(&placeholder.name) {
            Some(existing) if *existing != placeholder => {
                return Err(Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "pattern".into(),
                    },
                    format!(
                        "two different placeholders are named '{}' in one rule; give them different names",
                        variable::display_name(ctx, &placeholder)
                    ),
                ));
            }
            _ => {
                found.insert(placeholder.name, placeholder);
            }
        }
    }
    Ok(found.clone())
}

fn build(
    ctx: &Ctx<'_>,
    functions: Functions,
    bound: &IdMap<Expr, Placeholder>,
    order: &[Expr],
    sides: [Expr; 3],
) -> Result<Expr, Error> {
    let mut renamed = IdMap::with_capacity_and_hasher(order.len(), IdHasher);
    for (index, name) in order.iter().enumerate() {
        let placeholder = bound[name];
        let slot = ctx.slot(index as u32)?;
        renamed.insert(placeholder.name, placeholder.renamed(ctx, functions, slot)?);
    }
    let mut parts = [sides[0]; 3];
    for (part, side) in parts.iter_mut().zip(sides) {
        *part = replace_placeholders(ctx, functions, side, &mut |p, _| {
            Ok(variable::read(ctx, functions, p).and_then(|p| renamed.get(&p.name).copied()))
        })?;
    }
    let body = ctx.construct_builtin(BuiltinFunction::Tuple, &parts)?;
    let lambda = ctx.lambda(order.len() as u32, body)?;
    ctx.construct(functions.rule, &[lambda])
}

/// A rule's parts, with placeholders as `pattern_variable(slot, ...)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RuleParts {
    pub(crate) arity: u32,
    pub(crate) pattern: Expr,
    pub(crate) becomes: Expr,
    pub(crate) condition: Expr,
}

pub(crate) fn parts(ctx: &Ctx<'_>, functions: Functions, rule: Expr) -> Result<RuleParts, Error> {
    let not_a_rule = || {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: "rule".into(),
            },
            "expected a rule, such as Rule(log(a * b), becomes=log(a) + log(b))",
        )
    };
    let NodeView::Call {
        function,
        arguments: &[lambda],
    } = ctx.view(rule)?
    else {
        return Err(not_a_rule());
    };
    if function != functions.rule {
        return Err(not_a_rule());
    }
    let NodeView::Lambda { arity, body } = ctx.view(lambda)? else {
        return Err(not_a_rule());
    };
    // The conditions of any side are around the three: where one fails, the
    // rule says nothing, so they go to the replacement.
    let (body, guards) = match ctx.view(body)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (body, &[][..]),
    };
    let NodeView::Call {
        function,
        arguments: &[pattern, becomes, condition],
    } = ctx.view(body)?
    else {
        return Err(not_a_rule());
    };
    if function != BuiltinFunction::Tuple.id() {
        return Err(not_a_rule());
    }
    Ok(RuleParts {
        arity,
        pattern,
        becomes: ctx.guarded(becomes, guards)?,
        condition,
    })
}

/// Whether `e` is a rule.
pub fn is_rule(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let functions = Functions::of(ctx)?;
    Ok(matches!(ctx.view(e)?, NodeView::Call { function, .. } if function == functions.rule))
}
