//! Reading what to solve: equations (`lhs = rhs`), conjunctions of them,
//! or a bare expression meaning `expression = 0`.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::build::{self, builtin_arguments, is_builtin};
use crate::magnitude::Comparison;

/// The equations as given and as expressions equal to zero, with the
/// guards the input carried.
pub(crate) struct Equations {
    pub(crate) equations: Vec<Expr>,
    pub(crate) forms: Vec<Expr>,
    pub(crate) local: Vec<(Expr, Expr)>,
    /// Comparisons tied to the original equality form at this index.
    pub(crate) magnitudes: Vec<(usize, Comparison)>,
    pub(crate) constraints: Vec<Expr>,
    pub(crate) guards: Vec<Expr>,
}

pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Equations, Error> {
    let mut result = Equations {
        equations: Vec::new(),
        forms: Vec::new(),
        guards: Vec::new(),
        constraints: Vec::new(),
        local: vec![],
        magnitudes: vec![],
    };
    gather(ctx, e, &mut result)?;
    Ok(result)
}

pub(crate) fn lower_magnitudes(
    ctx: &Ctx<'_>,
    forms: &mut [Expr],
    magnitudes: &[(usize, Comparison)],
    local: &[(Expr, Expr)],
) -> Result<(), Error> {
    for &(index, comparison) in magnitudes {
        if let Some((left, right)) = comparison.squares(ctx, local)? {
            forms[index] = build::subtract(ctx, left, right)?;
        }
    }
    Ok(())
}

fn gather(ctx: &Ctx<'_>, e: Expr, result: &mut Equations) -> Result<(), Error> {
    let e = ctx.force(e)?;
    if let NodeView::Guarded { value, conditions } = ctx.view(e)? {
        result.guards.extend_from_slice(conditions);
        return gather(ctx, value, result);
    }
    if let Some(parts) = builtin_arguments(ctx, e, BuiltinFunction::And)? {
        for &part in parts {
            gather(ctx, part, result)?;
        }
        return Ok(());
    }
    if is_builtin(ctx, e, BuiltinFunction::True)? {
        return Ok(());
    }
    if is_builtin(ctx, e, BuiltinFunction::False)? {
        result.equations.push(e);
        result.forms.push(build::integer(ctx, 1)?);
        return Ok(());
    }
    if let Some(&[left, right]) = builtin_arguments(ctx, e, BuiltinFunction::Equal)? {
        result.equations.push(e);
        if let Some(comparison) = Comparison::equation(ctx, left, right)? {
            result.magnitudes.push((result.forms.len(), comparison));
        }
        result.forms.push(if build::is_zero(ctx, right)? {
            left
        } else {
            build::subtract(ctx, left, right)?
        });
        return Ok(());
    }
    if let NodeView::Call { function, .. } = ctx.view(e)?
        && [
            BuiltinFunction::NotEqual,
            BuiltinFunction::Less,
            BuiltinFunction::LessOrEqual,
            BuiltinFunction::Greater,
            BuiltinFunction::GreaterOrEqual,
            BuiltinFunction::Element,
        ]
        .iter()
        .any(|b| b.id() == function)
    {
        result.equations.push(e);
        result.constraints.push(e);
        return Ok(());
    }
    if matches!(ctx.view(e)?, NodeView::Call { function, .. }
        if [BuiltinFunction::Or, BuiltinFunction::Not, BuiltinFunction::Implies,
            BuiltinFunction::ForAll, BuiltinFunction::Exists]
            .iter().any(|b| b.id() == function))
    {
        return Err(crate::invalid(
            "expression",
            "solve takes an equation, a conjunction of equations (∧), or an expression meaning expression = 0",
        ));
    }
    let zero = build::integer(ctx, 0)?;
    result.equations.push(build::equal(ctx, e, zero)?);
    result.forms.push(e);
    Ok(())
}
