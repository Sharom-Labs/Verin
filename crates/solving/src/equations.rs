//! Reading what to solve: equations (`lhs = rhs`), conjunctions of them,
//! or a bare expression meaning `expression = 0`.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::build::{self, builtin_arguments, is_builtin};

/// The equations as given and as expressions equal to zero, with the
/// guards the input carried.
pub(crate) struct Equations {
    pub(crate) equations: Vec<Expr>,
    pub(crate) forms: Vec<Expr>,
    pub(crate) guards: Vec<Expr>,
}

pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Equations, Error> {
    let mut result = Equations {
        equations: Vec::new(),
        forms: Vec::new(),
        guards: Vec::new(),
    };
    gather(ctx, e, &mut result)?;
    Ok(result)
}

const RELATIONS: [(BuiltinFunction, &str); 6] = [
    (BuiltinFunction::NotEqual, "≠"),
    (BuiltinFunction::Less, "<"),
    (BuiltinFunction::LessOrEqual, "≤"),
    (BuiltinFunction::Greater, ">"),
    (BuiltinFunction::GreaterOrEqual, "≥"),
    (BuiltinFunction::Element, "∈"),
];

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
        result.forms.push(if build::is_zero(ctx, right)? {
            left
        } else {
            build::subtract(ctx, left, right)?
        });
        return Ok(());
    }
    for (relation, sign) in RELATIONS {
        if is_builtin(ctx, e, relation)? {
            return Err(crate::invalid(
                "expression",
                format!(
                    "solve solves equations; a condition with {sign} is not an equation (inequalities are not solved yet)"
                ),
            ));
        }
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
