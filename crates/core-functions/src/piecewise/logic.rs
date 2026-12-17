//! Conjunction and disjunction of two conditions, with the constants and
//! repeats removed and nested connectives flattened, so spliced and merged
//! branches stay small.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

/// Whether `e` is the nullary built-in `constant` (`True` or `False`).
pub fn is_constant(ctx: &Ctx<'_>, e: Expr, constant: BuiltinFunction) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Call { function, arguments } if function == constant.id() && arguments.is_empty()
    ))
}

/// `left ∧ right`.
pub fn conjunction(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    connective(
        ctx,
        BuiltinFunction::And,
        BuiltinFunction::True,
        BuiltinFunction::False,
        left,
        right,
    )
}

/// `left ∨ right`.
pub fn disjunction(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    connective(
        ctx,
        BuiltinFunction::Or,
        BuiltinFunction::False,
        BuiltinFunction::True,
        left,
        right,
    )
}

/// `left ⊙ right` for a connective with this identity and absorbing
/// constant: in order, without repeats.
fn connective(
    ctx: &Ctx<'_>,
    function: BuiltinFunction,
    identity: BuiltinFunction,
    absorbing: BuiltinFunction,
    left: Expr,
    right: Expr,
) -> Result<Expr, Error> {
    let mut parts = Vec::new();
    for side in [left, right] {
        if is_constant(ctx, side, absorbing)? {
            return Ok(side);
        }
        if is_constant(ctx, side, identity)? {
            continue;
        }
        match ctx.view(side)? {
            NodeView::Call {
                function: inner,
                arguments,
            } if inner == function.id() => {
                for &argument in arguments {
                    if !parts.contains(&argument) {
                        parts.push(argument);
                    }
                }
            }
            _ => {
                if !parts.contains(&side) {
                    parts.push(side);
                }
            }
        }
    }
    match parts.as_slice() {
        [] => ctx.construct_builtin(identity, &[]),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(function, &parts),
    }
}
