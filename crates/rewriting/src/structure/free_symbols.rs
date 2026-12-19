//! The symbols an expression depends on.

use verin_kernel::{Ctx, Error, Expr, IdSet, NodeView};

use super::Heads;

/// The symbols occurring free in `e`, in canonical order: every symbol
/// reachable from it (heads of applications such as `f` in `f(t)`, guard
/// conditions, lambda bodies, and rule patterns included), except those a
/// `for_all` or `exists` binds inside its body. Pending values are forced.
/// Each distinct node is visited once.
pub fn free_symbols(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let heads = Heads::of(ctx)?;
    let mut found = IdSet::default();
    collect(ctx, heads, e, &mut found)?;
    let mut symbols: Vec<Expr> = found.into_iter().collect();
    symbols.sort_by(|&a, &b| ctx.compare(a, b));
    Ok(symbols)
}

/// Adds the free symbols of `root` to `found`.
pub(crate) fn collect(
    ctx: &Ctx<'_>,
    heads: Heads,
    root: Expr,
    found: &mut IdSet<Expr>,
) -> Result<(), Error> {
    let mut seen = IdSet::default();
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len() % 1024 == 0 {
            ctx.check()?;
        }
        if let Some((value, _)) = crate::binder::names(ctx, e)? {
            stack.push(value);
            continue;
        }
        match ctx.view(e)? {
            NodeView::Symbol(_) => {
                found.insert(e);
            }
            NodeView::Call {
                function,
                arguments,
            } if heads.is_binder(function) => binder(ctx, heads, arguments, found)?,
            NodeView::Call { arguments, .. } => stack.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                stack.push(value);
                stack.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                stack.push(body)
            }
            NodeView::Pending(_) => stack.push(ctx.force(e)?),
            NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Function(_)
            | NodeView::Slot(_) => {}
        }
    }
    Ok(())
}

/// `for_all(x, y, body)`: the free symbols of the body other than `x` and
/// `y`. Bound positions that are not symbols are read as ordinary parts.
fn binder(
    ctx: &Ctx<'_>,
    heads: Heads,
    arguments: &[Expr],
    found: &mut IdSet<Expr>,
) -> Result<(), Error> {
    let Some((&body, bound)) = arguments.split_last() else {
        return Ok(());
    };
    let mut inner = IdSet::default();
    collect(ctx, heads, body, &mut inner)?;
    for &variable in bound {
        if matches!(ctx.view(variable)?, NodeView::Symbol(_)) {
            inner.remove(&variable);
        } else {
            collect(ctx, heads, variable, found)?;
        }
    }
    found.extend(inner);
    Ok(())
}
