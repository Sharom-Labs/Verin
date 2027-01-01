//! The operations `sum` and `product`: the evaluation, and the conditions
//! of the terms that its result no longer shows.

use verin_kernel::{BINDER_NAMES, BuiltinFunction as B, Ctx, Error, Expr, NodeView, Truth, Value};
use verin_rewriting::border;

use super::domain::Domain;
use super::{Input, NO_LIMIT, PRODUCT, SUM, SeriesSum, evaluate, input, truth};

/// How a fold was evaluated.
pub(super) enum Found {
    /// By constructing every term, which keeps the conditions of the terms.
    Terms(Expr),
    /// By a formula, or not at all.
    Closed(Expr),
}

/// A fold needs its terms only if it has some: over an empty range it is 0
/// or 1 whatever the terms are. A condition that mentions the index is left
/// to the method, which has to exclude poles in the range.
pub(super) fn operation(
    ctx: &Ctx<'_>,
    args: &[Value],
    product: bool,
    series: Option<SeriesSum>,
) -> Result<Value, Error> {
    border::keeping(ctx, args, |ctx, mut kept| {
        let Input {
            source,
            variables,
            over,
            ..
        } = input(ctx, args)?;
        kept.bind(&variables);
        let value = match evaluate(ctx, args, product, series)? {
            Found::Terms(value) => {
                let reason = "every term was constructed, or there is none";
                return kept.attach_showing(ctx, value, &[source, over], reason);
            }
            Found::Closed(value) => value,
        };
        if states_problem(ctx, value)? {
            let reason = "the head contains the whole problem";
            return kept.attach_showing(ctx, value, &[source, over], reason);
        }
        let Domain::Range(start, end) = Domain::read(ctx, over, variables.len())? else {
            return kept.attach(ctx, value);
        };
        let empty = ctx.construct_builtin(B::Less, &[end, start])?;
        match truth(ctx, empty)? {
            Truth::True => {
                let reason = "an empty range has no term";
                return kept.attach_showing(ctx, value, &[source, over], reason);
            }
            Truth::False => return kept.attach(ctx, value),
            Truth::Unknown | Truth::UnknownWith(_) => {}
        }
        kept.needed_unless(ctx, 0, empty)?;
        // The formula stands beside the value for the empty range.
        let bare = match ctx.view(value)? {
            NodeView::Guarded { value, .. } => value,
            _ => value,
        };
        match ctx.view(bare)? {
            NodeView::Call {
                function,
                arguments: &[_, test, formula, _],
            } if function == B::Piecewise.id() && test == empty => {
                let reason = "the formula is taken unless the range is empty";
                kept.attach_showing(ctx, value, &[formula], reason)
            }
            _ => kept.attach(ctx, value),
        }
    })
}

/// Whether `value` is an unevaluated fold or a proved nonexistence.
fn states_problem(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    let value = match ctx.view(value)? {
        NodeView::Guarded { value, .. } => value,
        _ => value,
    };
    Ok(match ctx.view(value)? {
        NodeView::Call { function, .. } => [SUM, PRODUCT, NO_LIMIT, BINDER_NAMES]
            .iter()
            .any(|name| ctx.registry().function(name) == Some(function)),
        _ => false,
    })
}
