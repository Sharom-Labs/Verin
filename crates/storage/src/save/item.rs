//! What a save file holds under each name.

use verin_kernel::{Ctx, Error, Expr, FactBits, NodeView, Value};

/// A saved value: an engine value, or a plain container of saved values
/// (Python lists, tuples, and dictionaries).
#[derive(Clone, Debug, PartialEq)]
pub enum SavedItem {
    Value(Value),
    List(Vec<SavedItem>),
    Tuple(Vec<SavedItem>),
    /// Key and value pairs, in their original order.
    Mapping(Vec<(SavedItem, SavedItem)>),
}

impl SavedItem {
    /// The same item with every pending value computed (saving observes a
    /// value, so it forces it).
    pub(crate) fn forced(&self, ctx: &Ctx<'_>) -> Result<SavedItem, Error> {
        let all = |items: &[SavedItem]| -> Result<Vec<SavedItem>, Error> {
            items.iter().map(|item| item.forced(ctx)).collect()
        };
        Ok(match self {
            SavedItem::Value(value) => SavedItem::Value(forced_value(ctx, value)?),
            SavedItem::List(items) => SavedItem::List(all(items)?),
            SavedItem::Tuple(items) => SavedItem::Tuple(all(items)?),
            SavedItem::Mapping(pairs) => SavedItem::Mapping(
                pairs
                    .iter()
                    .map(|(key, value)| Ok((key.forced(ctx)?, value.forced(ctx)?)))
                    .collect::<Result<_, Error>>()?,
            ),
        })
    }
}

fn forced_value(ctx: &Ctx<'_>, value: &Value) -> Result<Value, Error> {
    Ok(match value {
        Value::Expr(e) => Value::Expr(forced(ctx, *e)?),
        Value::List(items) => Value::List(
            items
                .iter()
                .map(|item| forced_value(ctx, item))
                .collect::<Result<_, _>>()?,
        ),
        other => other.clone(),
    })
}

/// `e` with every pending value inside it computed, rebuilt through `ctx`.
fn forced(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if ctx.facts(e)?.bits.0 & FactBits::HAS_PENDING == 0 {
        return Ok(e);
    }
    ctx.check()?;
    let all = |items: &[Expr]| -> Result<Vec<Expr>, Error> {
        items.iter().map(|&item| forced(ctx, item)).collect()
    };
    match ctx.view(e)? {
        NodeView::Pending(_) => {
            let result = ctx.force(e)?;
            forced(ctx, result)
        }
        NodeView::Call {
            function,
            arguments,
        } => ctx.construct(function, &all(arguments)?),
        NodeView::Apply { head, arguments } => {
            let head = forced(ctx, head)?;
            ctx.apply(head, &all(arguments)?)
        }
        NodeView::Guarded { value, conditions } => {
            let value = forced(ctx, value)?;
            ctx.guarded(value, &all(conditions)?)
        }
        NodeView::Lambda { arity, body } => {
            let body = forced(ctx, body)?;
            ctx.lambda(arity, body)
        }
        _ => Ok(e),
    }
}
