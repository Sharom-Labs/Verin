//! What a save file holds under each name.

use verin_kernel::{Ctx, Error, Value};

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
        Value::Expr(e) => Value::Expr(ctx.force_tree(*e)?),
        Value::List(items) => Value::List(
            items
                .iter()
                .map(|item| forced_value(ctx, item))
                .collect::<Result<_, _>>()?,
        ),
        other => other.clone(),
    })
}
