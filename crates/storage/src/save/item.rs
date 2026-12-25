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
        self.force_nested(ctx, 0)
    }

    fn force_nested(&self, ctx: &Ctx<'_>, depth: usize) -> Result<SavedItem, Error> {
        if depth >= super::format::DEPTH_LIMIT && !matches!(self, SavedItem::Value(_)) {
            return Err(crate::invalid(
                "containers in this save file nest too deeply",
            ));
        }
        let all = |items: &[SavedItem]| -> Result<Vec<SavedItem>, Error> {
            items
                .iter()
                .map(|item| item.force_nested(ctx, depth + 1))
                .collect()
        };
        Ok(match self {
            SavedItem::Value(value) => SavedItem::Value(forced_value(ctx, value, depth)?),
            SavedItem::List(items) => SavedItem::List(all(items)?),
            SavedItem::Tuple(items) => SavedItem::Tuple(all(items)?),
            SavedItem::Mapping(pairs) => SavedItem::Mapping(
                pairs
                    .iter()
                    .map(|(key, value)| {
                        Ok((
                            key.force_nested(ctx, depth + 1)?,
                            value.force_nested(ctx, depth + 1)?,
                        ))
                    })
                    .collect::<Result<_, Error>>()?,
            ),
        })
    }
}

fn forced_value(ctx: &Ctx<'_>, value: &Value, depth: usize) -> Result<Value, Error> {
    if depth >= super::format::DEPTH_LIMIT && matches!(value, Value::List(_)) {
        return Err(crate::invalid(
            "value nesting exceeds the supported list depth",
        ));
    }
    Ok(match value {
        Value::Expr(e) => Value::Expr(ctx.force_tree(*e)?),
        Value::List(items) => Value::List(
            items
                .iter()
                .map(|item| forced_value(ctx, item, depth + 1))
                .collect::<Result<_, _>>()?,
        ),
        other => other.clone(),
    })
}
