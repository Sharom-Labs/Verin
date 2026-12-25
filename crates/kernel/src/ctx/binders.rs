//! Which symbols and lexical slots an expression depends on, seen through
//! its binders: a lambda binds slots, `for_all` and `exists` bind the
//! symbols listed before their body.

use crate::{BuiltinFunction, Ctx, Error, Expr, FunctionId, IdSet, NodeView, Value};

/// The registered name of the call that keeps the names a binder was
/// written with, `binder_names(value, names...)`. They are for display: the
/// value does not depend on them.
#[doc(hidden)]
pub const BINDER_NAMES: &str = "binder_names";

/// The body and the bound symbols of a call that binds symbols.
#[doc(hidden)]
#[inline]
pub fn bound_symbols(function: FunctionId, arguments: &[Expr]) -> Option<(Expr, &[Expr])> {
    if function != BuiltinFunction::ForAll.id() && function != BuiltinFunction::Exists.id() {
        return None;
    }
    let (&body, bound) = arguments.split_last()?;
    Some((body, bound))
}

impl Ctx<'_> {
    /// Adds the symbols occurring free in `root` to `found`: every symbol
    /// reachable from it except those a quantifier binds in its body.
    /// Pending values are forced; each distinct node is visited once.
    #[doc(hidden)]
    pub fn collect_free_symbols(&self, root: Expr, found: &mut IdSet<Expr>) -> Result<(), Error> {
        let names_head = self.registry().function(BINDER_NAMES);
        let mut seen = IdSet::default();
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            if seen.len().is_multiple_of(1024) {
                self.check()?;
            }
            match self.view(e)? {
                NodeView::Symbol(_) => {
                    found.insert(e);
                }
                NodeView::Call {
                    function,
                    arguments,
                } => {
                    if let Some((body, bound)) = bound_symbols(function, arguments) {
                        let mut inner = IdSet::default();
                        self.collect_free_symbols(body, &mut inner)?;
                        for variable in bound {
                            // A bound position that is not a symbol is an
                            // ordinary part.
                            if matches!(self.view(*variable)?, NodeView::Symbol(_)) {
                                inner.remove(variable);
                            } else {
                                stack.push(*variable);
                            }
                        }
                        found.extend(inner);
                    } else if names_head == Some(function) {
                        stack.extend(arguments.first());
                    } else {
                        stack.extend_from_slice(arguments);
                    }
                }
                NodeView::Apply { head, arguments } => {
                    stack.push(head);
                    stack.extend_from_slice(arguments);
                }
                NodeView::Guarded { value, conditions } => {
                    stack.push(value);
                    stack.extend_from_slice(conditions);
                }
                NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                    stack.push(body);
                }
                NodeView::Pending(_) => stack.push(self.force(e)?),
                NodeView::Integer(_)
                | NodeView::Rational(_)
                | NodeView::Function(_)
                | NodeView::Slot(_) => {}
            }
        }
        Ok(())
    }

    /// Whether `root`, read inside `depth` enclosing slots, has a slot free
    /// there whose number `wanted` accepts. A pending value counts by the
    /// arguments it was made from and is not forced.
    pub(super) fn has_free_slot(
        &self,
        root: Expr,
        depth: u32,
        wanted: &dyn Fn(u32) -> bool,
    ) -> Result<bool, Error> {
        fn expressions(value: &Value, depth: u32, stack: &mut Vec<(Expr, u32)>) {
            match value {
                Value::Expr(e) => stack.push((*e, depth)),
                Value::List(items) => {
                    for item in items {
                        expressions(item, depth, stack);
                    }
                }
                _ => {}
            }
        }
        let mut seen = IdSet::default();
        let mut stack = vec![(root, depth)];
        while let Some((e, depth)) = stack.pop() {
            let inner = match self.view(e)? {
                NodeView::Slot(slot) => {
                    if slot.checked_sub(depth).is_some_and(wanted) {
                        return Ok(true);
                    }
                    continue;
                }
                NodeView::Integer(_)
                | NodeView::Rational(_)
                | NodeView::Symbol(_)
                | NodeView::Function(_) => continue,
                view => view,
            };
            if !seen.insert((e, depth)) {
                continue;
            }
            if seen.len().is_multiple_of(1024) {
                self.check()?;
            }
            match inner {
                NodeView::Lambda { arity, body } => stack.push((body, depth.saturating_add(arity))),
                NodeView::Operator { formula, .. } => stack.push((formula, depth)),
                NodeView::Pending(id) => {
                    if let Some(entry) = self.store().pending(id) {
                        for argument in &entry.spec.arguments {
                            expressions(argument, depth, &mut stack);
                        }
                    }
                }
                NodeView::Call { arguments, .. } => {
                    stack.extend(arguments.iter().map(|&a| (a, depth)));
                }
                NodeView::Apply { head, arguments } => {
                    stack.push((head, depth));
                    stack.extend(arguments.iter().map(|&a| (a, depth)));
                }
                NodeView::Guarded { value, conditions } => {
                    stack.push((value, depth));
                    stack.extend(conditions.iter().map(|&a| (a, depth)));
                }
                _ => {}
            }
        }
        Ok(false)
    }
}
