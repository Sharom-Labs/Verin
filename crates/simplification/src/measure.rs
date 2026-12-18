//! The size measure: what "simpler" means.
//!
//! The measure is Verin's operation count (`operation_count`, per
//! occurrence): a sum of `n` terms is `n - 1` operations, a product of
//! `n` factors `n - 1`, a power one, every other call or application one;
//! numbers, symbols, and containers none; a guarded value counts its value
//! only (guards say where it is defined, they are not computed). A
//! rewrite is kept only when it makes this whole number strictly smaller,
//! so the passes always stop.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, IdMap, NodeView};

/// The size of `e` by the measure.
pub fn size(ctx: &Ctx<'_>, e: Expr) -> Result<u64, Error> {
    Measure::new(ctx).size(ctx, e)
}

/// The measure with a memo, kept for one `simplify` call (nodes never
/// change, so a size stays valid).
pub(crate) struct Measure {
    memo: IdMap<Expr, u64>,
    /// `matrix`, a container that counts nothing itself.
    matrix: Option<FunctionId>,
}

impl Measure {
    pub(crate) fn new(ctx: &Ctx<'_>) -> Measure {
        Measure {
            memo: IdMap::default(),
            matrix: ctx.registry().function("matrix"),
        }
    }

    pub(crate) fn size(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<u64, Error> {
        if let Some(&size) = self.memo.get(&e) {
            return Ok(size);
        }
        let size = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                let own = if arguments.is_empty()
                    || function == BuiltinFunction::Tuple.id()
                    || function == BuiltinFunction::Hold.id()
                    || Some(function) == self.matrix
                {
                    0
                } else if function == BuiltinFunction::Add.id()
                    || function == BuiltinFunction::Multiply.id()
                {
                    arguments.len() as u64 - 1
                } else {
                    1
                };
                let mut total = own;
                for &argument in arguments {
                    total = total.saturating_add(self.size(ctx, argument)?);
                }
                total
            }
            NodeView::Apply { head, arguments } => {
                let mut total = 1u64.saturating_add(self.size(ctx, head)?);
                for &argument in arguments {
                    total = total.saturating_add(self.size(ctx, argument)?);
                }
                total
            }
            NodeView::Guarded { value, .. } => self.size(ctx, value)?,
            NodeView::Lambda { body, .. } => self.size(ctx, body)?,
            NodeView::Pending(_) => self.size(ctx, ctx.force(e)?)?,
            _ => 0,
        };
        self.memo.insert(e, size);
        Ok(size)
    }
}
