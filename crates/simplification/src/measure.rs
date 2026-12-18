//! The size measure: what "simpler" means.
//!
//! The measure is Cedar's operation count (`operation_count`, per
//! occurrence): a sum of `n` terms is `n - 1` operations, a product of
//! `n` factors `n - 1`, a power one, every other call or application one;
//! numbers, symbols, and containers none; a guarded value counts its value
//! only (guards say where it is defined, they are not computed). A
//! rewrite is kept only when it makes this whole number strictly smaller,
//! so the passes always stop.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, IdMap, NodeView};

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
    weights: Vec<(FunctionId, u64)>,
}

impl Measure {
    pub(crate) fn new(ctx: &Ctx<'_>) -> Measure {
        Measure {
            memo: IdMap::default(),
            matrix: ctx.registry().function("matrix"),
            weights: Vec::new(),
        }
    }

    pub(crate) fn weights(&self) -> &[(FunctionId, u64)] {
        &self.weights
    }

    pub(crate) fn set_weights(&mut self, weights: &[(FunctionId, u64)]) {
        self.weights = weights.to_vec();
        self.memo = IdMap::default();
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
                let own: u64 = if arguments.is_empty()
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
                let weight = self
                    .weights
                    .iter()
                    .find_map(|(f, weight)| (*f == function).then_some(*weight));
                let mut total = own.saturating_mul(weight.unwrap_or(1));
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
