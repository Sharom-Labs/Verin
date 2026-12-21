//! The size measure: what "simpler" means.
//!
//! The measure is a weighted operation count, per occurrence: a sum of
//! `n` terms is `n - 1` operations, a product of `n` factors `n - 1`,
//! and a power or ordinary call one. Exponentials cost two and uncommon
//! trigonometric calls cost three by default. An affine binomial that
//! repeats an exact integer coefficient costs one extra by default,
//! preferring its factored form when the operation counts tie. Numbers,
//! symbols, and containers cost nothing; a guarded value counts its value
//! only (guards say where it is defined, they are not computed). A
//! rewrite is kept only when it makes this whole number strictly smaller,
//! so the passes always stop.

use verin_kernel::{BuiltinFunction, CostFunction, Ctx, Error, Expr, FunctionId, IdMap, NodeView};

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
    pub(crate) elementary_definition: Option<verin_kernel::PropertyKey>,
    weights: Vec<(FunctionId, u64)>,
    callback: Option<CostFunction>,
}

impl Measure {
    pub(crate) fn new(ctx: &Ctx<'_>) -> Measure {
        Measure {
            memo: IdMap::default(),
            matrix: ctx.registry().function("matrix"),
            elementary_definition: ctx.registry().property_key("elementary_definition"),
            weights: Vec::new(),
            callback: None,
        }
    }

    pub(crate) fn is_default(&self) -> bool {
        self.weights.is_empty() && self.callback.is_none()
    }

    pub(crate) fn set_weights(&mut self, weights: &[(FunctionId, u64)]) {
        self.weights = weights.to_vec();
        self.memo = IdMap::default();
    }

    pub(crate) fn set_callback(&mut self, callback: Option<CostFunction>) {
        self.memo.clear();
        self.callback = callback;
    }

    pub(crate) fn size(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<u64, Error> {
        if let Some(&size) = self.memo.get(&e) {
            return Ok(size);
        }
        if let Some(callback) = &self.callback {
            let size = callback.measure(ctx, e)?;
            self.memo.insert(e, size);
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
                let weight = weight.unwrap_or_else(|| {
                    if self
                        .elementary_definition
                        .is_some_and(|key| ctx.property(function, key).is_some())
                    {
                        3
                    } else if function == BuiltinFunction::Exp.id() {
                        // Prefer one exponential evaluation plus arithmetic
                        // to two exponential evaluations at the same count.
                        2
                    } else {
                        1
                    }
                });
                let mut total = own.saturating_mul(weight);
                for &argument in arguments {
                    total = total.saturating_add(self.size(ctx, argument)?);
                }
                if function == BuiltinFunction::Add.id()
                    && self.is_default()
                    && repeated_affine_coefficient(ctx, arguments)?.is_some()
                {
                    total = total.saturating_add(1);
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
            // Leaves require no traversal. Leave space for subtrees that
            // actually benefit from memoization. Callback costs are cached
            // even for leaves (and may give them nonzero costs).
            _ => return Ok(0),
        };
        self.memo.insert(e, size);
        Ok(size)
    }
}

/// Read `c*x + c` with a positive nonunit integer `c` and a symbol `x`.
/// The canonical arithmetic nodes put the scalar first.
pub(crate) fn repeated_affine_coefficient(
    ctx: &Ctx<'_>,
    terms: &[Expr],
) -> Result<Option<(Expr, Expr)>, Error> {
    let &[c, linear] = terms else { return Ok(None) };
    let NodeView::Call {
        function,
        arguments: [coefficient, x],
    } = ctx.view(linear)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() || *coefficient != c {
        return Ok(None);
    }
    Ok((matches!(ctx.view(c)?, NodeView::Integer(n) if !n.is_negative() && *n != verin_kernel::Integer::ONE)
        && matches!(ctx.view(*x)?, NodeView::Symbol(_)))
        .then_some((c, *x)))
}
