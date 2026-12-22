//! Guaranteed boxes for registered first partials, when supplied by their owner.

use verin_arithmetic::Integer;
use verin_kernel::{Error, Expr, NodeView, Value};

use super::super::{enclosures, has_name};
use super::{Evaluation, Evaluator};

impl Evaluator<'_, '_> {
    /// A derivative of a registered function can have an enclosure without
    /// introducing a new expression head. Do not sample it as an undefined
    /// function or pretend a non-certified partial is available.
    pub(super) fn known_partial(
        &mut self,
        head: Expr,
        arguments: &[Expr],
    ) -> Result<Option<Evaluation>, Error> {
        let ctx = self.ctx;
        let NodeView::Call {
            function,
            arguments: [inner, index],
        } = ctx.view(head)?
        else {
            return Ok(None);
        };
        if !has_name(ctx, function, "derivative_of") {
            return Ok(None);
        }
        let NodeView::Function(function) = ctx.view(*inner)? else {
            return Ok(None);
        };
        let NodeView::Integer(index) = ctx.view(*index)? else {
            return Ok(None);
        };
        let Some(hook) = self.enclosures.partial_hook(function) else {
            return Ok(None);
        };
        let Some(bits) = self.box_precision() else {
            return Ok(Some(Evaluation::Unknown));
        };
        let mut values = Vec::with_capacity(arguments.len() + 2);
        values.push(Value::Integer(Integer::from_u64(bits)));
        values.push(Value::Integer(index.clone()));
        let mut blocked = None;
        for &argument in arguments {
            match self.value(argument)? {
                Evaluation::Undefined => return Ok(Some(Evaluation::Undefined)),
                Evaluation::Unknown => blocked = Some(Evaluation::Unknown),
                Evaluation::Undecided => {
                    blocked.get_or_insert(Evaluation::Undecided);
                }
                value => values.push(enclosures::encode(&self.box_of(&value)?)),
            }
        }
        if let Some(blocked) = blocked {
            return Ok(Some(blocked));
        }
        enclosures::classify(hook(ctx, &values).and_then(enclosures::decode_result)).map(Some)
    }
}
