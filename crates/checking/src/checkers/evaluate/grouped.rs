//! Tuple arguments of enclosure hooks do not pretend to be scalars.

use verin_arithmetic::Integer;
use verin_kernel::{BuiltinFunction, Error, Expr, Implementation, NodeView, Value};

use super::{Evaluation, Evaluator};
use crate::checkers::enclosures::{classify, decode_result, encode};

impl Evaluator<'_, '_> {
    pub(super) fn call_grouped(
        &mut self,
        hook: Implementation,
        arguments: &[Expr],
    ) -> Result<Evaluation, Error> {
        let Some(bits) = self.box_precision() else {
            return Ok(Evaluation::Unknown);
        };
        let mut values = Vec::with_capacity(arguments.len() + 1);
        values.push(Value::Integer(Integer::from_u64(bits)));
        for &argument in arguments {
            if let NodeView::Call {
                function,
                arguments,
            } = self.ctx.view(argument)?
                && function == BuiltinFunction::Tuple.id()
            {
                let mut tuple = Vec::with_capacity(arguments.len());
                for &e in arguments {
                    let v = self.value(e)?;
                    match v {
                        Evaluation::Value(_) | Evaluation::Approximate(_) => {
                            tuple.push(encode(&self.box_of(&v)?))
                        }
                        other => return Ok(other),
                    }
                }
                values.push(Value::List(tuple));
            } else {
                let v = self.value(argument)?;
                match v {
                    Evaluation::Value(_) | Evaluation::Approximate(_) => {
                        values.push(encode(&self.box_of(&v)?))
                    }
                    other => return Ok(other),
                }
            }
        }
        classify(hook(self.ctx, &values).and_then(decode_result))
    }
}
