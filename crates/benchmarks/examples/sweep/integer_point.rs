//! Evaluate an expanded integer polynomial without interning a substituted tree.

use std::collections::HashMap;

use verin::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView};

pub(super) fn evaluate(
    ctx: &Ctx<'_>,
    result: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Option<Integer>, Error> {
    let mut values = HashMap::with_capacity(replacements.len());
    for &(symbol, value) in replacements {
        let NodeView::Integer(value) = ctx.view(value)? else {
            return Ok(None);
        };
        values.insert(symbol, value.clone());
    }
    let mut point = Point { ctx, values };
    let view = ctx.view(result)?;
    let NodeView::Call {
        function,
        arguments,
    } = view
    else {
        return point.term(result);
    };
    if function != BuiltinFunction::Add.id() {
        return point.term(result);
    }
    let mut sum = Integer::ZERO;
    for chunk in arguments.chunks(4096) {
        ctx.check()?;
        for &term in chunk {
            let Some(value) = point.term(term)? else {
                return Ok(None);
            };
            sum = sum.add_owned(value);
        }
    }
    Ok(Some(sum))
}

struct Point<'a, 'w> {
    ctx: &'a Ctx<'w>,
    // Only the coordinates and powers of individual symbols are reused.
    values: HashMap<Expr, Integer>,
}

impl Point<'_, '_> {
    fn term(&mut self, term: Expr) -> Result<Option<Integer>, Error> {
        if let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(term)?
            && function == BuiltinFunction::Multiply.id()
        {
            let mut product = Integer::ONE;
            for &factor in arguments {
                let Some(value) = self.factor(factor)? else {
                    return Ok(None);
                };
                product.multiply_assign(&value, self.ctx.run())?;
            }
            return Ok(Some(product));
        }
        self.factor(term)
    }

    fn factor(&mut self, factor: Expr) -> Result<Option<Integer>, Error> {
        match self.ctx.view(factor)? {
            NodeView::Integer(n) => Ok(Some(n.clone())),
            NodeView::Symbol(..) => Ok(self.values.get(&factor).cloned()),
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == BuiltinFunction::Power.id() => {
                if let Some(known) = self.values.get(&factor) {
                    return Ok(Some(known.clone()));
                }
                let Some(value) = self.values.get(base) else {
                    return Ok(None);
                };
                let NodeView::Integer(exponent) = self.ctx.view(*exponent)? else {
                    return Ok(None);
                };
                let Some(exponent) = exponent.to_i64().and_then(|n| u32::try_from(n).ok()) else {
                    return Ok(None);
                };
                if exponent == 0 {
                    return Ok(None);
                }
                let value = value.power(exponent, self.ctx.run())?;
                self.values.insert(factor, value.clone());
                Ok(Some(value))
            }
            _ => Ok(None),
        }
    }
}
