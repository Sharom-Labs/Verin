//! A bounded opt-in algebraic normal form for closed radical towers.
//! Read only exact arithmetic before calling the algebraic-number engine.

use verin_checking::checkers::roots::minimal::{area, squared_radical_product};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdSet, NodeView, Rational, Value};

pub(crate) fn propose(ctx: &Ctx<'_>, input: Expr, cost: u64) -> Result<Option<Expr>, Error> {
    if !(8..=256).contains(&cost) || ctx.operation("to_root").is_none() {
        return Ok(None);
    }
    let mut scan = Scan::default();
    if !scan.read(ctx, input)? || (scan.cubes == 0 && (cost < 32 || scan.roots < 4)) {
        return Ok(None);
    }
    if scan.cubes == 0
        && let Some(square) = squared_radical_product(ctx, input)?
        && area(ctx, input, 48)?.is_some_and(|b| {
            b.imaginary_lower.is_zero()
                && b.imaginary_upper.is_zero()
                && b.real_lower >= Rational::ZERO
        })
    {
        if let Value::Expr(root) = ctx.call_named("to_root", &[Value::Expr(square)])? {
            return Ok(Some(
                ctx.power(ctx.force(root)?, crate::rewrite::half(ctx)?)?,
            ));
        }
        return Ok(None);
    }
    if let Value::Expr(e) = ctx.call_named("to_root", &[Value::Expr(input)])? {
        Ok(Some(ctx.force(e)?))
    } else {
        Ok(None)
    }
}

#[derive(Default)]
struct Scan {
    seen: IdSet<Expr>,
    roots: usize,
    cubes: usize,
}

impl Scan {
    fn read(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        if !self.seen.insert(e) {
            return Ok(true);
        }
        if self.seen.len() > 80 {
            return Ok(false);
        }
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                for &child in arguments {
                    if !self.read(ctx, child)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => {
                match ctx.view(*exponent)? {
                    NodeView::Integer(n) if n.to_i64().is_some_and(|k| k.unsigned_abs() <= 16) => {
                        ()
                    }
                    NodeView::Rational(q)
                        if q.numerator()
                            .to_i64()
                            .is_some_and(|k| k.unsigned_abs() == 1) =>
                    {
                        match q.denominator().to_i64() {
                            Some(2) => self.roots += 1,
                            Some(3) => self.cubes += 1,
                            _ => return Ok(false),
                        }
                    }
                    _ => return Ok(false),
                }
                Ok(self.roots <= 8 && self.cubes <= 2 && self.read(ctx, *base)?)
            }
            _ => Ok(false),
        }
    }
}
