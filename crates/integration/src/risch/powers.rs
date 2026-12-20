//! Read a variable power of a positive base as an exponential generator.
//! Leave ordinary rational powers and every unproved branch choice alone.
use super::*;
use verin_kernel::{FactBits, IdMap};

pub(super) fn normalize(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    fn walk(
        b: &Builder<'_, '_>,
        dep: &mut Dependence,
        seen: &mut IdMap<Expr, Expr>,
        e: Expr,
    ) -> Result<Expr, Error> {
        if let Some(&v) = seen.get(&e) {
            return Ok(v);
        }
        let ctx = b.ctx;
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(e);
        };
        let power = function == B::Power.id();
        let result = if power
            && dep.mentions(ctx, arguments[1])?
            && {
                let facts = ctx.facts(arguments[0])?;
                facts.is_finite_scalar() && facts.bits.contains(FactBits::POSITIVE)
            }
        {
            let base = walk(b, dep, seen, arguments[0])?;
            let exponent = walk(b, dep, seen, arguments[1])?;
            b.function("exp", b.multiply(&[exponent, b.logarithm(base, false)?])?)?
        } else if power
            || function == B::Add.id()
            || function == B::Multiply.id()
            || function == B::Log.id()
            || function == B::Exp.id()
        {
            let rewritten = arguments
                .iter()
                .map(|&a| walk(b, dep, seen, a))
                .collect::<Result<Vec<_>, _>>()?;
            if rewritten == arguments {
                e
            } else {
                ctx.construct(function, &rewritten)?
            }
        } else {
            e
        };
        seen.insert(e, result);
        Ok(result)
    }

    let normalized = walk(
        b,
        &mut Dependence::new(b.variable),
        &mut IdMap::default(),
        e,
    )?;
    Ok((normalized != e).then_some(normalized))
}
