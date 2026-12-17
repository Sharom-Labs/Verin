use crate::{exact, facts, guards};
use cedar_arithmetic::Integer;
use cedar_kernel::{BuiltinFunction, Construction, Error, FactBits, NodeView, RuleOutcome};

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [base, exponent] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let (base, exponent) = (*base, *exponent);
    let source = ctx.facts(base)?;
    let index = ctx.facts(exponent)?;
    if !facts::eligible(&source) || !facts::eligible(&index) {
        return Ok(RuleOutcome::Keep);
    }
    if matches!(ctx.view(exponent)?, NodeView::Integer(one) if *one == Integer::ONE) {
        return Ok(RuleOutcome::Replace(base));
    }
    // The empty product is one even at zero. A pole inside an erased
    // argument still matters, e.g. (1/x)^0 requires x != 0.
    if index.bits.contains(FactBits::ZERO) {
        if guards::preserve(construction, &[base, exponent])? {
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    if source.bits.contains(FactBits::ZERO) {
        if index.bits.contains(FactBits::NEGATIVE) {
            guards::require_nonzero(construction, base)?;
        }
        if index.bits.contains(FactBits::POSITIVE)
            && guards::preserve(construction, &[base, exponent])?
        {
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    let value = exact::number(ctx, base)?;
    let number = exact::number(ctx, exponent)?;
    if value.as_ref() == Some(&exact::integer(1)) {
        return Ok(if guards::preserve(construction, &[exponent])? {
            RuleOutcome::Replace(base)
        } else {
            RuleOutcome::Keep
        });
    }
    if let (Some(value), Some(number)) = (value, number) {
        return Ok(match exact::power(ctx, value, &number)? {
            Some(result) => RuleOutcome::Replace(result),
            None => RuleOutcome::Keep,
        });
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(base)?
    else {
        return Ok(RuleOutcome::Keep);
    };
    if function == BuiltinFunction::Multiply.id() && facts::integral(&index) {
        let mut factors = Vec::with_capacity(arguments.len());
        for &factor in arguments {
            factors.push(ctx.power(factor, exponent)?)
        }
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
        ));
    }
    if function == BuiltinFunction::Power.id() {
        let inner = ctx.facts(arguments[0])?.bits;
        let first = ctx.facts(arguments[1])?;
        // An outer integer kills any turn of the logarithm. Otherwise
        // require a real inner logarithm times a real exponent (no wrap).
        let no_wrap = facts::nonnegative(inner) && facts::real(&first);
        if !facts::integral(&index) && !no_wrap {
            return Ok(RuleOutcome::Keep);
        }
        if !facts::nonzero(inner) {
            if first.bits.contains(FactBits::NEGATIVE) {
                guards::require_nonzero(construction, arguments[0])?;
            } else if !first.bits.contains(FactBits::POSITIVE) || !facts::real(&index) {
                // At zero we only rely on the sign law for real exponents.
                return Ok(RuleOutcome::Keep);
            }
        }
        let combined = ctx.multiply(arguments[1], exponent)?;
        return Ok(RuleOutcome::Replace(ctx.power(arguments[0], combined)?));
    }
    Ok(RuleOutcome::Keep)
}
