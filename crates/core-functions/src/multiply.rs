use crate::{exact, facts, finish, guards};
use cedar_arithmetic::Integer;
use cedar_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, NodeView, RuleOutcome,
};

struct Factor {
    original: Expr,
    base: Expr,
    exponent: Expr,
}

fn split(ctx: &Ctx<'_>, original: Expr, one: Expr) -> Result<Factor, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(original)?
        && function == BuiltinFunction::Power.id()
    {
        let base = arguments[0];
        let exponent = arguments[1];
        // Leave undecided powers atomic. Even two identical copies can
        // then become a square without changing the original domain.
        if facts::nonzero(ctx.facts(base)?.bits)
            || ctx
                .facts(exponent)?
                .bits
                .contains(FactBits::POSITIVE | FactBits::NEGATIVE)
        {
            return Ok(Factor {
                original,
                base,
                exponent,
            });
        }
    }
    Ok(Factor {
        original,
        base: original,
        exponent: one,
    })
}

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let one = ctx.integer(Integer::ONE)?;
    let mut factors = Vec::new();
    let mut numbers = Vec::new();
    for &argument in construction.arguments() {
        if !facts::eligible(ctx.facts(argument)?) {
            return Ok(RuleOutcome::Keep);
        }
    }
    for &argument in construction.arguments() {
        if let Some(number) = exact::number(ctx, argument)? {
            if number.numerator().is_zero() {
                let arguments = construction.arguments().to_vec();
                return Ok(if guards::preserve(construction, &arguments)? {
                    RuleOutcome::Replace(argument)
                } else {
                    RuleOutcome::Keep
                });
            }
            numbers.push((argument, number));
        } else {
            factors.push(split(ctx, argument, one)?)
        }
    }
    let mut result = Vec::new();
    let mut changed = false;
    if !numbers.is_empty() {
        let mut product = numbers[0].1.clone();
        for (_, number) in &numbers[1..] {
            if !exact::fits(&product) || !exact::fits(number) {
                break;
            }
            product = product.multiply(number, ctx.run())?;
        }
        if exact::fits(&product) && numbers.iter().all(|(_, number)| exact::fits(number)) {
            changed = numbers.len() > 1;
            if product != exact::integer(1) {
                // Keep the rational coefficient separate even in 2 * sqrt(2).
                result.push(exact::leaf(ctx, product)?);
            }
        } else {
            result.extend(numbers.into_iter().map(|(expression, _)| expression))
        }
    }
    factors.sort_by_key(|factor| factor.base.to_bits());
    for group in factors.chunk_by(|left, right| left.base == right.base) {
        ctx.check()?;
        if group.len() == 1 {
            result.push(group[0].original);
            continue;
        }
        let base = group[0].base;
        let mut exponents = Vec::with_capacity(group.len());
        let mut negative = false;
        for factor in group {
            negative |= ctx
                .facts(factor.exponent)?
                .bits
                .contains(FactBits::NEGATIVE);
            exponents.push(factor.exponent);
        }
        let sum = ctx.construct_builtin(BuiltinFunction::Add, &exponents)?;
        // A negative sum still excludes zero, but a positive or unknown
        // sum no longer witnesses the domain of a negative summand.
        if negative && !ctx.facts(sum)?.bits.contains(FactBits::NEGATIVE) {
            guards::require_nonzero(construction, base)?;
        }
        result.push(ctx.power(base, sum)?);
        changed = true;
    }
    if result.is_empty() {
        return Ok(RuleOutcome::Replace(one));
    }
    finish(result, changed)
}
