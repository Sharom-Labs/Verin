use crate::buffer::Buffer;
use crate::{INLINE_KEYS, exact, facts, finish, guards, has_duplicate};
use cedar_arithmetic::Integer;
use cedar_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, NodeView, RuleOutcome,
};

#[derive(Clone, Copy)]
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
        return Ok(Factor {
            original,
            base: arguments[0],
            exponent: arguments[1],
        });
    }
    Ok(Factor {
        original,
        base: original,
        exponent: one,
    })
}

/// Whether the rule below can change anything: a zero, a second number, a
/// 1, or two factors that could end up with the same base (each factor's
/// base is its power base or itself). Allocates nothing for small products.
fn may_change(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
    let mut inline = [0u64; INLINE_KEYS];
    let mut heap = Vec::new();
    let keys: &mut [u64] = if 2 * arguments.len() <= INLINE_KEYS {
        &mut inline
    } else {
        heap.resize(2 * arguments.len(), 0);
        &mut heap
    };
    let mut count = 0;
    let mut numbers = 0;
    for &argument in arguments {
        match ctx.view(argument)? {
            NodeView::Integer(value) => {
                if value.is_zero() || *value == Integer::ONE {
                    return Ok(true);
                }
                numbers += 1;
            }
            NodeView::Rational(_) => numbers += 1,
            view => {
                keys[count] = argument.to_bits();
                count += 1;
                if let NodeView::Call {
                    function,
                    arguments,
                } = view
                    && function == BuiltinFunction::Power.id()
                {
                    keys[count] = arguments[0].to_bits();
                    count += 1;
                }
            }
        }
    }
    Ok(numbers > 1 || has_duplicate(&mut keys[..count]))
}

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    for &argument in construction.arguments() {
        if !facts::eligible(&*ctx.facts(argument)?) {
            return Ok(RuleOutcome::Keep);
        }
    }
    if !may_change(ctx, construction.arguments())? {
        return Ok(RuleOutcome::Keep);
    }
    let one = ctx.integer(Integer::ONE)?;
    let mut factors: Buffer<Factor, 8> = Buffer::new(Factor {
        original: one,
        base: one,
        exponent: one,
    });
    let mut numbers = Vec::new();
    for &argument in construction.arguments() {
        if let Some(number) = exact::number(ctx, argument)? {
            if number.numerator().is_zero() {
                let arguments = construction.arguments().to_vec();
                return Ok(if guards::preserve(construction, &arguments)? {
                    construction.cite("Cedar.Rules.zeroProduct");
                    construction.cite("Cedar.Rules.eraseProduct");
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
    let mut result: Buffer<Expr, 8> = Buffer::new(one);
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
            if changed {
                construction.cite("Cedar.Rules.rationalMultiply");
            }
            if product != exact::integer(1) {
                // Keep the rational coefficient separate even in 2 * sqrt(2).
                result.push(exact::leaf(ctx, product)?);
            }
        } else {
            for (expression, _) in numbers {
                result.push(expression);
            }
        }
    }
    // A negative exponent in this product already excludes zero for
    // that base. Otherwise, do not absorb an unknown power: the sum
    // could be positive at zero while an individual exponent is not.
    let mut excluded_zero: Buffer<Expr, 8> = Buffer::new(one);
    for factor in factors.as_slice() {
        if ctx
            .facts(factor.exponent)?
            .bits
            .contains(FactBits::NEGATIVE)
        {
            excluded_zero.push(factor.base);
        }
    }
    for factor in factors.as_mut_slice() {
        if !ctx
            .facts(factor.exponent)?
            .bits
            .contains(FactBits::POSITIVE)
            && !excluded_zero.as_slice().contains(&factor.base)
            && !facts::nonzero(ctx.facts(factor.base)?.bits)
        {
            factor.base = factor.original;
            factor.exponent = one;
        }
    }
    factors
        .as_mut_slice()
        .sort_by_key(|factor| factor.base.to_bits());
    for group in factors
        .as_slice()
        .chunk_by(|left, right| left.base == right.base)
    {
        ctx.check()?;
        if group.len() == 1 {
            result.push(group[0].original);
            continue;
        }
        let base = group[0].base;
        let mut exponents: Buffer<Expr, 8> = Buffer::new(one);
        let mut negative = false;
        for factor in group {
            negative |= ctx
                .facts(factor.exponent)?
                .bits
                .contains(FactBits::NEGATIVE);
            exponents.push(factor.exponent);
        }
        // Integer exponents (as in x * x**-1) add directly: the sum is what
        // constructing their Add gives.
        let sum = match exact::small_integer_sum(ctx, exponents.as_slice())? {
            Some(sum) => ctx.integer(Integer::from_i64(sum))?,
            None => ctx.construct_builtin(BuiltinFunction::Add, exponents.as_slice())?,
        };
        // A negative sum still excludes zero, but a positive or unknown
        // sum no longer witnesses the domain of a negative summand.
        if negative && !ctx.facts(sum)?.bits.contains(FactBits::NEGATIVE) {
            guards::require_nonzero(construction, base)?;
            construction.cite("Cedar.Rules.retainedPole");
        }
        if construction.recording() {
            cite_merge(construction, group, base, negative, sum)?;
        }
        result.push(ctx.power(base, sum)?);
        changed = true;
    }
    if result.is_empty() {
        construction.cite("Cedar.Rules.emptyProduct");
        return Ok(RuleOutcome::Replace(one));
    }
    finish(result.as_slice(), changed)
}

/// Cites the theorems behind merging one group of factors with a common base.
fn cite_merge(
    construction: &Construction<'_, '_>,
    group: &[Factor],
    base: Expr,
    negative: bool,
    sum: Expr,
) -> Result<(), Error> {
    let ctx = construction.ctx();
    if group.iter().all(|factor| factor.original == base) {
        construction.cite("Cedar.Rules.squareFactor");
        return Ok(());
    }
    if group.iter().any(|factor| factor.original == base) {
        construction.cite("Cedar.Rules.mergeFactor");
    }
    if negative {
        construction.cite("Cedar.Rules.negativeMergeDomain");
    } else if !facts::nonzero(ctx.facts(base)?.bits) {
        construction.cite("Cedar.Rules.mergePositive");
        construction.cite("Cedar.Rules.positiveSum");
        construction.cite("Cedar.Rules.mergeDomain");
    }
    construction.cite("Cedar.Rules.mergePowers");
    construction.cite("Cedar.Rules.mergeList");
    if ctx.facts(sum)?.bits.contains(FactBits::ZERO) {
        construction.cite("Cedar.Rules.cancelInverse");
    }
    Ok(())
}
