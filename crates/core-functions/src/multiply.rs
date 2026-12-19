use crate::buffer::Buffer;
use crate::power::radical;
use crate::{INLINE_KEYS, exact, facts, finish, guards, has_duplicate};
use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, NodeKind, NodeView, RuleOutcome,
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

enum Change {
    SmallScalars {
        count: usize,
        product: i64,
    },
    General {
        radicals: bool,
        factorial_reciprocal: bool,
    },
}

/// Whether the rule below can change anything: a zero, a second number, a
/// 1, or two factors that could end up with the same base (each factor's
/// base is its power base or itself). Allocates nothing for small products.
fn may_change(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<Change>, Error> {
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
    let mut small_product = Some(1_i64);
    // Scalars come first in canonical order, and among powers the numeric
    // bases come first: after a power with another base, stop looking.
    let mut radicals = 0;
    let mut numeric_bases = true;
    let mut factorial_reciprocal = false;
    for (index, &argument) in arguments.iter().enumerate() {
        match ctx.view(argument)? {
            NodeView::Integer(value) => {
                if value.is_zero() || *value == Integer::ONE {
                    return Ok(Some(Change::General {
                        radicals: true,
                        factorial_reciprocal: false,
                    }));
                }
                small_product = if index == numbers {
                    small_product
                        .zip(value.to_i64())
                        .and_then(|(a, b)| a.checked_mul(b))
                } else {
                    None
                };
                numbers += 1;
            }
            NodeView::Rational(_) => {
                small_product = None;
                numbers += 1;
            }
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
                    match ctx.view(arguments[0])? {
                        NodeView::Integer(value) if numeric_bases => {
                            radicals += usize::from(value.signum() > 0)
                        }
                        NodeView::Rational(value) if numeric_bases => {
                            radicals += usize::from(value.signum() > 0)
                        }
                        NodeView::Call {
                            function,
                            arguments: [_],
                        } if crate::factorial::is_factorial(ctx, function) => {
                            factorial_reciprocal |= matches!(ctx.view(arguments[1])?, NodeView::Integer(n) if n.to_i64() == Some(-1));
                            numeric_bases = false;
                        }
                        _ => numeric_bases = false,
                    }
                }
            }
        }
    }
    let radicals = radicals > 1;
    if numbers > 1
        && let Some(product) = small_product
        && !radicals
        && !factorial_reciprocal
        && arguments.len() <= INLINE_KEYS / 2
        && !ctx.recording()
        && !has_duplicate(&mut keys[..count])
    {
        return Ok(Some(Change::SmallScalars {
            count: numbers,
            product,
        }));
    }
    Ok(
        (numbers > 1 || radicals || factorial_reciprocal || has_duplicate(&mut keys[..count]))
            .then_some(Change::General {
                radicals,
                factorial_reciprocal,
            }),
    )
}

/// Replace a checked integer product at the head of an otherwise stable
/// factor list. None of the non-integer factors can merge with another.
fn fold_small_scalars(ctx: &Ctx<'_>, factors: &[Expr], product: i64) -> Result<RuleOutcome, Error> {
    let coefficient = ctx.integer(Integer::from_i64(product))?;
    if factors.is_empty() {
        return Ok(RuleOutcome::Replace(coefficient));
    }
    if product == 1 {
        return finish(factors, true);
    }
    let mut result: Buffer<Expr, 8> = Buffer::new(coefficient);
    result.push(coefficient);
    result.extend_from_slice(factors);
    finish(result.as_slice(), true)
}

/// Whether a power's base is a positive number and its exponent a
/// nonintegral rational. Views only; the exponent first, since it rules out
/// most powers.
fn radical_shape(ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Result<bool, Error> {
    if !matches!(ctx.view(exponent)?, NodeView::Rational(_)) {
        return Ok(false);
    }
    Ok(match ctx.view(base)? {
        NodeView::Integer(value) => value.signum() > 0,
        NodeView::Rational(value) => value.signum() > 0,
        _ => false,
    })
}

/// Products of two or more powers of positive rationals with rational
/// exponents: unless the bases are pairwise coprime integers with distinct
/// exponents (then the product is already canonical), replace them by the
/// canonical form of their product and its rational coefficient.
#[cold]
#[inline(never)]
fn merge_radicals(
    construction: &mut Construction<'_, '_>,
    factors: &mut Buffer<Factor, 8>,
    numbers: &mut Vec<(Expr, Rational)>,
    one: Expr,
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let mut count = 0;
    for factor in factors.as_slice() {
        if factor.original != factor.base && radical_shape(ctx, factor.base, factor.exponent)? {
            count += 1;
        }
    }
    if count < 2 {
        return Ok(false);
    }
    let mut radicals = Vec::new();
    for factor in factors.as_slice() {
        if let Some(radical) = radical::radical(ctx, factor.original)? {
            radicals.push((factor.original, radical));
        }
    }
    if radicals.len() < 2 || canonical_together(ctx, &radicals)? {
        return Ok(false);
    }
    let pairs: Vec<_> = radicals.iter().map(|(_, pair)| pair.clone()).collect();
    let Some((coefficient, powers)) = radical::product(construction, &pairs)? else {
        return Ok(false);
    };
    let mut kept = Buffer::new(factors.as_slice()[0]);
    for factor in factors.as_slice() {
        if !radicals
            .iter()
            .any(|(original, _)| *original == factor.original)
        {
            kept.push(*factor);
        }
    }
    for power in powers {
        kept.push(split(ctx, power, one)?);
    }
    *factors = kept;
    if coefficient != exact::integer(1) {
        numbers.push((exact::leaf(ctx, coefficient.clone())?, coefficient));
    }
    Ok(true)
}

/// Whether canonical radicals multiply to a canonical product as they are:
/// integer bases, pairwise coprime, with distinct exponents.
fn canonical_together(
    ctx: &Ctx<'_>,
    radicals: &[(Expr, (Rational, Rational))],
) -> Result<bool, Error> {
    for (index, (_, (base, exponent))) in radicals.iter().enumerate() {
        if !base.is_integer() || exponent.is_integer() {
            return Ok(false);
        }
        for (_, (other, power)) in &radicals[..index] {
            if power == exponent
                || base.numerator().gcd(other.numerator(), ctx.run())? != Integer::ONE
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    for &argument in construction.arguments() {
        let facts = ctx.facts(argument)?;
        if !facts::eligible(&facts) {
            if facts.bits.contains(FactBits::HAS_INFINITY) {
                return crate::infinite::product(construction);
            }
            if let Some(result) =
                crate::rounded::arithmetic(ctx, "multiply", construction.arguments())?
            {
                return Ok(RuleOutcome::Replace(result));
            }
            if ctx.node_kind(argument)? == NodeKind::Operator {
                return compose_operators(ctx, construction.arguments());
            }
            return Ok(RuleOutcome::Keep);
        }
    }
    let (radicals, factorial_reciprocal) = match may_change(ctx, construction.arguments())? {
        None => return Ok(RuleOutcome::Keep),
        Some(Change::SmallScalars { count, product }) => {
            return fold_small_scalars(ctx, &construction.arguments()[count..], product);
        }
        Some(Change::General {
            radicals,
            factorial_reciprocal,
        }) => (radicals, factorial_reciprocal),
    };
    if factorial_reciprocal
        && let Some(outcome) = crate::factorial::cancel_pair(ctx, construction.arguments())?
    {
        return Ok(outcome);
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
                    construction.cite("Verin.Rules.zeroProduct");
                    construction.cite("Verin.Rules.eraseProduct");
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
    let mut changed = radicals && merge_radicals(construction, &mut factors, &mut numbers, one)?;
    let mut result: Buffer<Expr, 8> = Buffer::new(one);
    if !numbers.is_empty() {
        let mut product = numbers[0].1.clone();
        for (_, number) in &numbers[1..] {
            if !exact::fits(&product) || !exact::fits(number) {
                break;
            }
            product = product.multiply(number, ctx.run())?;
        }
        if exact::fits(&product) && numbers.iter().all(|(_, number)| exact::fits(number)) {
            if numbers.len() > 1 {
                changed = true;
                construction.cite("Verin.Rules.rationalMultiply");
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
            construction.cite("Verin.Rules.retainedPole");
        }
        if construction.recording() {
            cite_merge(construction, group, base, negative, sum)?;
        }
        result.push(ctx.power(base, sum)?);
        changed = true;
    }
    if result.is_empty() {
        construction.cite("Verin.Rules.emptyProduct");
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
        construction.cite("Verin.Rules.squareFactor");
        return Ok(());
    }
    if group.iter().any(|factor| factor.original == base) {
        construction.cite("Verin.Rules.mergeFactor");
    }
    if negative {
        construction.cite("Verin.Rules.negativeMergeDomain");
    } else if !facts::nonzero(ctx.facts(base)?.bits) {
        construction.cite("Verin.Rules.mergePositive");
        construction.cite("Verin.Rules.positiveSum");
        construction.cite("Verin.Rules.mergeDomain");
    }
    construction.cite("Verin.Rules.mergePowers");
    construction.cite("Verin.Rules.mergeList");
    if ctx.facts(sum)?.bits.contains(FactBits::ZERO) {
        construction.cite("Verin.Rules.cancelInverse");
    }
    Ok(())
}

/// Composition is ordered, so this path never enters scalar product rules
/// (in particular it cannot sort or combine equal factors).
#[cold]
fn compose_operators(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<RuleOutcome, Error> {
    let [first, rest @ ..] = arguments else {
        return Ok(RuleOutcome::Keep);
    };
    for &argument in arguments {
        if ctx.node_kind(argument)? != NodeKind::Operator {
            return Ok(RuleOutcome::Keep);
        }
    }
    let result = rest
        .iter()
        .try_fold(*first, |left, &right| ctx.compose_operators(left, right))?;
    Ok(RuleOutcome::Replace(result))
}
