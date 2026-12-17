use crate::buffer::Buffer;
use crate::{INLINE_KEYS, KEY_START, exact, facts, finish, guards, has_duplicate, mix_key};
use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{BuiltinFunction, Construction, Ctx, Error, Expr, NodeView, RuleOutcome};

/// A summand as coefficient times factors, read off the node without
/// copying: `single`, or `factors` minus the entry at `skip` (the
/// coefficient's place).
#[derive(Clone, Copy)]
struct Term<'w> {
    original: Expr,
    /// The numeric coefficient's node; `None` is 1.
    coefficient: Option<Expr>,
    single: Option<Expr>,
    factors: &'w [Expr],
    skip: usize,
}

const NO_SKIP: usize = usize::MAX;

impl<'w> Term<'w> {
    fn factors(&self) -> impl Iterator<Item = Expr> + '_ {
        self.single.into_iter().chain(
            self.factors
                .iter()
                .enumerate()
                .filter(|&(index, _)| index != self.skip)
                .map(|(_, &factor)| factor),
        )
    }

    fn coefficient(&self, ctx: &Ctx<'_>) -> Result<Rational, Error> {
        Ok(match self.coefficient {
            Some(number) => exact::number(ctx, number)?.unwrap_or_else(|| exact::integer(1)),
            None => exact::integer(1),
        })
    }
}

/// Splits a summand into coefficient and factors; `None` when it has two
/// numeric factors or one too large to combine. (A stored product holds at
/// most one number, never 1, so one coefficient slot suffices.)
fn split<'w>(ctx: &Ctx<'w>, expression: Expr) -> Result<Option<Term<'w>>, Error> {
    let mut term = Term {
        original: expression,
        coefficient: None,
        single: None,
        factors: &[],
        skip: NO_SKIP,
    };
    match ctx.view(expression)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            term.factors = arguments;
            for (index, &factor) in arguments.iter().enumerate() {
                if let Some((fits, _)) = exact::number_shape(ctx, factor)? {
                    if !fits || term.coefficient.is_some() {
                        return Ok(None);
                    }
                    term.coefficient = Some(factor);
                    term.skip = index;
                }
            }
        }
        NodeView::Integer(_) | NodeView::Rational(_) => {
            match exact::number_shape(ctx, expression)? {
                Some((true, _)) => term.coefficient = Some(expression),
                _ => return Ok(None),
            }
        }
        _ => {
            // The single factor is the summand itself.
            term.single = Some(expression);
        }
    }
    Ok(Some(term))
}

/// The key of `split`'s factors, without allocating: `None` exactly when
/// `split` gives `None`.
fn term_key(ctx: &Ctx<'_>, expression: Expr) -> Result<Option<u64>, Error> {
    let factors = match ctx.view(expression)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments,
        // A lone number is a coefficient with no factors.
        NodeView::Integer(value) => {
            return Ok((value.bit_length() <= exact::LIMIT).then_some(KEY_START));
        }
        NodeView::Rational(value) => {
            let size = value
                .numerator()
                .bit_length()
                .max(value.denominator().bit_length());
            return Ok((size <= exact::LIMIT).then_some(KEY_START));
        }
        _ => return Ok(Some(mix_key(KEY_START, expression.to_bits()))),
    };
    let mut key = KEY_START;
    let mut coefficient = false;
    for &factor in factors {
        match exact::number_shape(ctx, factor)? {
            Some((fits, one)) => {
                if !fits || coefficient {
                    return Ok(None);
                }
                coefficient = !one;
            }
            None => key = mix_key(key, factor.to_bits()),
        }
    }
    Ok(Some(key))
}

/// Whether two terms have equal factors: otherwise the rule changes nothing.
fn may_combine(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
    let mut inline = [0u64; INLINE_KEYS];
    let mut heap = Vec::new();
    let keys: &mut [u64] = if arguments.len() <= INLINE_KEYS {
        &mut inline
    } else {
        heap.resize(arguments.len(), 0);
        &mut heap
    };
    let mut count = 0;
    for &argument in arguments {
        if facts::eligible(&*ctx.facts(argument)?)
            && let Some(key) = term_key(ctx, argument)?
        {
            keys[count] = key;
            count += 1;
        }
    }
    Ok(has_duplicate(&mut keys[..count]))
}

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    if !may_combine(ctx, construction.arguments())? {
        return Ok(RuleOutcome::Keep);
    }
    let mut terms = Vec::new();
    let mut result: Buffer<Expr, 8> = Buffer::new(construction.arguments()[0]);
    for &argument in construction.arguments() {
        if facts::eligible(&*ctx.facts(argument)?)
            && let Some(term) = split(ctx, argument)?
        {
            terms.push(term)
        } else {
            result.push(argument)
        }
    }
    // Sort only to group equal keys. Rebuild restores kernel order.
    terms.sort_by(|left, right| {
        left.factors()
            .map(|factor| factor.to_bits())
            .cmp(right.factors().map(|factor| factor.to_bits()))
    });
    let mut changed = false;
    for group in terms.chunk_by(|left, right| left.factors().eq(right.factors())) {
        ctx.check()?;
        if group.len() == 1 {
            result.push(group[0].original);
            continue;
        }
        let mut sum = group[0].coefficient(ctx)?;
        for term in &group[1..] {
            sum = sum.add(&term.coefficient(ctx)?, ctx.run())?;
            if !exact::fits(&sum) {
                break;
            }
        }
        let mut factors: Buffer<Expr, 8> = Buffer::new(group[0].original);
        for factor in group[0].factors() {
            factors.push(factor);
        }
        if !exact::fits(&sum)
            || (sum.numerator().is_zero() && !guards::preserve(construction, factors.as_slice())?)
        {
            for term in group {
                result.push(term.original);
            }
            continue;
        }
        changed = true;
        if !factors.is_empty() {
            construction.cite("Cedar.Rules.collectTerms");
            construction.cite("Cedar.Rules.implicitCoefficient");
        }
        construction.cite("Cedar.Rules.rationalAdd");
        if sum.numerator().is_zero() {
            construction.cite("Cedar.Rules.eraseTerms");
        }
        if !sum.numerator().is_zero() {
            factors.push(exact::leaf(ctx, sum)?);
            result.push(match factors.as_slice() {
                [only] => *only,
                several => ctx.construct_builtin(BuiltinFunction::Multiply, several)?,
            });
        }
    }
    if result.is_empty() {
        construction.cite("Cedar.Rules.emptySum");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
    }
    finish(result.as_slice(), changed)
}
