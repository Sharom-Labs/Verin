use crate::{INLINE_KEYS, KEY_START, exact, facts, finish, guards, has_duplicate, mix_key};
use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{BuiltinFunction, Construction, Ctx, Error, Expr, NodeView, RuleOutcome};

struct Term {
    original: Expr,
    coefficient: Rational,
    factors: Vec<Expr>,
}

fn split(ctx: &Ctx<'_>, expression: Expr) -> Result<Option<Term>, Error> {
    let mut term = Term {
        original: expression,
        coefficient: exact::integer(1),
        factors: Vec::new(),
    };
    let factors = match ctx.view(expression)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments,
        _ => std::slice::from_ref(&expression),
    };
    for &factor in factors {
        if let Some(number) = exact::number(ctx, factor)? {
            if !exact::fits(&number) || term.coefficient != exact::integer(1) {
                return Ok(None);
            }
            term.coefficient = number;
        } else {
            term.factors.push(factor)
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
    let mut result = Vec::new();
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
        left.factors
            .iter()
            .map(|factor| factor.to_bits())
            .cmp(right.factors.iter().map(|factor| factor.to_bits()))
    });
    let mut changed = false;
    for group in terms.chunk_by(|left, right| left.factors == right.factors) {
        ctx.check()?;
        if group.len() == 1 {
            result.push(group[0].original);
            continue;
        }
        let mut sum = group[0].coefficient.clone();
        for term in &group[1..] {
            sum = sum.add(&term.coefficient, ctx.run())?;
            if !exact::fits(&sum) {
                break;
            }
        }
        let mut factors = group[0].factors.clone();
        if !exact::fits(&sum)
            || (sum.numerator().is_zero() && !guards::preserve(construction, &factors)?)
        {
            result.extend(group.iter().map(|term| term.original));
            continue;
        }
        changed = true;
        if !sum.numerator().is_zero() {
            factors.push(exact::leaf(ctx, sum)?);
            result.push(if factors.len() == 1 {
                factors[0]
            } else {
                ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?
            });
        }
    }
    if result.is_empty() {
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
    }
    finish(&result, changed)
}
