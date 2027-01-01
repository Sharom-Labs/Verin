//! Exact factorials and cancellation before expanding their compact forms.

use crate::exact;
use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    Construction, Ctx, Decorations, DomainFact, Error, ErrorKind, Expr, FactBits, Facts,
    FunctionDescriptor, FunctionId, FunctionProperties, NodeView, PropertyValue, RegistrationError,
    RegistryBuilder, RuleOutcome, StandardDomain, Value,
};

const NAME: &str = "factorial";
const SEMANTICS: &str = "verin.exact_factorial";
const SHORT_GAP: i64 = 32;

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let key = builder.property_key(SEMANTICS);
    let id = builder.function(FunctionDescriptor {
        name: NAME.into(),
        arity: Some(1),
        decorations: Decorations::default(),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: Some(facts),
    })?;
    builder.function_property(id, key, PropertyValue::Flag(true))?;
    let defined_where = builder.property_key(crate::DEFINED_WHERE_NONZERO);
    builder.function_property(
        id,
        defined_where,
        PropertyValue::Native(nonzero_where_defined),
    )
}

/// The [`DEFINED_WHERE_NONZERO`](crate::DEFINED_WHERE_NONZERO) hook: a
/// natural number has a factorial. Nothing is said about other arguments.
fn nonzero_where_defined(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let &[Value::Expr(n)] = arguments else {
        return Ok(Value::Nothing);
    };
    let known = ctx.facts(n)?;
    let natural = crate::facts::integral(&known) && known.bits.contains(FactBits::NONNEGATIVE);
    Ok(if natural {
        Value::Expr(ctx.integer(Integer::ONE)?)
    } else {
        Value::Nothing
    })
}

pub(crate) fn is_factorial(ctx: &Ctx<'_>, head: FunctionId) -> bool {
    ctx.registry()
        .property_key(SEMANTICS)
        .is_some_and(|key| matches!(ctx.property(head, key), Some(PropertyValue::Flag(true))))
}

fn facts(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    if matches!(args, [arg] if matches!(ctx.view(*arg), Ok(NodeView::Integer(n)) if !n.is_negative()))
    {
        Facts {
            domain: DomainFact {
                standard: StandardDomain(StandardDomain::FINITE),
                ..Default::default()
            },
            bits: FactBits(
                FactBits::SCALAR | FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE,
            ),
            ..Default::default()
        }
    } else {
        Facts::default()
    }
}

fn construct(rule: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = rule.ctx();
    let [arg] = rule.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let NodeView::Integer(n) = ctx.view(*arg)? else {
        return Ok(RuleOutcome::Keep);
    };
    if n.is_negative() {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "factorial needs a nonnegative integer",
        ));
    }
    // For n > 2500 the last 1250 factors alone use more than 10,000 bits.
    let Some(n) = n.to_i64().filter(|&n| n <= 2500) else {
        return Ok(RuleOutcome::Keep);
    };
    let value = product(ctx, 2, n)?;
    if value.bit_length() > exact::LIMIT {
        return Ok(RuleOutcome::Keep);
    }
    Ok(RuleOutcome::Replace(ctx.integer(value)?))
}

pub(crate) fn product(ctx: &Ctx<'_>, from: i64, to: i64) -> Result<Integer, Error> {
    ctx.check()?;
    if from > to {
        return Ok(Integer::ONE);
    }
    if from == to {
        return Ok(Integer::from_i64(from));
    }
    let middle = from + (to - from) / 2;
    Ok(product(ctx, from, middle)?.multiply(&product(ctx, middle + 1, to)?, ctx.run())?)
}

fn argument<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<&'w Integer>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [arg],
        } if is_factorial(ctx, function) => match ctx.view(*arg)? {
            NodeView::Integer(n) if !n.is_negative() => Some(n),
            _ => None,
        },
        _ => None,
    })
}

/// Replace n!/m! by the short rising product or its reciprocal. The
/// arguments are proven nonnegative integers, so neither factor is zero.
pub(crate) fn cancel_pair(ctx: &Ctx<'_>, args: &[Expr]) -> Result<Option<RuleOutcome>, Error> {
    use verin_kernel::BuiltinFunction::Power;
    for (j, &factor) in args.iter().enumerate() {
        let NodeView::Call {
            function,
            arguments: [base, index],
        } = ctx.view(factor)?
        else {
            continue;
        };
        if function != Power.id()
            || !matches!(ctx.view(*index)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
        {
            continue;
        }
        let Some(m) = argument(ctx, *base)? else {
            continue;
        };
        for (i, &other) in args.iter().enumerate() {
            let Some(n) = argument(ctx, other)? else {
                continue;
            };
            let (lo, hi) = if n < m { (n, m) } else { (m, n) };
            let Some(gap) = hi
                .subtract(lo)
                .to_i64()
                .filter(|&d| (1..=SHORT_GAP).contains(&d))
            else {
                continue;
            };
            if hi.bit_length() > exact::LIMIT {
                continue;
            }
            let mut value = Integer::ONE;
            for step in 1..=gap {
                value = value.multiply(&lo.add(&Integer::from_i64(step)), ctx.run())?;
                if value.bit_length() > exact::LIMIT {
                    break;
                }
            }
            if value.bit_length() > exact::LIMIT {
                continue;
            }
            let result = if n < m {
                let fraction = Rational::from_integer(value).reciprocal()?;
                ctx.rational(fraction)?
            } else {
                ctx.integer(value)?
            };
            let mut remaining = vec![result];
            remaining.extend(
                args.iter()
                    .copied()
                    .enumerate()
                    .filter_map(|(k, e)| (k != i && k != j).then_some(e)),
            );
            return crate::finish(&remaining, true).map(Some);
        }
    }
    Ok(None)
}
