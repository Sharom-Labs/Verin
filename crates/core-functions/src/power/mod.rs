mod minus_one;
mod negative;
pub mod radical;

use crate::{exact, facts, guards};
use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, FunctionId, NodeView, PropertyValue,
    RuleOutcome,
};

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [base, exponent] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let (base, exponent) = (*base, *exponent);
    // Views borrow the stored numbers: nothing is cloned on the common path.
    let base_view = ctx.view(base)?;
    if let NodeView::Call {
        function,
        arguments: [],
    } = base_view
        && exponential_base(ctx, function)
    {
        construction.cite("Verin.Rules.eulerPower");
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Exp, &[exponent])?,
        ));
    }
    let source = ctx.facts(base)?;
    let index = ctx.facts(exponent)?;
    if !facts::eligible(&source) || !facts::eligible(&index) {
        if scalar_notation(ctx, &base_view, &source)
            && matches!(ctx.view(exponent)?, NodeView::Integer(one) if *one == Integer::ONE)
        {
            construction.cite("Verin.Rules.exponentOne");
            return Ok(RuleOutcome::Replace(base));
        }
        if let Some(result) = crate::rounded::arithmetic(ctx, "power", construction.arguments())? {
            return Ok(RuleOutcome::Replace(result));
        }
        if (source.bits.0 | index.bits.0) & FactBits::HAS_INFINITY != 0 {
            return crate::infinite::power(construction, base, exponent);
        }
        return Ok(RuleOutcome::Keep);
    }
    if matches!(ctx.view(exponent)?, NodeView::Integer(one) if *one == Integer::ONE) {
        construction.cite("Verin.Rules.exponentOne");
        return Ok(RuleOutcome::Replace(base));
    }
    // The empty product is one even at zero. A pole inside an erased
    // argument still matters, e.g. (1/x)^0 requires x != 0.
    if index.bits.contains(FactBits::ZERO) {
        if guards::preserve(construction, &[base, exponent])? {
            construction.cite("Verin.Rules.exponentZero");
            construction.cite("Verin.Rules.zeroExponentValue");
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
            construction.cite("Verin.Rules.baseZero");
            construction.cite("Verin.Rules.positiveDomain");
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    let exponent_view = ctx.view(exponent)?;
    if matches!(base_view, NodeView::Integer(one) if *one == Integer::ONE) {
        return Ok(if guards::preserve(construction, &[exponent])? {
            construction.cite("Verin.Rules.baseOne");
            RuleOutcome::Replace(base)
        } else {
            RuleOutcome::Keep
        });
    }
    let fraction = match exponent_view {
        NodeView::Rational(number) if !number.is_integer() => Some(number),
        _ => None,
    };
    let base_number = matches!(base_view, NodeView::Integer(_) | NodeView::Rational(_));
    if base_number && let Some(number) = fraction {
        return fractional_power(construction, base, exponent, number);
    }
    if base_number && let NodeView::Integer(_) = exponent_view {
        return integer_power(construction, base, exponent);
    }
    if fraction.is_some() && facts::real(&source) && facts::nonpositive(source.bits) {
        let magnitude = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, base)?;
        return negative::split(construction, base, magnitude, exponent);
    }
    if let Some(outcome) = minus_one::tower(construction, base, exponent)? {
        return Ok(outcome);
    }
    let NodeView::Call {
        function,
        arguments,
    } = base_view
    else {
        return Ok(RuleOutcome::Keep);
    };
    if function == BuiltinFunction::Multiply.id() && facts::integral(&index) {
        let mut factors = Vec::with_capacity(arguments.len());
        for &factor in arguments {
            factors.push(ctx.power(factor, exponent)?)
        }
        construction.cite("Verin.Rules.distributePower");
        construction.cite("Verin.Rules.distributionDomain");
        construction.cite("Verin.Rules.integerDomain");
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
        ));
    }
    if function == BuiltinFunction::Multiply.id()
        && let Some(number) = fraction
        && let Some(outcome) = radical::distribute(construction, arguments, number)?
    {
        return Ok(outcome);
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
        let integral = facts::integral(&index);
        if !facts::nonzero(inner) {
            if first.bits.contains(FactBits::NEGATIVE) {
                guards::require_nonzero(construction, arguments[0])?;
                construction.cite(if integral {
                    "Verin.Rules.integerTower"
                } else {
                    "Verin.Rules.guardedRealTower"
                });
                construction.cite("Verin.Rules.retainedPole");
            } else if !first.bits.contains(FactBits::POSITIVE) || !facts::real(&index) {
                // At zero we only rely on the sign law for real exponents.
                return Ok(RuleOutcome::Keep);
            } else {
                construction.cite(if integral {
                    "Verin.Rules.positiveIntegerTower"
                } else {
                    "Verin.Rules.nonnegativeTower"
                });
                construction.cite("Verin.Rules.towerDomain");
            }
        } else {
            construction.cite(if integral {
                "Verin.Rules.integerTower"
            } else {
                "Verin.Rules.positiveTower"
            });
        }
        let combined = ctx.multiply(arguments[1], exponent)?;
        return Ok(RuleOutcome::Replace(ctx.power(arguments[0], combined)?));
    }
    Ok(RuleOutcome::Keep)
}

/// Whether the nullary `function` is `E` (its owner sets
/// [`EXPONENTIAL_BASE`](crate::EXPONENTIAL_BASE)).
/// A numerical head is scalar even when its facts cannot establish a
/// finite value at symbolic arguments. This exception does not treat a
/// set such as `Reals` (whose first Cartesian power is a vector domain)
/// or a container as a scalar.
fn scalar_notation(ctx: &Ctx<'_>, base: &NodeView<'_>, source: &verin_kernel::Facts) -> bool {
    let NodeView::Call { function, .. } = base else {
        return false;
    };
    source.domain.shape.is_none()
        && !source
            .bits
            .contains(FactBits::HAS_HOLD | FactBits::HAS_PENDING | FactBits::HAS_PATTERN_VARIABLE)
        && (crate::factorial::is_factorial(ctx, *function)
            || ctx
                .registry()
                .property_key("point_enclosure")
                .is_some_and(|key| {
                    matches!(ctx.property(*function, key), Some(PropertyValue::Native(_)))
                }))
}

fn exponential_base(ctx: &Ctx<'_>, function: FunctionId) -> bool {
    ctx.registry()
        .property_key(crate::EXPONENTIAL_BASE)
        .is_some_and(|key| matches!(ctx.property(function, key), Some(PropertyValue::Flag(true))))
}

/// `r^a` for an exact number `r ≠ 0, 1` and a nonintegral rational `a`.
fn fractional_power(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    exponent: Expr,
    number: &Rational,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let Some(value) = exact::number(ctx, base)? else {
        return Ok(RuleOutcome::Keep);
    };
    if value == exact::integer(-1) {
        return minus_one::reduce(construction, base, number);
    }
    if value.numerator().signum() < 0 {
        let magnitude = exact::leaf(ctx, value.negate())?;
        return negative::split(construction, base, magnitude, exponent);
    }
    radical::power(construction, value, number.clone())
}

/// `r^n` for an exact number `r ≠ 0, 1` and an integer `n`.
fn integer_power(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    exponent: Expr,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let (Some(value), Some(number)) = (exact::number(ctx, base)?, exact::number(ctx, exponent)?)
    else {
        return Ok(RuleOutcome::Keep);
    };
    let theorem = construction
        .recording()
        .then(|| exact_power_theorem(&value, &number));
    Ok(match exact::power(ctx, value, &number)? {
        Some(result) => {
            if let Some(theorem) = theorem {
                construction.cite(theorem);
            }
            RuleOutcome::Replace(result)
        }
        None => RuleOutcome::Keep,
    })
}

/// The theorem behind folding `value^number` for exact numbers.
fn exact_power_theorem(value: &Rational, number: &Rational) -> &'static str {
    if *value == exact::integer(-1) {
        return match number.numerator().to_i64() {
            Some(n) if n % 2 == 0 => "Verin.Rules.evenMinusOne",
            Some(_) => "Verin.Rules.oddMinusOne",
            None => "Verin.Rules.rationalPower",
        };
    }
    "Verin.Rules.rationalPower"
}
