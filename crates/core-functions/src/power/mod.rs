use crate::{exact, facts, guards};
use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{BuiltinFunction, Construction, Error, Expr, FactBits, NodeView, RuleOutcome};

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
        construction.cite("Cedar.Rules.exponentOne");
        return Ok(RuleOutcome::Replace(base));
    }
    // The empty product is one even at zero. A pole inside an erased
    // argument still matters, e.g. (1/x)^0 requires x != 0.
    if index.bits.contains(FactBits::ZERO) {
        if guards::preserve(construction, &[base, exponent])? {
            construction.cite("Cedar.Rules.exponentZero");
            construction.cite("Cedar.Rules.zeroExponentValue");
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
            construction.cite("Cedar.Rules.baseZero");
            construction.cite("Cedar.Rules.positiveDomain");
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
        }
        return Ok(RuleOutcome::Keep);
    }
    let value = exact::number(ctx, base)?;
    let number = exact::number(ctx, exponent)?;
    if value.as_ref() == Some(&exact::integer(1)) {
        return Ok(if guards::preserve(construction, &[exponent])? {
            construction.cite("Cedar.Rules.baseOne");
            RuleOutcome::Replace(base)
        } else {
            RuleOutcome::Keep
        });
    }
    if let (Some(value), Some(number)) = (value, number) {
        if value == exact::integer(-1) && !number.is_integer() {
            return minus_one_power(construction, base, &number);
        }
        let theorem = construction
            .recording()
            .then(|| exact_power_theorem(&value, &number));
        return Ok(match exact::power(ctx, value, &number)? {
            Some(result) => {
                if let Some(theorem) = theorem {
                    construction.cite(theorem);
                }
                RuleOutcome::Replace(result)
            }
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
        construction.cite("Cedar.Rules.distributePower");
        construction.cite("Cedar.Rules.distributionDomain");
        construction.cite("Cedar.Rules.integerDomain");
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
        let integral = facts::integral(&index);
        if !facts::nonzero(inner) {
            if first.bits.contains(FactBits::NEGATIVE) {
                guards::require_nonzero(construction, arguments[0])?;
                construction.cite(if integral {
                    "Cedar.Rules.integerTower"
                } else {
                    "Cedar.Rules.guardedRealTower"
                });
                construction.cite("Cedar.Rules.retainedPole");
            } else if !first.bits.contains(FactBits::POSITIVE) || !facts::real(&index) {
                // At zero we only rely on the sign law for real exponents.
                return Ok(RuleOutcome::Keep);
            } else {
                construction.cite(if integral {
                    "Cedar.Rules.positiveIntegerTower"
                } else {
                    "Cedar.Rules.nonnegativeTower"
                });
                construction.cite("Cedar.Rules.towerDomain");
            }
        } else {
            construction.cite(if integral {
                "Cedar.Rules.integerTower"
            } else {
                "Cedar.Rules.positiveTower"
            });
        }
        let combined = ctx.multiply(arguments[1], exponent)?;
        return Ok(RuleOutcome::Replace(ctx.power(arguments[0], combined)?));
    }
    Ok(RuleOutcome::Keep)
}

/// `(-1)^r` for a nonintegral rational `r = n + f`, `n = floor(r)`, `0 < f < 1`:
/// the principal value is `exp(iπr)`, so `(-1)^r = (-1)^n (-1)^f`. The
/// canonical form is `(-1)^f` for even `n` and `-(-1)^f` for odd `n`; `f`
/// lies in `(0, 1)`, so `I = (-1)^(1/2)` and `-I = -(-1)^(1/2)`. Distinct
/// canonical forms have distinct values (`Cedar.Rules.minusOneCanonical`).
fn minus_one_power(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    number: &Rational,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let (whole, remainder) = number
        .numerator()
        .divide_floor(number.denominator(), ctx.run())?;
    if whole.is_zero() {
        return Ok(RuleOutcome::Keep);
    }
    let fraction = Rational::new(remainder, number.denominator().clone(), ctx.run())?;
    let power = ctx.power(base, ctx.rational(fraction)?)?;
    Ok(RuleOutcome::Replace(if exact::even(ctx, &whole)? {
        construction.cite("Cedar.Rules.evenShiftMinusOne");
        power
    } else {
        construction.cite("Cedar.Rules.oddShiftMinusOne");
        ctx.multiply(base, power)?
    }))
}

/// The theorem behind folding `value^number` for exact numbers.
fn exact_power_theorem(value: &Rational, number: &Rational) -> &'static str {
    if !number.is_integer() {
        return "Cedar.Rules.rationalRoot";
    }
    if *value == exact::integer(-1) {
        return match number.numerator().to_i64() {
            Some(n) if n % 2 == 0 => "Cedar.Rules.evenMinusOne",
            Some(_) => "Cedar.Rules.oddMinusOne",
            None => "Cedar.Rules.rationalPower",
        };
    }
    "Cedar.Rules.rationalPower"
}
