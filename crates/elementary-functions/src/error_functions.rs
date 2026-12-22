//! The entire error-function family. Calls stay in their own form so
//! complementary evaluation need not subtract rounded values in Python.
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, Facts, FunctionId, Integer,
    NodeView, RuleOutcome, StandardDomain,
};

use crate::facts;

pub(super) fn zero_rule(
    c: &mut Construction<'_, '_>,
    complement: bool,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let f = ctx.facts(c.arguments()[0])?;
    if !facts::eligible(&f) || !f.bits.contains(FactBits::ZERO) {
        return Ok(RuleOutcome::Keep);
    }
    let value = ctx.integer(if complement {
        Integer::ONE
    } else {
        Integer::ZERO
    })?;
    Ok(RuleOutcome::Replace(value))
}

/// Normalize syntactic minus signs, leaving nonnegative-looking calls in
/// their own form so erfc can still choose a cancellation-free enclosure.
pub(super) fn reflection(
    c: &mut Construction<'_, '_>,
    complement: bool,
    theorem: &'static str,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let x = c.arguments()[0];
    if !facts::eligible(ctx.facts(x)?.as_ref()) {
        return Ok(RuleOutcome::Keep);
    }
    let negative_number = |x| facts::number(ctx, x).map(|q| q.is_some_and(|q| q.signum() < 0));
    let mut minus = negative_number(x)?;
    if !minus
        && let NodeView::Call {
            function,
            arguments,
        } = ctx.view(x)?
        && function == BuiltinFunction::Multiply.id()
    {
        for &a in arguments {
            if negative_number(a)? {
                minus = true;
                break;
            }
        }
    }
    if !minus {
        return Ok(RuleOutcome::Keep);
    }
    let neg = ctx.integer(Integer::from_i64(-1))?;
    let argument = ctx.multiply(neg, x)?;
    let reflected = ctx.construct(c.function(), &[argument])?;
    let odd = ctx.multiply(neg, reflected)?;
    let result = if complement {
        ctx.add(ctx.integer(Integer::from_i64(2))?, odd)?
    } else {
        odd
    };
    c.cite(theorem);
    Ok(RuleOutcome::Replace(result))
}

/// Extract one exact factor of i. Each rewrite removes a factor from the
/// argument, so the two opposite-direction connections cannot cycle.
pub(super) fn imaginary_argument(
    c: &mut Construction<'_, '_>,
    other: &'static str,
    theorem: &'static str,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let x = c.arguments()[0];
    if !facts::eligible(ctx.facts(x)?.as_ref()) {
        return Ok(RuleOutcome::Keep);
    }
    let unit = crate::constants::imaginary(ctx)?;
    let rest = if x == unit {
        ctx.integer(Integer::ONE)?
    } else if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(x)?
        && function == BuiltinFunction::Multiply.id()
        && let Some(index) = arguments.iter().position(|&arg| arg == unit)
    {
        let mut factors = arguments.to_vec();
        factors.remove(index);
        ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?
    } else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(head) = ctx.registry().function(other) else {
        return Ok(RuleOutcome::Keep);
    };
    let rotated = ctx.construct(head, &[rest])?;
    c.cite(theorem);
    Ok(RuleOutcome::Replace(ctx.multiply(unit, rotated)?))
}

pub(super) fn infer(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let Ok(f) = ctx.facts(args[0]) else {
        return Facts::default();
    };
    let markers = f.bits.0 & facts::MARKERS;
    if !facts::eligible(&f) {
        return Facts {
            bits: FactBits(markers),
            ..Default::default()
        };
    }
    facts::with_bits(
        if facts::real(&f) {
            StandardDomain::REALS
        } else {
            0
        },
        markers,
    )
}
