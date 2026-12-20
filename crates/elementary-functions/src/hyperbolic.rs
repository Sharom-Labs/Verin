//! `sinh`, `cosh`, and `tanh` (`sinh/cosh`, undefined where `cosh` is
//! zero): values at zero, parity, at the logarithm of a nonzero rational
//! (`exp(log r) = r`, so `cosh(log 2) = 5/4`), and after their inverses.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, NodeView, RuleOutcome,
};

use crate::angles::{exact_imaginary_multiple, leaf, reduce};
use crate::compositions::{Outer, inverse_argument};
use crate::facts::{eligible, number};
use crate::names::Named;
use crate::parity::{negate, negative};
use crate::trigonometric::{self, Kind};

pub(crate) fn construct(
    construction: &mut Construction<'_, '_>,
    named: Named,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [argument] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let argument = *argument;
    let facts = ctx.facts(argument)?;
    if !eligible(&facts) {
        if let Some(result) = verin_core_functions::rounded_function(
            ctx,
            construction.function(),
            construction.arguments(),
        )? {
            return Ok(RuleOutcome::Replace(result));
        }
        if facts.bits.contains(verin_kernel::FactBits::HAS_INFINITY) {
            return crate::infinite::at_infinity(
                construction,
                crate::infinite::Function::Named(named),
                argument,
            );
        }
        return Ok(RuleOutcome::Keep);
    }
    if facts.bits.contains(FactBits::ZERO) {
        let (value, theorem) = match named {
            Named::Cosh => (1, "Verin.Rules.coshZero"),
            Named::Sinh => (0, "Verin.Rules.sinhZero"),
            _ => (0, "Verin.Rules.tanhZero"),
        };
        construction.cite(theorem);
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::from_i64(value))?));
    }
    let outer = match named {
        Named::Sinh => Outer::HyperbolicSine,
        Named::Cosh => Outer::HyperbolicCosine,
        _ => Outer::HyperbolicTangent,
    };
    if let Some(z) = inverse_argument(construction, outer, argument)? {
        return Ok(RuleOutcome::Replace(z));
    }
    if let Some(r) = logarithm_of_rational(ctx, argument)? {
        return at_logarithm(construction, named, &r).map(RuleOutcome::Replace);
    }
    if let Some(multiple) = exact_imaginary_multiple(ctx, argument)?
        && let Some(value) = at_imaginary_angle(construction, named, &multiple)?
    {
        return Ok(RuleOutcome::Replace(value));
    }
    if !negative(ctx, argument)? {
        return Ok(RuleOutcome::Keep);
    }
    let positive = negate(ctx, argument)?;
    let value = named.call(ctx, &[positive])?;
    Ok(RuleOutcome::Replace(match named {
        Named::Cosh => {
            construction.cite("Verin.Rules.coshNegate");
            value
        }
        Named::Sinh => {
            construction.cite("Verin.Rules.sinhNegate");
            negate(ctx, value)?
        }
        _ => {
            construction.cite("Verin.Rules.tanhNegate");
            negate(ctx, value)?
        }
    }))
}

/// Use the circular table only when it gives a value, not as a general
/// expansion of hyperbolic functions on the imaginary axis.
fn at_imaginary_angle(
    construction: &mut Construction<'_, '_>,
    named: Named,
    q: &Rational,
) -> Result<Option<Expr>, Error> {
    let (kind, period, identity, periodicity) = match named {
        Named::Sinh => (
            Kind::Sine,
            2,
            "Verin.Rules.sinhImaginary",
            "Verin.Rules.sinPeriodic",
        ),
        Named::Cosh => (
            Kind::Cosine,
            2,
            "Verin.Rules.coshImaginary",
            "Verin.Rules.cosPeriodic",
        ),
        _ => (
            Kind::Tangent,
            1,
            "Verin.Rules.tanhImaginary",
            "Verin.Rules.tanPeriodic",
        ),
    };
    let ctx = construction.ctx();
    let (reduced, removed) = reduce(ctx, q, period)?;
    if kind == Kind::Tangent
        && reduced.numerator() == &Integer::ONE
        && reduced.denominator() == &Integer::from_i64(2)
    {
        return Err(crate::guards::undefined(
            None,
            "tanh is undefined at (π/2 + kπ)i (cosh is zero there)",
        ));
    }
    let Some(value) = trigonometric::exact_reduced(construction, kind, &reduced)? else {
        return Ok(None);
    };
    construction.cite(identity);
    if !removed.is_zero() {
        construction.cite(periodicity);
    }
    if kind == Kind::Cosine {
        Ok(Some(value))
    } else {
        Ok(Some(
            ctx.multiply(crate::constants::imaginary(ctx)?, value)?,
        ))
    }
}

/// `r` when `e` is `log(r)` for an exact rational `r` (nonzero: `log(0)`
/// is never constructed).
fn logarithm_of_rational(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: &[r],
        } if function == BuiltinFunction::Log.id() => number(ctx, r),
        _ => Ok(None),
    }
}

/// `sinh(log r) = (r - 1/r)/2`, `cosh(log r) = (r + 1/r)/2`,
/// `tanh(log r) = (r² - 1)/(r² + 1)` (defined: `r² + 1 > 0`).
fn at_logarithm(
    construction: &mut Construction<'_, '_>,
    named: Named,
    r: &Rational,
) -> Result<Expr, Error> {
    let ctx = construction.ctx();
    let run = ctx.run();
    let one = Rational::from_integer(Integer::ONE);
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
    let inverse = one.divide(r, run)?;
    let value = match named {
        Named::Sinh => {
            construction.cite("Verin.Rules.sinhLog");
            r.subtract(&inverse, run)?.multiply(&half, run)?
        }
        Named::Cosh => {
            construction.cite("Verin.Rules.coshLog");
            r.add(&inverse, run)?.multiply(&half, run)?
        }
        _ => {
            construction.cite("Verin.Rules.tanhLog");
            let square = r.multiply(r, run)?;
            square
                .subtract(&one, run)?
                .divide(&square.add(&one, run)?, run)?
        }
    };
    leaf(ctx, &value)
}
