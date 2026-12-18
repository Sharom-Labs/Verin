//! Powers of -1: rational exponents reduce to `±(-1)^f` with `0 < f < 1`,
//! and towers over a reduced power of -1 multiply their exponents.

use crate::{exact, facts};
use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction, Construction, Ctx, Error, Expr, NodeView, RuleOutcome};

/// `(-1)^r` for a nonintegral rational `r = n + f`, `n = floor(r)`, `0 < f < 1`:
/// the principal value is `exp(iπr)`, so `(-1)^r = (-1)^n (-1)^f`. The
/// canonical form is `(-1)^f` for even `n` and `-(-1)^f` for odd `n`; `f`
/// lies in `(0, 1)`, so `I = (-1)^(1/2)` and `-I = -(-1)^(1/2)`. Distinct
/// canonical forms have distinct values (`Verin.Rules.minusOneCanonical`).
pub fn reduce(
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
        construction.cite("Verin.Rules.evenShiftMinusOne");
        power
    } else {
        construction.cite("Verin.Rules.oddShiftMinusOne");
        ctx.multiply(base, power)?
    }))
}

/// `((-1)^f)^b → (-1)^(f b)` for rational `f ∈ (-1, 1]` and any `b`: then
/// `log((-1)^f) = iπf` lies in the principal strip, so no turn is lost.
/// Also `(-(-1)^f)^b → (-1)^((f - 1) b)` for `f ∈ (0, 2]` and nonintegral
/// `b` (integral `b` distributes over the product instead). `None` when
/// `base` is neither form.
pub fn tower(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    exponent: Expr,
) -> Result<Option<RuleOutcome>, Error> {
    let ctx = construction.ctx();
    let run = ctx.run();
    let (inner, theorem) = match ctx.view(base)? {
        NodeView::Call {
            function,
            arguments: &[minus_one, inner],
        } if function == BuiltinFunction::Power.id() && is_minus_one(ctx, minus_one)? => {
            let Some(inner) = exact::number(ctx, inner)? else {
                return Ok(None);
            };
            if inner <= exact::integer(-1) || inner > exact::integer(1) {
                return Ok(None);
            }
            (inner, "Verin.Rules.reducedMinusOneTower")
        }
        NodeView::Call {
            function,
            arguments: &[sign, power],
        } if function == BuiltinFunction::Multiply.id()
            && is_minus_one(ctx, sign)?
            && !facts::integral(&*ctx.facts(exponent)?) =>
        {
            let NodeView::Call {
                function,
                arguments: &[minus_one, inner],
            } = ctx.view(power)?
            else {
                return Ok(None);
            };
            if function != BuiltinFunction::Power.id() || !is_minus_one(ctx, minus_one)? {
                return Ok(None);
            }
            let Some(inner) = exact::number(ctx, inner)? else {
                return Ok(None);
            };
            if inner.numerator().signum() <= 0 || inner > exact::integer(2) {
                return Ok(None);
            }
            (
                inner.subtract(&exact::integer(1), run)?,
                "Verin.Rules.negatedMinusOneTower",
            )
        }
        _ => return Ok(None),
    };
    construction.cite(theorem);
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let combined = ctx.multiply(exact::leaf(ctx, inner)?, exponent)?;
    Ok(Some(RuleOutcome::Replace(ctx.power(minus_one, combined)?)))
}

fn is_minus_one(ctx: &Ctx<'_>, expression: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(expression)?, NodeView::Integer(value) if value.to_i64() == Some(-1)))
}
