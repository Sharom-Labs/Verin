//! `sin`, `cos`, and `tan`: exact values at special angles, parity, and
//! periodicity (`2π` for `sin` and `cos`, `π` for `tan`).

mod values;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, FunctionId, RuleOutcome,
};

use crate::angles::{Angle, rebuild, reduce, split};
use crate::compositions::{Outer, inverse_argument};
use crate::facts::eligible;
use crate::parity::{negate, negative};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Sine,
    Cosine,
    Tangent,
}

impl Kind {
    fn of(function: FunctionId) -> Option<Kind> {
        if function == BuiltinFunction::Sin.id() {
            Some(Kind::Sine)
        } else if function == BuiltinFunction::Cos.id() {
            Some(Kind::Cosine)
        } else if function == BuiltinFunction::Tan.id() {
            Some(Kind::Tangent)
        } else {
            None
        }
    }

    fn function(self) -> BuiltinFunction {
        match self {
            Kind::Sine => BuiltinFunction::Sin,
            Kind::Cosine => BuiltinFunction::Cos,
            Kind::Tangent => BuiltinFunction::Tan,
        }
    }

    /// The period, in units of `π`.
    fn period(self) -> i64 {
        if self == Kind::Tangent { 1 } else { 2 }
    }

    fn odd(self) -> bool {
        self != Kind::Cosine
    }
}

pub(crate) fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let (Some(kind), [argument]) = (Kind::of(construction.function()), construction.arguments())
    else {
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
                crate::infinite::Function::Circular,
                argument,
            );
        }
        return Ok(RuleOutcome::Keep);
    }
    let outer = match kind {
        Kind::Sine => Outer::Sine,
        Kind::Cosine => Outer::Cosine,
        Kind::Tangent => Outer::Tangent,
    };
    if let Some(z) = inverse_argument(construction, outer, argument)? {
        return Ok(RuleOutcome::Replace(z));
    }
    if facts.bits.contains(FactBits::ZERO) {
        return Ok(match values::value(construction, kind, &zero())? {
            Some(value) => RuleOutcome::Replace(value),
            None => RuleOutcome::Keep,
        });
    }
    let angle = split(ctx, argument, false, kind.period())?;
    if (angle.found || angle.dropped)
        && let Some(outcome) = periodic(construction, kind, angle)?
    {
        return Ok(outcome);
    }
    parity(construction, kind, argument)
}

fn zero() -> Rational {
    Rational::from_integer(Integer::ZERO)
}

fn call(ctx: &Ctx<'_>, kind: Kind, argument: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(kind.function(), &[argument])
}

/// Removes whole periods; at a pure multiple of `π`, looks up the table.
fn periodic(
    construction: &mut Construction<'_, '_>,
    kind: Kind,
    angle: Angle,
) -> Result<Option<RuleOutcome>, Error> {
    let ctx = construction.ctx();
    let (multiple, periods) = reduce(ctx, &angle.multiple, kind.period())?;
    let shifted = angle.dropped || !periods.is_zero();
    if shifted {
        construction.cite(match kind {
            Kind::Sine => "Verin.Rules.sinPeriodic",
            Kind::Cosine => "Verin.Rules.cosPeriodic",
            Kind::Tangent => "Verin.Rules.tanPeriodic",
        });
        if angle.dropped {
            construction.cite("Verin.Rules.integerMultiply");
        }
    }
    if !angle.rest.is_empty() {
        let rest = ctx.construct_builtin(BuiltinFunction::Add, &angle.rest)?;
        if multiple.is_zero() {
            return Ok(Some(RuleOutcome::Replace(call(ctx, kind, rest)?)));
        }
        if kind != Kind::Tangent && multiple == Rational::from_integer(Integer::ONE) {
            construction.cite(if kind == Kind::Sine {
                "Verin.Rules.sinAntiperiodic"
            } else {
                "Verin.Rules.cosAntiperiodic"
            });
            return Ok(Some(RuleOutcome::Replace(negate(
                ctx,
                call(ctx, kind, rest)?,
            )?)));
        }
        if !shifted {
            return Ok(None);
        }
        let argument = rebuild(ctx, &multiple, &angle.rest, false)?;
        return Ok(Some(RuleOutcome::Replace(call(ctx, kind, argument)?)));
    }
    if multiple.signum() < 0 {
        // Parity, then the table on the positive angle.
        let positive = rebuild(ctx, &multiple.negate(), &[], false)?;
        return Ok(Some(odd_or_even(construction, kind, positive)?));
    }
    if let Some(value) = values::value(construction, kind, &multiple)? {
        return Ok(Some(RuleOutcome::Replace(value)));
    }
    if !shifted {
        return Ok(None);
    }
    let argument = rebuild(ctx, &multiple, &[], false)?;
    Ok(Some(RuleOutcome::Replace(call(ctx, kind, argument)?)))
}

/// The existing circular table on a reduced signed angle. `None` does
/// not construct a circular call, so another head can keep its own form.
pub(crate) fn exact_reduced(
    construction: &mut Construction<'_, '_>,
    kind: Kind,
    multiple: &Rational,
) -> Result<Option<Expr>, Error> {
    if multiple.signum() >= 0 {
        return values::value(construction, kind, multiple);
    }
    let Some(value) = values::value(construction, kind, &multiple.negate())? else {
        return Ok(None);
    };
    construction.cite(match kind {
        Kind::Sine => "Verin.Rules.sinNegate",
        Kind::Cosine => "Verin.Rules.cosNegate",
        Kind::Tangent => "Verin.Rules.tanNegate",
    });
    if kind.odd() {
        Ok(Some(negate(construction.ctx(), value)?))
    } else {
        Ok(Some(value))
    }
}

/// `f(-x) = ±f(x)` when the argument is a negative number or a product
/// with a negative coefficient.
fn parity(
    construction: &mut Construction<'_, '_>,
    kind: Kind,
    argument: Expr,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    if !negative(ctx, argument)? {
        return Ok(RuleOutcome::Keep);
    }
    let positive = negate(ctx, argument)?;
    odd_or_even(construction, kind, positive)
}

/// `f(-positive)` as `±f(positive)`.
fn odd_or_even(
    construction: &mut Construction<'_, '_>,
    kind: Kind,
    positive: Expr,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    construction.cite(match kind {
        Kind::Sine => "Verin.Rules.sinNegate",
        Kind::Cosine => "Verin.Rules.cosNegate",
        Kind::Tangent => "Verin.Rules.tanNegate",
    });
    let value = call(ctx, kind, positive)?;
    Ok(RuleOutcome::Replace(if kind.odd() {
        negate(ctx, value)?
    } else {
        value
    }))
}
