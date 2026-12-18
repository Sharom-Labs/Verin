//! `pi`, `E`, and `I`: recognizing and building them, and their facts.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, FunctionId,
    NodeView, RuleOutcome, StandardDomain,
};

pub(crate) const PI: &str = "pi";
pub(crate) const EULER: &str = "E";
pub(crate) const IMAGINARY_UNIT: &str = "I";

/// The positive real constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Constant {
    Pi,
    Euler,
}

/// Which constant `e` is, if any: a nullary call of the undecorated
/// function named `pi` or `E` (named functions have identity by name).
pub(crate) fn constant(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Constant>, Error> {
    let NodeView::Call {
        function,
        arguments: [],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let Some(descriptor) = ctx.registry().function_descriptor(function) else {
        return Ok(None);
    };
    if !descriptor.decorations.is_empty() {
        return Ok(None);
    }
    Ok(match descriptor.name.as_str() {
        PI => Some(Constant::Pi),
        EULER => Some(Constant::Euler),
        _ => None,
    })
}

pub(crate) fn is_pi(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(constant(ctx, e)? == Some(Constant::Pi))
}

/// Whether `e` is `(-1)^(1/2)`, the imaginary unit.
pub(crate) fn is_imaginary_unit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if function != BuiltinFunction::Power.id() {
        return Ok(false);
    }
    let minus_one = matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1));
    let half = matches!(ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2));
    Ok(minus_one && half)
}

fn registered(ctx: &Ctx<'_>, name: &str) -> Result<FunctionId, Error> {
    ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!(
                "internal error: the constant '{name}' is not registered; please report this bug"
            ),
        )
    })
}

pub(crate) fn pi(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.construct(registered(ctx, PI)?, &[])
}

pub(crate) fn euler(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.construct(registered(ctx, EULER)?, &[])
}

/// `(-1)^(1/2)`.
pub(crate) fn imaginary(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
    ctx.power(ctx.integer(Integer::from_i64(-1))?, ctx.rational(half)?)
}

/// `I` is `(-1)^(1/2)`, Mathlib's `Complex.I`.
pub(crate) fn imaginary_unit(
    construction: &mut Construction<'_, '_>,
) -> Result<RuleOutcome, Error> {
    construction.cite("Verin.Rules.imaginaryUnit");
    Ok(RuleOutcome::Replace(imaginary(construction.ctx())?))
}

/// `pi` and `E` are positive reals.
pub(crate) fn facts(_ctx: &Ctx<'_>, _function: FunctionId, _arguments: &[Expr]) -> Facts {
    let mut facts = Facts::default();
    facts.domain.standard = StandardDomain(StandardDomain::REALS | StandardDomain::COMPLEXES);
    facts.bits =
        FactBits(FactBits::SCALAR | FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE);
    facts
}
