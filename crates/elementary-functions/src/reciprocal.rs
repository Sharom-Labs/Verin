//! `sec`, `csc`, `cot`, `sech`, `csch`, and `coth` are spellings, like
//! `sqrt`: each constructs a power or product of the function it is the
//! reciprocal (or quotient) of, so none exists as a node and the rules of
//! `sin`, `cos`, `sinh`, `cosh` and of powers decide everything about them.
//! `cot z = cos z · (sin z)^-1`, not `(tan z)^-1`: it is defined (zero) where
//! `cos z` vanishes. At `±∞` the spelling of `coth` would be `∞ · 0`, so there
//! it is `tanh`, whose limits `±1` are their own reciprocals.

use verin_arithmetic::Integer;
use verin_kernel::{
    BuiltinFunction, ConstructRule, Construction, Ctx, Error, Expr, NodeView, RuleOutcome,
};

use crate::names::Named;

/// The reciprocal spellings and their rules.
pub(crate) const RULES: [(&str, ConstructRule); 6] = [
    ("sec", secant),
    ("csc", cosecant),
    ("cot", cotangent),
    ("sech", hyperbolic_secant),
    ("csch", hyperbolic_cosecant),
    ("coth", hyperbolic_cotangent),
];

#[derive(Clone, Copy)]
enum Base {
    Builtin(BuiltinFunction),
    Named(Named),
}

fn call(ctx: &Ctx<'_>, base: Base, argument: Expr) -> Result<Expr, Error> {
    match base {
        Base::Builtin(function) => ctx.construct_builtin(function, &[argument]),
        Base::Named(named) => named.call(ctx, &[argument]),
    }
}

/// `numerator(z) · denominator(z)^-1`, or the reciprocal alone.
fn rewrite(
    construction: &mut Construction<'_, '_>,
    numerator: Option<Base>,
    denominator: Base,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [argument] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let argument = *argument;
    let reciprocal = ctx.power(
        call(ctx, denominator, argument)?,
        ctx.integer(Integer::from_i64(-1))?,
    )?;
    Ok(RuleOutcome::Replace(match numerator {
        Some(base) => ctx.multiply(call(ctx, base, argument)?, reciprocal)?,
        None => reciprocal,
    }))
}

fn secant(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    rewrite(construction, None, Base::Builtin(BuiltinFunction::Cos))
}

fn cosecant(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    rewrite(construction, None, Base::Builtin(BuiltinFunction::Sin))
}

fn cotangent(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    rewrite(
        construction,
        Some(Base::Builtin(BuiltinFunction::Cos)),
        Base::Builtin(BuiltinFunction::Sin),
    )
}

fn hyperbolic_secant(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    rewrite(construction, None, Base::Named(Named::Cosh))
}

fn hyperbolic_cosecant(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    rewrite(construction, None, Base::Named(Named::Sinh))
}

fn hyperbolic_cotangent(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    if let [argument] = construction.arguments()
        && let NodeView::Call {
            function,
            arguments: [],
        } = ctx.view(*argument)?
        && (function == BuiltinFunction::Infinity.id()
            || function == BuiltinFunction::NegativeInfinity.id())
    {
        return Ok(RuleOutcome::Replace(Named::Tanh.call(ctx, &[*argument])?));
    }
    rewrite(
        construction,
        Some(Base::Named(Named::Cosh)),
        Base::Named(Named::Sinh),
    )
}
