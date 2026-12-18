//! Elementary functions at an infinite argument: the limit along the real
//! axis (at `±∞`) where it is a value of the extended reals, `Undefined`
//! where the function has no limit there, and the call kept otherwise.
//!
//! | Call | Result | Lean |
//! |---|---|---|
//! | `exp(∞)`, `exp(-∞)` | `∞`, `0` | `expInfinity`, `expNegativeInfinity` |
//! | `log(∞)` | `∞` | `logInfinity` |
//! | `sin`, `cos`, `tan` at `±∞` | `Undefined` (oscillates) | `MustFail.sineAtInfinity` |
//! | `sin`, `cos`, `tan`, `exp` at `complex_infinity` | `Undefined` (no limit) | `MustFail.sineAtInfinity` |
//! | `arctan(±∞)` | `±π/2` | `arctanInfinity`, `arctanNegativeInfinity` |
//! | `tanh(±∞)` | `±1` | `tanhInfinity`, `tanhNegativeInfinity` |
//! | `sinh(±∞)` | `±∞` | `sinhInfinity`, `sinhNegativeInfinity` |
//! | `cosh(±∞)` | `∞` | `coshInfinity`, `coshNegativeInfinity` |
//! | `abs` of any infinity | `∞` | `magnitudeInfinity` |
//! | anything else (`log(-∞)`, `arcsin(∞)`, `real_part(∞)`) | kept, with no facts | — |
//!
//! A kept call has no facts (its argument has no finite domain), so no
//! rule ever reads a finite claim off it.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction, Construction, Error, Expr, NodeView, RuleOutcome};

use crate::constants::pi;
use crate::guards::undefined;
use crate::names::Named;

/// The function being constructed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Function {
    Exp,
    Log,
    /// `sin`, `cos`, or `tan`.
    Circular,
    Named(Named),
    Magnitude,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Infinite {
    Positive,
    Negative,
    Complex,
}

fn infinite(construction: &Construction<'_, '_>, e: Expr) -> Result<Option<Infinite>, Error> {
    let NodeView::Call {
        function,
        arguments: [],
    } = construction.ctx().view(e)?
    else {
        return Ok(None);
    };
    Ok(if function == BuiltinFunction::Infinity.id() {
        Some(Infinite::Positive)
    } else if function == BuiltinFunction::NegativeInfinity.id() {
        Some(Infinite::Negative)
    } else if function == BuiltinFunction::ComplexInfinity.id() {
        Some(Infinite::Complex)
    } else {
        None
    })
}

/// The rule for `function(argument)` when the argument contains an
/// infinity (the construction rules' ineligible branch).
#[cold]
#[inline(never)]
pub(crate) fn at_infinity(
    construction: &mut Construction<'_, '_>,
    function: Function,
    argument: Expr,
) -> Result<RuleOutcome, Error> {
    let Some(point) = infinite(construction, argument)? else {
        return Ok(RuleOutcome::Keep);
    };
    let ctx = construction.ctx();
    let infinity = |which: BuiltinFunction| ctx.construct_builtin(which, &[]);
    let (theorem, value) = match (function, point) {
        (Function::Exp, Infinite::Positive) => (
            "Verin.Rules.expInfinity",
            infinity(BuiltinFunction::Infinity)?,
        ),
        (Function::Exp, Infinite::Negative) => (
            "Verin.Rules.expNegativeInfinity",
            ctx.integer(Integer::ZERO)?,
        ),
        (Function::Exp | Function::Circular, Infinite::Complex) => {
            return Err(undefined(
                None,
                "the function has no limit at complex_infinity, so its value there is undefined",
            ));
        }
        (Function::Circular, _) => {
            return Err(undefined(
                None,
                "sin, cos, and tan oscillate without a limit at an infinity, so their value there is undefined",
            ));
        }
        (Function::Log, Infinite::Positive) => ("Verin.Rules.logInfinity", argument),
        (Function::Magnitude, _) => (
            "Verin.Rules.magnitudeInfinity",
            infinity(BuiltinFunction::Infinity)?,
        ),
        (Function::Named(Named::Arctan), Infinite::Positive | Infinite::Negative) => {
            let half = Rational::new(
                Integer::from_i64(if point == Infinite::Positive { 1 } else { -1 }),
                Integer::from_i64(2),
                ctx.run(),
            )?;
            let theorem = if point == Infinite::Positive {
                "Verin.Rules.arctanInfinity"
            } else {
                "Verin.Rules.arctanNegativeInfinity"
            };
            (theorem, ctx.multiply(ctx.rational(half)?, pi(ctx)?)?)
        }
        (Function::Named(Named::Tanh), Infinite::Positive) => {
            ("Verin.Rules.tanhInfinity", ctx.integer(Integer::ONE)?)
        }
        (Function::Named(Named::Tanh), Infinite::Negative) => (
            "Verin.Rules.tanhNegativeInfinity",
            ctx.integer(Integer::from_i64(-1))?,
        ),
        (Function::Named(Named::Sinh), Infinite::Positive) => {
            ("Verin.Rules.sinhInfinity", argument)
        }
        (Function::Named(Named::Sinh), Infinite::Negative) => {
            ("Verin.Rules.sinhNegativeInfinity", argument)
        }
        (Function::Named(Named::Cosh), Infinite::Positive) => {
            ("Verin.Rules.coshInfinity", argument)
        }
        (Function::Named(Named::Cosh), Infinite::Negative) => (
            "Verin.Rules.coshNegativeInfinity",
            infinity(BuiltinFunction::Infinity)?,
        ),
        _ => return Ok(RuleOutcome::Keep),
    };
    construction.cite(theorem);
    Ok(RuleOutcome::Replace(value))
}
