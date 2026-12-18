//! The checker of `integrate`: the result `F` is an antiderivative of the
//! integrand `f`. Where `f` is defined, `F`'s guards hold, and `F` is
//! differentiable, `F′ = f`.
//!
//! - **Exactly** when both sides read as rational functions of the same
//!   atoms after differentiating `F` symbolically (`log(|u|)` read as
//!   `log(u)` for a real `u` along a real variable, where both have the
//!   derivative `u′/u`): `F′` and `f` cross-multiply to the same
//!   polynomial, so they agree wherever both are defined (`NumericallyChecked`: the derivative uses engine dispatch).
//! - **At sample points** otherwise: `F′` from forward-mode Taylor
//!   arithmetic on `F` (never from the symbolic derivative), compared
//!   with `f` exactly or by boxes. A point where `f` is undefined says
//!   nothing (`F` may extend continuously), as does one where `F` is not
//!   differentiable.

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Integer, NodeView, StandardDomain, Value,
};

use super::super::compare::{Agreement, agreement};
use super::super::evaluate::Evaluation;
use super::super::finish;
use super::super::polynomial::{avoids_identically_zero_poles, same_rational_function};
use super::super::sampling::{Verdict, check_at_points};
use super::taylor::Taylor;

/// An antiderivative: payload `[integrand, variable, result]` (version 1).
pub const ANTIDERIVATIVE: &str = "antiderivative";

pub(crate) const CHECKS: super::super::Checks = super::super::Checks {
    verified: false,
    operations: &[("integrate", super::TAYLOR_AT_POINTS, Some(check_integrate))],
    certificates: &[(
        ANTIDERIVATIVE,
        Some(|ctx, c| check_antiderivative_payload(ctx, &c.payload, c.claim)),
    )],
};

pub(crate) fn check_integrate(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(integrand)), Some(Value::Expr(variable)), Value::Expr(result)) =
        (inputs.first(), inputs.get(1), output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check(ctx, *integrand, *variable, *result, || {
        super::statement(ctx, inputs, output)
    })
}

pub(crate) fn check_antiderivative_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
    statement: Expr,
) -> Result<EvidenceLevel, Error> {
    let (&[integrand, variable, result], 3 | 4) =
        (payload.get(..3).unwrap_or_default(), payload.len())
    else {
        return Ok(EvidenceLevel::Failed);
    };
    check(ctx, integrand, variable, result, || Ok(statement))
}

fn check(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    result: Expr,
    statement: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    if !matches!(
        ctx.view(variable)?,
        NodeView::Symbol(_) | NodeView::Apply { .. }
    ) {
        return Ok(EvidenceLevel::Unsupported);
    }
    let real = ctx
        .facts(variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS);
    if !avoids_identically_zero_poles(ctx, result)?
        || !avoids_identically_zero_poles(ctx, integrand)?
    {
        return Ok(EvidenceLevel::Unsupported);
    }
    if exactly(ctx, integrand, variable, result, real)? {
        return Ok(EvidenceLevel::NumericallyChecked);
    }
    let roots = [integrand, variable, result];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let mut taylor = Taylor::new(variable, 1, real);
        let expected = taylor.derivative(evaluator, result)?;
        match expected {
            Evaluation::Undecided => return Ok(Verdict::Undecided),
            ref value if !value.is_value() => return Ok(Verdict::Skip),
            _ => {}
        }
        let actual = match evaluator.value(integrand)? {
            Evaluation::Undecided => return Ok(Verdict::Undecided),
            value if !value.is_value() => return Ok(Verdict::Skip),
            value => value,
        };
        let (precision, run) = (evaluator.precision(), evaluator.ctx.run());
        Ok(match agreement(&expected, &actual, precision, run)? {
            Agreement::Equal => Verdict::Holds,
            Agreement::Consistent => Verdict::HoldsApproximately,
            Agreement::Different => Verdict::Fails,
            Agreement::Undecided => Verdict::Undecided,
        })
    })?;
    finish(ctx, outcome, &roots, statement, "an antiderivative").map(super::super::engine_evidence)
}

/// Whether `F′ = f` is proved as an identity of rational functions in
/// the same atoms. `false` means "not decided here".
fn exactly(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    result: Expr,
    real: bool,
) -> Result<bool, Error> {
    if ctx.operation("derivative").is_none() {
        return Ok(false);
    }
    let result = without_guards(ctx, result)?;
    let integrand = without_guards(ctx, integrand)?;
    let Some(result) = without_magnitudes(ctx, result, real, variable)? else {
        return Ok(false);
    };
    let derivative = match ctx.call_named(
        "derivative",
        &[
            Value::Expr(result),
            Value::Expr(variable),
            Value::Integer(Integer::ONE),
        ],
    ) {
        Ok(Value::Expr(derivative)) => derivative,
        Ok(_) => return Ok(false),
        Err(error) if matches!(error.kind, cedar_kernel::ErrorKind::InvalidArgument { .. }) => {
            return Ok(false);
        }
        Err(error) => return Err(error),
    };
    let derivative = without_guards(ctx, derivative)?;
    if same_rational_function(ctx, derivative, integrand)? {
        return Ok(true);
    }
    for euler in [false, true] {
        let a = normalize(ctx, derivative, euler)?;
        let b = normalize(ctx, integrand, euler)?;
        if (a != derivative || b != integrand)
            && same_rational_function(ctx, without_guards(ctx, a)?, without_guards(ctx, b)?)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn without_guards(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    })
}

/// `e` with each `log(|u|)` replaced by `log(u)` where that keeps the
/// derivative: along a real variable, for `u` real by its facts. `None`
/// when a `log(|u|)` cannot be replaced, or the expression holds parts the
/// exact check does not read (piecewise values).
fn without_magnitudes(
    ctx: &Ctx<'_>,
    e: Expr,
    real: bool,
    variable: Expr,
) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(Some(e));
    };
    if function == BuiltinFunction::Piecewise.id() {
        return Ok(None);
    }
    if function == BuiltinFunction::Log.id()
        && let NodeView::Call {
            function: inner,
            arguments: &[u],
        } = ctx.view(arguments[0])?
        && inner == BuiltinFunction::Magnitude.id()
    {
        let u_real = ctx
            .facts(u)?
            .domain
            .standard
            .contains(StandardDomain::REALS);
        if !(real && u_real) {
            return Ok(None);
        }
        return ctx.construct_builtin(BuiltinFunction::Log, &[u]).map(Some);
    }
    let mut changed = false;
    let mut rebuilt = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        let Some(next) = without_magnitudes(ctx, argument, real, variable)? else {
            return Ok(None);
        };
        changed |= next != argument;
        rebuilt.push(next);
    }
    if !changed {
        return Ok(Some(e));
    }
    // Replacing log|u| by log u preserves derivatives, not values.
    // Only pass through sums and products with constant cofactors.
    if function == BuiltinFunction::Multiply.id() {
        for (&old, &new) in arguments.iter().zip(&rebuilt) {
            if old == new && !constant(ctx, old, variable)? {
                return Ok(None);
            }
        }
        if arguments
            .iter()
            .zip(&rebuilt)
            .filter(|(a, b)| a != b)
            .count()
            != 1
        {
            return Ok(None);
        }
    } else if function != BuiltinFunction::Add.id() {
        return Ok(None);
    }
    ctx.construct(function, &rebuilt).map(Some)
}

fn constant(ctx: &Ctx<'_>, e: Expr, x: Expr) -> Result<bool, Error> {
    if e == x {
        return Ok(false);
    }
    match ctx.view(e)? {
        NodeView::Call { arguments, .. } => {
            for &a in arguments {
                if !constant(ctx, a, x)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => Ok(true),
        _ => Ok(false),
    }
}

/// Only in the differentiated identity: tan = S/C and exp(nu) = exp(u)^n
/// for integral n. Never split a logarithm or a nonintegral power.
fn normalize(ctx: &Ctx<'_>, e: Expr, euler: bool) -> Result<Expr, Error> {
    use BuiltinFunction as B;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(e);
    };
    // Complex rational waves may have been integrated in the Euler
    // coordinate z. Translate the input independently, after differentiation.
    if euler && arguments.len() == 1 {
        let circular = function == B::Sin.id() || function == B::Cos.id();
        if circular
            || Some(function) == ctx.registry().function("sinh")
            || Some(function) == ctx.registry().function("cosh")
        {
            let sine = function == B::Sin.id() || Some(function) == ctx.registry().function("sinh");
            let minus = ctx.integer(Integer::from_i64(-1))?;
            let two = ctx.integer(Integer::from_i64(2))?;
            let j = if circular {
                ctx.power(minus, ctx.power(two, minus)?)?
            } else {
                ctx.integer(Integer::ONE)?
            };
            let u = ctx.construct_builtin(B::Multiply, &[j, arguments[0]])?;
            let z = exponential(ctx, u)?;
            let inv = ctx.power(z, minus)?;
            let other = if sine {
                ctx.construct_builtin(B::Multiply, &[minus, inv])?
            } else {
                inv
            };
            let d = if sine {
                ctx.construct_builtin(B::Multiply, &[two, j])?
            } else {
                two
            };
            let sum = ctx.construct_builtin(B::Add, &[z, other])?;
            return ctx.construct_builtin(B::Multiply, &[sum, ctx.power(d, minus)?]);
        }
    }
    if function == B::Tan.id() || Some(function) == ctx.registry().function("tanh") {
        let hyper = function != B::Tan.id();
        let Some(s) = ctx.registry().function(if hyper { "sinh" } else { "sin" }) else {
            return Ok(e);
        };
        let Some(c) = ctx.registry().function(if hyper { "cosh" } else { "cos" }) else {
            return Ok(e);
        };
        let v = ctx.power(
            ctx.construct(c, arguments)?,
            ctx.integer(Integer::from_i64(-1))?,
        )?;
        return ctx.construct_builtin(B::Multiply, &[ctx.construct(s, arguments)?, v]);
    }
    if !euler && function == B::Exp.id() {
        return exponential(ctx, arguments[0]);
    }
    if function != B::Add.id() && function != B::Multiply.id() && function != B::Power.id() {
        return Ok(e);
    }
    let mut out = Vec::new();
    for &a in arguments {
        out.push(normalize(ctx, a, euler)?);
    }
    if out == arguments {
        return Ok(e);
    }
    ctx.construct(function, &out)
}

fn exponential(ctx: &Ctx<'_>, arg: Expr) -> Result<Expr, Error> {
    use BuiltinFunction as B;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(arg)?
    {
        if function == B::Add.id() {
            let terms = arguments
                .iter()
                .map(|&v| exponential(ctx, v))
                .collect::<Result<Vec<_>, _>>()?;
            return ctx.construct_builtin(B::Multiply, &terms);
        }
        if function == B::Multiply.id()
            && let [n, rest @ ..] = arguments
            && !rest.is_empty()
            && let NodeView::Integer(i) = ctx.view(*n)?
            && i.to_i64().is_some_and(|v| v.unsigned_abs() <= 256)
        {
            let u = ctx.construct_builtin(B::Multiply, rest)?;
            return ctx.power(ctx.construct_builtin(B::Exp, &[u])?, *n);
        }
    }
    ctx.construct_builtin(B::Exp, &[arg])
}
