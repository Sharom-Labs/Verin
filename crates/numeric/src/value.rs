//! Values encoded as registered functions so that workspace identity and
//! storage do not need a new kernel node kind.

use std::cell::Cell;

use verin_arithmetic::{Dyadic, Integer, Rounding};
use verin_kernel::{
    Construction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionProperties,
    NodeView, RegistrationError, RegistryBuilder, RuleOutcome,
};

use crate::{invalid, precision};

#[doc(hidden)]
pub const FLOAT: &str = "verin.internal.float";
#[doc(hidden)]
pub const APPROXIMATION: &str = "verin.internal.approximation";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for (name, arity, check) in [
        (FLOAT, 3, float_rule as verin_kernel::ConstructRule),
        (
            APPROXIMATION,
            3,
            approximation_rule as verin_kernel::ConstructRule,
        ),
    ] {
        let id = builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Decorations::default(),
            arity: Some(arity),
            properties: FunctionProperties {
                keeps_argument_guards: true,
                ..FunctionProperties::default()
            },
            construct: Some(check),
            // Not ordinary exact scalars for symbolic construction or proof.
            // In particular two equal enclosures need not have the same source.
            facts: None,
        })?;
        let key = builder.property_key("defined_with_arguments");
        builder.function_property(id, key, verin_kernel::PropertyValue::Flag(true))?;
        let key = builder.property_key(verin_rewriting::numeric_presentation::PROPERTY);
        builder.function_property(
            id,
            key,
            verin_kernel::PropertyValue::Native(crate::display::hook),
        )?;
        if name == FLOAT {
            let key = builder.property_key("rounded_arithmetic");
            builder.function_property(
                id,
                key,
                verin_kernel::PropertyValue::Native(crate::arithmetic::hook),
            )?;
            let key = builder.property_key("constant_enclosure");
            builder.function_property(
                id,
                key,
                verin_kernel::PropertyValue::Native(float_enclosure),
            )?;
        }
    }
    Ok(())
}

pub(crate) fn rounding(ctx: &Ctx<'_>) -> Rounding {
    match ctx.settings().rounding {
        verin_kernel::Rounding::Nearest => Rounding::Nearest,
        verin_kernel::Rounding::TowardZero => Rounding::TowardZero,
        verin_kernel::Rounding::TowardPositiveInfinity => Rounding::TowardPositiveInfinity,
        verin_kernel::Rounding::TowardNegativeInfinity => Rounding::TowardNegativeInfinity,
    }
}

fn integer<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<&'w Integer, Error> {
    match ctx.view(e)? {
        NodeView::Integer(n) => Ok(n),
        _ => Err(invalid(
            "value",
            "a stored Float requires integer components",
        )),
    }
}

fn parts(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<(Dyadic, u64), Error> {
    let [mantissa, exponent, bits] = arguments else {
        return Err(invalid("value", "invalid stored Float"));
    };
    let exponent = integer(ctx, *exponent)?
        .to_i64()
        .ok_or_else(|| invalid("value", "Float exponent is out of range"))?;
    let bits = integer(ctx, *bits)?
        .to_i64()
        .filter(|n| (1..=precision::MAXIMUM as i64).contains(n))
        .ok_or_else(|| invalid("bits", "invalid stored Float precision"))? as u64;
    let mantissa = integer(ctx, *mantissa)?;
    let dyadic = Dyadic::from_parts(mantissa.clone(), exponent)?;
    if dyadic.mantissa().bit_length() > bits
        || dyadic.mantissa() != mantissa
        || dyadic.exponent() != exponent
    {
        return Err(invalid("value", "invalid stored Float representation"));
    }
    Ok((dyadic, bits))
}

fn float_rule(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let (value, _) = parts(construction.ctx(), construction.arguments())?;
    check_rational_size(&value)?;
    Ok(RuleOutcome::Keep)
}

thread_local! {
    /// A one-shot receipt from the numeric evaluator for the exact three
    /// arguments it just checked. No retained results or public bypass.
    static CHECKED_APPROXIMATION: Cell<Option<[Expr; 3]>> = const { Cell::new(None) };
}

fn construct_checked(ctx: &Ctx<'_>, args: [Expr; 3]) -> Result<Expr, Error> {
    struct Restore(Option<[Expr; 3]>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CHECKED_APPROXIMATION.set(self.0);
        }
    }
    let _restore = Restore(CHECKED_APPROXIMATION.replace(Some(args)));
    build(ctx, APPROXIMATION, &args)
}

fn approximation_rule(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let [source, request, interval] = construction.arguments() else {
        return Err(invalid(
            "approximation",
            "an approximation needs a source and a precision",
        ));
    };
    if CHECKED_APPROXIMATION.get() == Some([*source, *request, *interval]) {
        CHECKED_APPROXIMATION.set(None);
        return Ok(RuleOutcome::Keep);
    }
    let ctx = construction.ctx();
    let precision = request_precision(ctx, *request)?;
    // Replay full legacy intervals as full intervals. A compact witness
    // from parsing or storage must pass the same independent evaluation.
    let compact = matches!(ctx.view(*interval)?, NodeView::Integer(_));
    let prepared = crate::evaluate::numeric_source(ctx, *source)?;
    if enclosure_for(ctx, prepared, &precision, compact)? != *interval {
        return Err(invalid("approximation", "invalid stored enclosure"));
    }
    Ok(RuleOutcome::Keep)
}

fn request_precision(ctx: &Ctx<'_>, request: Expr) -> Result<precision::Precision, Error> {
    use verin_kernel::Value::{Integer, Nothing};
    let n = integer(ctx, request)?;
    if n.is_negative() {
        precision::Precision::of(ctx, &Integer(n.negate()), &Nothing)
    } else {
        precision::Precision::of(ctx, &Nothing, &Integer(n.clone()))
    }
}

pub(crate) fn build(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(name)
        .ok_or_else(|| Error::new(ErrorKind::Internal, format!("missing value head {name}")))?;
    ctx.construct(function, args)
}

pub(crate) fn float(ctx: &Ctx<'_>, value: &Dyadic, bits: u64) -> Result<Expr, Error> {
    build(
        ctx,
        FLOAT,
        &[
            ctx.integer(value.mantissa().clone())?,
            ctx.integer(Integer::from_i64(value.exponent()))?,
            ctx.integer(Integer::from_u64(bits))?,
        ],
    )
}

pub(crate) fn approximation(
    ctx: &Ctx<'_>,
    source: Expr,
    precision: precision::Precision,
) -> Result<Expr, Error> {
    let original = source;
    let mut source = crate::evaluate::numeric_source(ctx, original)?;
    let request = precision
        .digits()
        .map_or(precision.bits as i64, |digits| -i64::from(digits));
    let interval = match enclosure_for(ctx, source, &precision, true) {
        Err(error)
            if matches!(error.kind, ErrorKind::PrecisionNotReached)
                && verin_integration::pending_integral(ctx, original)?.is_some() =>
        {
            // A finite exact value can be known even when the integrand
            // has an endpoint singularity that quadrature cannot enclose.
            let evaluated = ctx.force_tree(original)?;
            if evaluated == source || !verin_rewriting::is_complete(ctx, evaluated)? {
                return Err(error);
            }
            // Store what was actually enclosed so ordinary replay checks
            // it through the same path without a stale pending integral.
            source = evaluated;
            enclosure_for(ctx, source, &precision, true)?
        }
        result => result?,
    };
    construct_checked(
        ctx,
        [source, ctx.integer(Integer::from_i64(request))?, interval],
    )
}

pub(crate) fn read_approximation(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [source, _, interval],
        } if ctx.registry().function(APPROXIMATION) == Some(function) => {
            Ok(Some((*source, *interval)))
        }
        _ => Ok(None),
    }
}

pub(crate) fn read_float(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Dyadic>, Error> {
    match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if ctx.registry().function(FLOAT) == Some(function) => Ok(Some(parts(ctx, arguments)?.0)),
        _ => Ok(None),
    }
}

pub(crate) fn float_bits(ctx: &Ctx<'_>, value: Expr) -> Result<u64, Error> {
    if let NodeView::Call {
        function,
        arguments: [_, _, bits],
    } = ctx.view(value)?
        && ctx.registry().function(FLOAT) == Some(function)
    {
        return Ok(integer(ctx, *bits)?.to_i64().expect("valid precision") as u64);
    }
    Err(invalid("value", "expected a Float"))
}

pub(crate) fn enclosure(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    let (_, interval) = read_approximation(ctx, value)?
        .ok_or_else(|| invalid("approximation", "an Approximation is required"))?;
    materialize_enclosure(ctx, interval)
}

pub(crate) fn materialize_enclosure(ctx: &Ctx<'_>, witness: Expr) -> Result<Expr, Error> {
    let NodeView::Integer(word) = ctx.view(witness)? else {
        return Ok(witness);
    };
    let word = word
        .to_i64()
        .ok_or_else(|| invalid("approximation", "invalid stored enclosure"))?;
    let closed = ctx.construct_builtin(verin_kernel::BuiltinFunction::False, &[])?;
    closed_interval(ctx, crate::compact_enclosure::bounds(word)?, closed)
}

fn closed_interval(
    ctx: &Ctx<'_>,
    (lo, hi): (verin_arithmetic::Rational, verin_arithmetic::Rational),
    closed: Expr,
) -> Result<Expr, Error> {
    build(
        ctx,
        "Interval",
        &[ctx.rational(lo)?, ctx.rational(hi)?, closed, closed],
    )
}

fn enclosure_for(
    ctx: &Ctx<'_>,
    source: Expr,
    precision: &precision::Precision,
    compact: bool,
) -> Result<Expr, Error> {
    use crate::evaluate::Bounds;
    let bounds = crate::evaluate::bound_prepared(ctx, source, precision, compact)?;
    if let Bounds::Compact(word) = bounds {
        return ctx.integer(Integer::from_i64(word));
    }
    let closed = ctx.construct_builtin(verin_kernel::BuiltinFunction::False, &[])?;
    let interval = |ends| closed_interval(ctx, ends, closed);
    match bounds {
        Bounds::Compact(_) => unreachable!(),
        Bounds::Real(part) => interval(part),
        Bounds::Complex(parts) => {
            let [real, imaginary] = parts;
            build(
                ctx,
                crate::rectangle::COMPLEX_INTERVAL,
                &[interval(real)?, interval(imaginary)?],
            )
        }
    }
}

/// Materializing a dyadic with an arbitrary exponent can need an arbitrary
/// allocation. Refuse before widening it to a rational.
pub(crate) fn check_rational_size(value: &Dyadic) -> Result<(), Error> {
    const LIMIT: u64 = 1 << 20;
    if value
        .exponent()
        .unsigned_abs()
        .saturating_add(value.mantissa().bit_length())
        > LIMIT
    {
        return Err(precision::not_reached(
            "the enclosure exceeds the supported endpoint size",
        ));
    }
    Ok(())
}

/// An already-rounded value is an exact dyadic *as input*, not an enclosure
/// of the expression that was rounded to create it.
fn float_enclosure(
    ctx: &Ctx<'_>,
    args: &[verin_kernel::Value],
) -> Result<verin_kernel::Value, Error> {
    use verin_kernel::Value;
    let [Value::Integer(_), Value::Expr(value)] = args else {
        return Err(invalid("value", "expected precision and a Float"));
    };
    let number = read_float(ctx, *value)?.ok_or_else(|| invalid("value", "expected a Float"))?;
    let mut result = vec![
        Value::Integer(number.mantissa().clone()),
        Value::Integer(Integer::from_i64(number.exponent())),
    ];
    result.resize(8, Value::Integer(Integer::ZERO));
    Ok(Value::List(result))
}
