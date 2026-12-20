//! An unbounded expansion retains its source and coordinate, but computes
//! no coefficients at construction. A bounded query uses the same engine
//! and certification path as a finite expansion.

use std::sync::Mutex;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Facts, Integer, NodeView, PendingSpec, Rational,
    Value,
};

use super::operations::{self, MAX_ORDER};
use super::point::{Place, Point, Side};

pub(super) fn is_infinity(ctx: &Ctx<'_>, e: Expr) -> bool {
    matches!(ctx.view(e), Ok(NodeView::Call { function, arguments: [] }) if function == BuiltinFunction::Infinity.id())
}

fn operation(ctx: &Ctx<'_>) -> Result<verin_kernel::OperationId, Error> {
    ctx.operation("series_expansion").ok_or_else(internal)
}

fn internal() -> Error {
    Error::new(
        ErrorKind::Internal,
        "missing the specification of this infinite series",
    )
}

pub(super) fn pending(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Expr, Error> {
    ctx.unbounded_pending(
        PendingSpec {
            operation: operation(ctx)?,
            arguments: arguments.to_vec(),
            settings: ctx.settings().clone(),
            facts: Facts::default(),
        },
        "up_to",
    )
}

/// A result from the finite expander, already interned in this workspace.
/// Retain only the most precise prefix. The node (including coefficients)
/// remains under normal workspace memory accounting.
#[derive(Clone, Copy)]
struct Prefix {
    order: (i64, i64),
    value: Expr,
    has_guards: bool,
}

type Memo = Mutex<Option<Prefix>>;

pub(super) fn order(ctx: &Ctx<'_>, series: Expr) -> Result<Option<Expr>, Error> {
    let operation = operation(ctx)?;
    ctx.with_unbounded::<Memo, _>(series, operation, |_, spec, _| {
        match spec.arguments.get(3) {
            Some(Value::Expr(e)) => Ok(*e),
            _ => Err(internal()),
        }
    })
}

pub(super) fn source(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Place, Vec<Value>)>, Error> {
    if !matches!(ctx.view(e)?, NodeView::Pending(_)) {
        return Ok(None);
    }
    ctx.with_unbounded::<Memo, _>(e, operation(ctx)?, |ctx, spec, _| {
        Ok((place(ctx, spec)?, spec.arguments.clone()))
    })
}

fn place(ctx: &Ctx<'_>, spec: &PendingSpec) -> Result<Place, Error> {
    let [_, Value::Expr(variable), at, _, Value::Text(side)] = spec.arguments.as_slice() else {
        return Err(internal());
    };
    let side = Side::from_name(side).ok_or_else(internal)?;
    let at = match at {
        Value::Expr(e) => *e,
        _ => ctx.integer(Integer::ZERO)?,
    };
    let point = operations::expansion_point(ctx, at, side)?;
    Ok(Place {
        variable: *variable,
        point,
        side: if matches!(point, Point::Finite(_)) {
            side
        } else {
            Side::Right
        },
    })
}

pub(super) fn general_term(ctx: &Ctx<'_>, series: Expr) -> Result<Option<Option<Expr>>, Error> {
    ctx.with_unbounded::<Memo, _>(series, operation(ctx)?, |ctx, spec, _| {
        let Some(Value::Expr(source)) = spec.arguments.first() else {
            return Err(internal());
        };
        super::general::formula(ctx, *source, place(ctx, spec)?)
    })
}

fn compare((p, q): (i64, i64), (r, s): (i64, i64)) -> std::cmp::Ordering {
    (i128::from(p) * i128::from(s)).cmp(&(i128::from(r) * i128::from(q)))
}

pub(super) fn coefficient(ctx: &Ctx<'_>, series: Expr, power: Expr) -> Result<Option<Expr>, Error> {
    let recording = ctx.recording();
    let operation = operation(ctx)?;
    ctx.with_unbounded::<Memo, _>(series, operation, |ctx, spec, memo| {
        let (numerator, denominator) = operations::requested_power(ctx, place(ctx, spec)?, power)?;
        if numerator.unsigned_abs() > MAX_ORDER as u64 || denominator > MAX_ORDER {
            return Err(crate::invalid(
                "power",
                "the power exceeds the finite series precision limit",
            ));
        }
        let requested = (numerator, denominator);
        let cached = *memo.lock().unwrap_or_else(|e| e.into_inner());
        let prefix = if let Some(prefix) =
            cached.filter(|p| !recording && !p.has_guards && compare(p.order, requested).is_ge())
        {
            prefix
        } else {
            let mut args = spec.arguments.clone();
            // Include a small, geometrically growing block when coefficients
            // are requested in order. A wide fractional grid could make a
            // single block much larger, so those requests use their exact cutoff.
            let limits = ctx.run().limits();
            let chunk = if !recording
                && limits.time_limit.is_none()
                && limits.memory_limit.is_none()
                && limits.memory_limit_engine.is_none()
                && denominator == 1
                && (0..=MAX_ORDER / 2).contains(&numerator)
            {
                (((numerator + 1) as u64)
                    .next_power_of_two()
                    .saturating_mul(2) as i64
                    - 1)
                .min(MAX_ORDER)
            } else {
                numerator
            };
            let mut compute = |n| -> Result<Prefix, Error> {
                args[3] = Value::Expr(ctx.rational(Rational::new(
                    Integer::from_i64(n),
                    Integer::from_i64(denominator),
                    ctx.run(),
                )?)?);
                let Value::Expr(value) = ctx.call(spec.operation, &args)? else {
                    return Err(internal());
                };
                Ok(Prefix {
                    order: (n, denominator),
                    value,
                    has_guards: matches!(ctx.view(value)?, NodeView::Guarded { .. }),
                })
            };
            let prefix = match compute(chunk) {
                Err(error)
                    if chunk != numerator
                        && !matches!(error.kind, ErrorKind::Interrupted { .. }) =>
                {
                    compute(numerator)?
                }
                Ok(prefix) if chunk != numerator && prefix.has_guards => compute(numerator)?,
                attempt => attempt?,
            };
            let mut slot = memo.lock().unwrap_or_else(|e| e.into_inner());
            if !recording
                && !prefix.has_guards
                && slot.is_none_or(|old| compare(old.order, prefix.order).is_lt())
            {
                *slot = Some(prefix);
            }
            prefix
        };
        let (stored, guards) = operations::stored(ctx, prefix.value)?;
        operations::coefficient(ctx, &stored, &guards, numerator, denominator)
    })
}
