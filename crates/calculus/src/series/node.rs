//! The series value as an expression: a call of the head
//! `truncated_series` (name proposed) with the dense form
//!
//! `truncated_series(x, a, side, start, order, logs, c₀, c₁, …)`
//!
//! meaning `Σ_k c_k·t^(start + k·step) + O(t^order · |log t|^logs)`, where
//! `t` is `x - a` (`a - x` on the left, `1/x` at `∞`), `start` and `order`
//! are rationals, and `step` is `1/q` for the least `q` that writes every
//! stored exponent and the order (stored implicitly: `q` is the
//! denominator of `order - start` over the number of coefficients). `side`
//! is `-1`, `0`, or `1`; the point `∞` is written as the side `2`
//! (`-∞` as `-2`) with `a = 0`, until Verin has infinite values.
//!
//! The form is dense so reading a stored series back into the engine costs
//! one pass, and canonical: trailing structure is fixed by `order`, leading
//! zero coefficients are never stored, so equal series are the same node.

use verin_kernel::{
    Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId, FunctionProperties,
    Integer, NodeView, Rational, RegistrationError, RegistryBuilder,
};

use super::coefficient::{Arithmetic, Coefficient};
use super::point::{Place, Point, Side};
use super::truncated::{EXACT, Series};

/// The head's name (proposed).
pub const TRUNCATED_SERIES: &str = "truncated_series";

/// Number of arguments before the coefficients.
const HEADER: usize = 6;

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder
        .function(FunctionDescriptor {
            name: TRUNCATED_SERIES.into(),
            decorations: Decorations::default(),
            arity: None,
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        })
        .map(|_| ())
}

fn head(ctx: &Ctx<'_>) -> Result<FunctionId, Error> {
    ctx.registry().function(TRUNCATED_SERIES).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "internal error: the head 'truncated_series' is not registered; please report this bug",
        )
    })
}

fn side_code(place: &Place) -> i64 {
    match place.point {
        Point::Finite(_) => place.side.code(),
        Point::PositiveInfinity => 2,
        Point::NegativeInfinity => -2,
    }
}

fn exponent(ctx: &Ctx<'_>, units: i64, q: i64) -> Result<Expr, Error> {
    ctx.rational(Rational::new(
        Integer::from_i64(units),
        Integer::from_i64(q),
        ctx.run(),
    )?)
}

/// The node for `series` (which must have a remainder) at `place`.
pub(crate) fn build(ctx: &Ctx<'_>, place: &Place, series: &Series) -> Result<Expr, Error> {
    let arithmetic = Arithmetic::new(ctx);
    let series = series.clone().normalized();
    let q = series.denominator;
    // The least denominator writing every stored exponent and the order.
    let mut reduced = super::truncated::gcd(series.order, q);
    for (i, c) in series.coefficients.iter().enumerate() {
        if !c.is_zero() {
            reduced = super::truncated::gcd(reduced, series.start + i as i64);
        }
    }
    let reduced = reduced.max(1);
    let point = match place.point {
        Point::Finite(a) => a,
        _ => ctx.integer(Integer::ZERO)?,
    };
    let mut arguments = vec![
        place.variable,
        point,
        ctx.integer(Integer::from_i64(side_code(place)))?,
        exponent(ctx, series.start, q)?,
        exponent(ctx, series.order, q)?,
        ctx.integer(Integer::from_i64(series.logs as i64))?,
    ];
    // Every grid point from `start` to just below `order`, zeros included:
    // the count fixes the step.
    if !series.coefficients.is_empty() {
        let zero = ctx.integer(Integer::ZERO)?;
        let mut index = 0;
        while series.start + index < series.order {
            arguments.push(match series.coefficients.get(index as usize) {
                Some(c) => arithmetic.to_expr(c)?,
                None => zero,
            });
            index += reduced;
        }
    }
    if series.coefficients.is_empty() {
        arguments[3] = arguments[4];
    }
    ctx.construct(head(ctx)?, &arguments)
}

/// The point and the coefficients of the series `e`, as built by [`build`].
pub(crate) fn values(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let e = match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    };
    Ok(match ctx.view(e)? {
        NodeView::Call {
            arguments: [_, point, _, _, _, _, coefficients @ ..],
            ..
        } => {
            let mut values = vec![*point];
            values.extend_from_slice(coefficients);
            values
        }
        _ => Vec::new(),
    })
}

/// A stored series: its place and the engine's form.
pub(crate) struct Stored {
    pub(crate) place: Place,
    pub(crate) series: Series,
}

fn read_integer(ctx: &Ctx<'_>, e: Expr) -> Option<i64> {
    match ctx.view(e).ok()? {
        NodeView::Integer(n) => n.to_i64(),
        _ => None,
    }
}

fn read_rational(ctx: &Ctx<'_>, e: Expr) -> Option<(i64, i64)> {
    match ctx.view(e).ok()? {
        NodeView::Integer(n) => Some((n.to_i64()?, 1)),
        NodeView::Rational(q) => Some((q.numerator().to_i64()?, q.denominator().to_i64()?)),
        _ => None,
    }
}

/// Reads a `truncated_series` node (guards stripped by the caller), or
/// `None` for any other expression.
pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Stored>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if ctx.registry().function(TRUNCATED_SERIES) != Some(function) {
        return Ok(None);
    }
    let malformed = || crate::invalid("series", "this truncated_series value is malformed");
    if arguments.len() < HEADER {
        return Err(malformed());
    }
    let side = read_integer(ctx, arguments[2]).ok_or_else(malformed)?;
    let (point, side) = match side {
        2 => (Point::PositiveInfinity, Side::Right),
        -2 => (Point::NegativeInfinity, Side::Right),
        code => (
            Point::Finite(arguments[1]),
            Side::from_code(code).ok_or_else(malformed)?,
        ),
    };
    let (start_numerator, start_denominator) =
        read_rational(ctx, arguments[3]).ok_or_else(malformed)?;
    let (order_numerator, order_denominator) =
        read_rational(ctx, arguments[4]).ok_or_else(malformed)?;
    let logs = read_integer(ctx, arguments[5]).ok_or_else(malformed)?;
    let coefficients = &arguments[HEADER..];
    // The step: (order - start) / count, or the start's denominator.
    let common = start_denominator / super::truncated::gcd(start_denominator, order_denominator)
        * order_denominator;
    let span = order_numerator * (common / order_denominator)
        - start_numerator * (common / start_denominator);
    let q = if coefficients.is_empty() {
        common
    } else {
        // span/common = count/q', so q' = count·common/span (an integer).
        let count = coefficients.len() as i64;
        if span <= 0 || (count * common) % span != 0 {
            return Err(malformed());
        }
        count * common / span
    };
    let lcm_q = q / super::truncated::gcd(q, common) * common;
    let factor = lcm_q / q;
    let arithmetic = Arithmetic::new(ctx);
    let mut dense = Vec::with_capacity(coefficients.len() * factor as usize);
    for (i, &c) in coefficients.iter().enumerate() {
        if i > 0 {
            for _ in 1..factor {
                dense.push(Coefficient::zero());
            }
        }
        dense.push(arithmetic.read(c)?);
    }
    let start = start_numerator * (lcm_q / start_denominator);
    let order = order_numerator * (lcm_q / order_denominator);
    let series = Series {
        denominator: lcm_q,
        start,
        coefficients: dense,
        order: order.min(EXACT - 1),
        logs: logs.clamp(0, u32::MAX as i64) as u32,
        // Not stored: arithmetic recovers this bound from the coefficients.
        coefficient_logs: logs.clamp(0, u32::MAX as i64) as u32,
    };
    let place = Place {
        variable: arguments[0],
        point,
        side,
    };
    Ok(Some(Stored { place, series }))
}
