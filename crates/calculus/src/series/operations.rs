//! The declared operations: `series_expansion` and the questions a
//! `SeriesExpansion` answers (`without_big_o`, `big_o`, `up_to`,
//! `coefficient_of`).

use verin_core_functions::border::{Answer, Input, keeping};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational, Value,
};

use super::coefficient::{Arithmetic, Coefficient};
use super::infinite;
use super::node::{self, Stored};
use super::point::{Place, Point, Side};
use super::requirements::{stated, with_unstated};
use super::truncated::Series;

pub(super) const MAX_ORDER: i64 = 100_000;

pub(crate) fn finite_call(ctx: &Ctx<'_>, arguments: &[Value]) -> bool {
    matches!(arguments.get(3), Some(Value::Expr(up_to)) if !infinite::is_infinity(ctx, *up_to))
}

fn rational_parts(ctx: &Ctx<'_>, e: Expr) -> Option<(i64, i64)> {
    match ctx.view(e).ok()? {
        NodeView::Integer(n) => Some((n.to_i64()?, 1)),
        NodeView::Rational(q) => Some((q.numerator().to_i64()?, q.denominator().to_i64()?)),
        _ => None,
    }
}

/// `series_expansion(expression, variable, at, up_to, side)`.
pub(crate) fn series_expansion_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    keeping(ctx, arguments, expansion)
}

fn expansion(ctx: &Ctx<'_>, mut input: Input<'_>) -> Result<Answer, Error> {
    let arguments = input.arguments();
    let [
        Value::Expr(expression),
        Value::Expr(variable),
        at,
        up_to,
        Value::Text(side),
    ] = arguments
    else {
        return Err(crate::invalid(
            "expression",
            "series_expansion takes an expression, a variable, at, up_to, and side",
        ));
    };
    if !matches!(ctx.view(*variable)?, NodeView::Symbol(_))
        || verin_sets::derivative_of::is_declared_function(ctx, *variable)?
    {
        return Err(crate::invalid(
            "variable",
            "series_expansion expands in a symbol, such as Symbol(\"x\")",
        ));
    }
    let point = match at {
        Value::Expr(a) => *a,
        _ => ctx.integer(Integer::ZERO)?,
    };
    let side = Side::from_name(side).ok_or_else(|| {
        crate::invalid(
            "side",
            format!("side must be one of \"both\", \"left\", or \"right\"; got \"{side}\""),
        )
    })?;
    let Value::Expr(up_to) = up_to else {
        return Err(crate::invalid(
            "up_to",
            "series_expansion needs up_to=: an expansion with no order is unbounded, so it cannot be evaluated without a stop (pass up_to=5 to keep terms through the fifth power)",
        ));
    };
    if infinite::is_infinity(ctx, *up_to) {
        expansion_point(ctx, point, side)?;
        let pending = infinite::pending(ctx, arguments)?;
        let reason = "the pending expansion holds its arguments";
        return input.attach_showing(ctx, pending, &[*expression, point], reason);
    }
    let (numerator, denominator) = rational_parts(ctx, *up_to).ok_or_else(|| {
        crate::invalid(
            "up_to",
            "up_to must be an integer or a rational number, such as 5 or Rational(5, 2)",
        )
    })?;
    if numerator.unsigned_abs() > MAX_ORDER as u64 || denominator > MAX_ORDER {
        return Err(crate::invalid(
            "up_to",
            "up_to must be at most 100,000 in absolute value",
        ));
    }
    let point = expansion_point(ctx, point, side)?;
    let place = Place {
        variable: *variable,
        point,
        // At ±∞ the path is one-sided: `t = ±1/x` through positive reals.
        side: match point {
            Point::Finite(_) => side,
            _ => Side::Right,
        },
    };
    let (series, guards, cites) =
        super::series_of(ctx, *expression, place, numerator, denominator)?;
    let result = super::build(ctx, &place, &series, &guards)?;
    // `series_of` answers for what holds only near the point. A parameter
    // can be lost with the terms past the order, as in `x⁹/y` up to `x⁵`.
    input.bind(&[*variable]);
    let shown = node::values(ctx, result)?;
    let reason = "a series is undefined where a coefficient or its point is";
    let output = input.attach_showing(ctx, result, &shown, reason)?;
    let Value::Expr(result) = *output.value() else {
        return Err(Error::new(
            ErrorKind::Internal,
            "internal error: a series is no expression; please report this bug",
        ));
    };
    if ctx.recording() {
        let mut theorems = Vec::new();
        for name in cites {
            crate::certificates::cite(&mut theorems, name);
        }
        crate::certificates::record_series(ctx, arguments, *expression, result, theorems)?;
    }
    Ok(output)
}

/// The point `at` names: a finite value, or `±∞` (approached along the
/// reals, so `side` must be left at "both"). `complex_infinity` has no
/// direction to expand along.
pub(super) fn expansion_point(ctx: &Ctx<'_>, at: Expr, side: Side) -> Result<Point, Error> {
    let NodeView::Call {
        function,
        arguments: [],
    } = ctx.view(at)?
    else {
        return Ok(Point::Finite(at));
    };
    let point = if function == BuiltinFunction::Infinity.id() {
        Point::PositiveInfinity
    } else if function == BuiltinFunction::NegativeInfinity.id() {
        Point::NegativeInfinity
    } else if function == BuiltinFunction::ComplexInfinity.id() {
        return Err(crate::invalid(
            "at",
            "complex_infinity has no direction to expand along: use at=infinity or at=-infinity (along the reals)",
        ));
    } else {
        return Ok(Point::Finite(at));
    };
    if side != Side::Both {
        return Err(crate::invalid(
            "side",
            "at an infinity the expansion runs along the reals from the only side there is: leave side at \"both\"",
        ));
    }
    Ok(point)
}

/// The stored series of an argument, its guards kept aside.
pub(super) fn stored(ctx: &Ctx<'_>, e: Expr) -> Result<(Stored, Vec<Expr>), Error> {
    let (value, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    };
    let value = ctx.force(value)?;
    node::read(ctx, value)?
        .map(|stored| (stored, guards))
        .ok_or_else(|| {
            crate::invalid(
                "series",
                "expected a series expansion (the result of series_expansion)",
            )
        })
}

fn one_series(arguments: &[Value], operation: &str) -> Result<Expr, Error> {
    match arguments {
        [Value::Expr(e), ..] => Ok(*e),
        _ => Err(crate::invalid(
            "series",
            format!("{operation} takes a series expansion"),
        )),
    }
}

/// `without_big_o(series)`: the known terms as an expression.
pub(crate) fn without_big_o_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (stored, guards) = stored(ctx, one_series(arguments, "without_big_o")?)?;
    let basis = stored.place.basis(ctx)?;
    let arithmetic = Arithmetic::new(ctx);
    let q = stored.series.denominator;
    let mut terms = Vec::with_capacity(stored.series.coefficients.len());
    for (i, c) in stored.series.coefficients.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let units = stored.series.start + i as i64;
        let exponent = ctx.rational(Rational::new(
            Integer::from_i64(units),
            Integer::from_i64(q),
            ctx.run(),
        )?)?;
        let power = ctx.power(basis, exponent)?;
        terms.push(ctx.multiply(arithmetic.to_expr(c)?, power)?);
    }
    let sum = match terms.len() {
        0 => ctx.integer(Integer::ZERO)?,
        1 => terms[0],
        _ => ctx.construct_builtin(BuiltinFunction::Add, &terms)?,
    };
    Ok(Value::Expr(crate::derivative::guard(ctx, sum, &guards)?))
}

/// `big_o(series)`: the remainder alone, as a series with no known terms
/// (it prints `O(x⁶)`).
pub(crate) fn big_o_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (stored, guards) = stored(ctx, one_series(arguments, "big_o")?)?;
    let conditions = stated(ctx, stored.place, &stored.series)?;
    let guards = with_unstated(ctx, guards, conditions, &[])?;
    let series = Series {
        denominator: stored.series.denominator,
        start: stored.series.order,
        coefficients: Vec::new(),
        order: stored.series.order,
        logs: stored.series.logs,
        coefficient_logs: 0,
    };
    super::build(ctx, &stored.place, &series, &guards).map(Value::Expr)
}

/// `up_to(series)`: the inclusive cutoff, the remainder's exponent less
/// one step.
pub(crate) fn up_to_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let series = ctx.force_bounded(one_series(arguments, "up_to")?)?;
    if matches!(ctx.view(series)?, NodeView::Pending(_))
        && let Some(order) = infinite::order(ctx, series)?
    {
        return Ok(Value::Expr(order));
    }
    let (stored, _) = stored(ctx, series)?;
    let q = stored.series.denominator;
    let value = Rational::new(
        Integer::from_i64(stored.series.order - 1),
        Integer::from_i64(q),
        ctx.run(),
    )?;
    Ok(Value::Expr(ctx.rational(value)?))
}

/// `general_term(series)`: the formula in its natural summation index.
pub(crate) fn general_term_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let series = ctx.force_bounded(one_series(arguments, "general_term")?)?;
    if let Some(term) = infinite::general_term(ctx, series)? {
        return Ok(term.map_or(Value::Nothing, Value::Expr));
    }
    // A finite expansion does not specify a general term.
    stored(ctx, series)?;
    Ok(Value::Nothing)
}

/// `coefficient_of(series, power)`: the coefficient of `t^e` for `power`
/// written as `t^e` (`x**3`, `(x - 1)**2`, `x**Rational(1, 2)`, `1`).
pub(crate) fn coefficient_of_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(series), Value::Expr(power)] = arguments else {
        return Err(crate::invalid(
            "series",
            "coefficient_of takes a series expansion and a power",
        ));
    };
    if let Some(p) = verin_algebra::compact(ctx, *series)? {
        return verin_algebra::polynomial_coefficient(ctx, p, *power).map(Value::Expr);
    }
    let series = ctx.force_bounded(*series)?;
    if matches!(ctx.view(series)?, NodeView::Pending(_))
        && let Some(coefficient) = infinite::coefficient(ctx, series, *power)?
    {
        return Ok(Value::Expr(coefficient));
    }
    let value = ctx.force(series)?;
    let body = match ctx.view(value)? {
        NodeView::Guarded { value, .. } => value,
        _ => value,
    };
    if !matches!(ctx.view(body)?,NodeView::Call{function,..} if Some(function)==ctx.registry().function(node::TRUNCATED_SERIES))
    {
        return verin_algebra::polynomial_coefficient(ctx, value, *power).map(Value::Expr);
    }
    let (stored, guards) = stored(ctx, series)?;
    let (numerator, denominator) = requested_power(ctx, stored.place, *power)?;
    coefficient(ctx, &stored, &guards, numerator, denominator).map(Value::Expr)
}

pub(super) fn requested_power(
    ctx: &Ctx<'_>,
    place: Place,
    power: Expr,
) -> Result<(i64, i64), Error> {
    let basis = place.basis(ctx)?;
    let invalid = || {
        crate::invalid(
            "power",
            "coefficient_of takes a power of the expansion variable t, such as x**3 (t = x - a at a point a, a - x on the left)",
        )
    };
    if power == basis {
        return Ok((1, 1));
    }
    match ctx.view(power)? {
        NodeView::Integer(n) if n.to_i64() == Some(1) => Ok((0, 1)),
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Power.id() && arguments[0] == basis => {
            rational_parts(ctx, arguments[1]).ok_or_else(invalid)
        }
        _ => Err(invalid()),
    }
}

pub(super) fn coefficient(
    ctx: &Ctx<'_>,
    stored: &Stored,
    guards: &[Expr],
    numerator: i64,
    denominator: i64,
) -> Result<Expr, Error> {
    let s = &stored.series;
    let q = i128::from(s.denominator);
    let numerator = i128::from(numerator);
    let denominator = i128::from(denominator);
    // e = numerator/denominator in units of 1/q.
    if (numerator * q) % denominator != 0 {
        if numerator * q >= i128::from(s.order) * denominator {
            return Err(beyond());
        }
        let conditions = stated(ctx, stored.place, s)?;
        let guards = with_unstated(ctx, guards.to_vec(), conditions, &[])?;
        return crate::derivative::guard(ctx, ctx.integer(Integer::ZERO)?, &guards);
    }
    let units = numerator * q / denominator;
    if units >= i128::from(s.order) {
        return Err(beyond());
    }
    let c = match i64::try_from(units) {
        Ok(units) => s.at(units),
        Err(_) => Coefficient::zero(), // below every stored term
    };
    let conditions = stated(ctx, stored.place, s)?;
    let guards = with_unstated(ctx, guards.to_vec(), conditions, std::slice::from_ref(&c))?;
    crate::derivative::guard(ctx, Arithmetic::new(ctx).to_expr(&c)?, &guards)
}

fn beyond() -> Error {
    crate::invalid(
        "power",
        "this power lies at or beyond the expansion's remainder, where its coefficient is not known; expand with a larger up_to",
    )
}
