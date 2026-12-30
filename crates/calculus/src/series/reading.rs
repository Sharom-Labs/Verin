//! Reading a series back from its printed parts: the parser reads
//! `1 + x + O(x², x → 0⁺)` as the call `series_from_parts(1 + x, x², x, 0,
//! 1)` (the terms, the remainder, then the variable, point, and side code
//! as stored in [`super::node`]), or `series_from_parts(1 + x, x²)` when no
//! approach is written, and construction turns it into the series value.
//! The head name is internal (proposed): only the parser builds it.
//!
//! Without an approach, the remainder says where the expansion is: it is a
//! power of `x - a` (times a power of `log(x - a)`) for one symbol `x` and
//! a number `a`, and the expansion is two-sided. The printer writes the
//! approach whenever that is not enough.

use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor,
    FunctionProperties, Integer, NodeView, RegistrationError, RegistryBuilder, RuleOutcome,
};

use super::coefficient::Coefficient;
use super::expand::Expander;
use super::point::{Place, Point, Side};
use super::truncated::Bound;

/// The head's name (proposed).
pub const SERIES_FROM_PARTS: &str = "series_from_parts";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder
        .function(FunctionDescriptor {
            name: SERIES_FROM_PARTS.into(),
            decorations: Decorations::default(),
            arity: None,
            // Every coefficient stays in the series; the powers of its
            // variable are formal, and the expansion point may be a pole.
            properties: FunctionProperties {
                keeps_definedness: true,
                ..FunctionProperties::default()
            },
            construct: Some(construct),
            facts: None,
        })
        .map(|_| ())
}

fn invalid(message: &str) -> Error {
    crate::invalid("text", message)
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments().to_vec();
    let place = match arguments.as_slice() {
        [_, remainder] => inferred_place(ctx, *remainder)?,
        [_, _, variable, point, side] => written_place(ctx, *variable, *point, *side)?,
        _ => {
            return Err(invalid(
                "series_from_parts takes the terms, the remainder, and optionally the variable, point, and side",
            ));
        }
    };
    let (terms, remainder) = (arguments[0], arguments[1]);
    if !matches!(ctx.view(place.variable)?, NodeView::Symbol(_)) {
        return Err(invalid(
            "the variable of a series, after its remainder (O(x², x → 0⁺)), must be a symbol",
        ));
    }
    let (order, logs) = remainder_order(ctx, place, remainder)?;
    // The terms through the order, then cut exactly at it.
    let (series, guards, _) = super::series_of(ctx, terms, place, order.0, order.1)?;
    let q = super::truncated::gcd(series.denominator, order.1);
    let q = series.denominator / q * order.1;
    let mut series = series.ramified(q).truncated(order.0 * (q / order.1));
    series.logs = logs;
    series.coefficient_logs = series.coefficient_logs.max(logs);
    Ok(RuleOutcome::Replace(super::build(
        ctx, &place, &series, &guards,
    )?))
}

/// The place written after the remainder: `x → a`, `x → a⁺`, `x → a⁻`,
/// `x → ∞`, `x → -∞` (side codes 0, 1, -1, 2, -2).
fn written_place(ctx: &Ctx<'_>, variable: Expr, point: Expr, side: Expr) -> Result<Place, Error> {
    let code = match ctx.view(side)? {
        NodeView::Integer(n) => n.to_i64(),
        _ => None,
    };
    let (point, side) = match code {
        Some(2) => (Point::PositiveInfinity, Side::Right),
        Some(-2) => (Point::NegativeInfinity, Side::Right),
        Some(code) => match Side::from_code(code) {
            Some(side) => (Point::Finite(point), side),
            None => return Err(invalid("a series' side is written ⁺ or ⁻ after its point")),
        },
        None => return Err(invalid("a series' side is written ⁺ or ⁻ after its point")),
    };
    Ok(Place {
        variable,
        point,
        side,
    })
}

/// The place of a remainder written alone: `x^k`, `(x - a)^k`, or either
/// times a power of its logarithm, for a symbol `x` and a number `a`.
fn inferred_place(ctx: &Ctx<'_>, remainder: Expr) -> Result<Place, Error> {
    let unclear = || {
        invalid(
            "this O(...) does not say where the expansion is: write the approach, as in O((x - b)², x → b)",
        )
    };
    let mut basis = None;
    for factor in factors(ctx, remainder)? {
        let base = match ctx.view(factor)? {
            NodeView::Call {
                function,
                arguments: [base, _],
            } if function == BuiltinFunction::Power.id() => *base,
            _ => factor,
        };
        let base = match ctx.view(base)? {
            NodeView::Call {
                function,
                arguments: [argument],
            } if function == BuiltinFunction::Log.id() => *argument,
            _ => base,
        };
        if matches!(
            ctx.view(base)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ) {
            continue;
        }
        match basis {
            None => basis = Some(base),
            Some(known) if known == base => {}
            Some(_) => return Err(unclear()),
        }
    }
    let basis = basis.ok_or_else(unclear)?;
    let (variable, point) = match ctx.view(basis)? {
        NodeView::Symbol(_) => (basis, ctx.integer(Integer::ZERO)?),
        NodeView::Call {
            function,
            arguments: [first, second],
        } if function == BuiltinFunction::Add.id() => {
            let (variable, constant) = match (ctx.view(*first)?, ctx.view(*second)?) {
                (NodeView::Integer(_) | NodeView::Rational(_), NodeView::Symbol(_)) => {
                    (*second, *first)
                }
                (NodeView::Symbol(_), NodeView::Integer(_) | NodeView::Rational(_)) => {
                    (*first, *second)
                }
                _ => return Err(unclear()),
            };
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            (variable, ctx.multiply(minus_one, constant)?)
        }
        _ => return Err(unclear()),
    };
    Ok(Place {
        variable,
        point: Point::Finite(point),
        side: Side::Both,
    })
}

fn factors(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![e],
    })
}

/// The remainder's exponent of `t` (numerator, denominator) and power of
/// `log t`: its expansion must be one term, `±t^k` or `±t^k·log(t)^l`.
fn remainder_order(
    ctx: &Ctx<'_>,
    place: Place,
    remainder: Expr,
) -> Result<((i64, i64), u32), Error> {
    let not_a_remainder = || {
        invalid(
            "the argument of O(...) must be a power of the expansion variable t (x - a, a - x, or 1/x), times a power of log(t)",
        )
    };
    // Only the leading term is needed: the first bound past it.
    let mut leading = None;
    for bound in [-64, -8, 0, 8, 64, 512] {
        let mut expander = Expander::new(ctx, place)?;
        // Below the leading term a power may not find it: try further.
        let series = match expander.expand(remainder, Bound::new(bound, 1)) {
            Ok(series) => series,
            Err(error) if error.kind == ErrorKind::PrecisionNotReached => continue,
            Err(error) => return Err(error),
        };
        if series.valuation().is_some() {
            leading = Some(series);
            break;
        }
    }
    let series = leading.ok_or_else(not_a_remainder)?;
    let start = series.valuation().ok_or_else(not_a_remainder)?;
    let logs = match series.at(start) {
        Coefficient::Rational(q)
            if q.numerator().to_i64().is_some_and(|n| n.abs() == 1) && q.is_integer() =>
        {
            0
        }
        Coefficient::Symbolic(s) => match s.terms.as_slice() {
            [(monomial, c)]
                if c.is_integer() && c.numerator().to_i64().is_some_and(|n| n.abs() == 1) =>
            {
                match monomial.as_slice() {
                    [(atom, l)] if is_log(ctx, *atom)? => *l,
                    _ => return Err(not_a_remainder()),
                }
            }
            _ => return Err(not_a_remainder()),
        },
        Coefficient::Rational(_) => return Err(not_a_remainder()),
    };
    let g = super::truncated::gcd(start, series.denominator).max(1);
    Ok(((start / g, series.denominator / g), logs))
}

fn is_log(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Call { function, .. } if function == BuiltinFunction::Log.id()
    ))
}
