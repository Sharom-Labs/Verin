//! The conditions of an answer: which of them are known, follow from the
//! value itself, or can't hold. A condition stays on the answer unless it
//! is decided, so an answer never claims more than its method showed; one
//! that looks false for every parameter value (`sin(s)² + cos(s)² - 1 ≠ 0`)
//! would make the answer say nothing, so it stops the method instead.

use verin_kernel::{
    BuiltinFunction, Ctx, Expr, FactBits, Integer, NodeView, Rational, StandardDomain,
    SymbolOptions,
};
use verin_rewriting::{free_symbols, substitute_exact};

use super::outcome::{Outcome, Stop, attempt, constant_sign, soften};
use super::{Answer, Problem, enclosure, exponentials, gruntz, mentions, path_to};
use crate::series::branches::off_cut_value;
use crate::series::leading::{Leading, leading_term_beyond};
use crate::series::point::{Place, Point, Side};
use crate::series::requirements::{Defined, nonzero_argument, not_zero, provably_nonzero};

/// `answer` with only the conditions that say something.
pub(super) fn settle(ctx: &Ctx<'_>, mut answer: Answer) -> Result<Answer, Stop> {
    if answer.conditions.is_empty() {
        return Ok(answer);
    }
    let mut defined = Defined::default();
    if let Outcome::Value(value) = answer.outcome {
        defined.add_value(ctx, value)?;
    }
    let mut open: Vec<Expr> = Vec::with_capacity(answer.conditions.len());
    for &condition in &answer.conditions {
        if open.contains(&condition) {
            continue;
        }
        let truth = if let Some(u) = nonzero_argument(ctx, condition)? {
            match is_nonzero(ctx, u)? {
                None if defined.is_nonzero(ctx, u)? => Some(true),
                known => known,
            }
        } else if let Some(w) = off_cut_value(ctx, condition)? {
            is_off_cut(ctx, w)?
        } else {
            None
        };
        match truth {
            Some(true) => {}
            Some(false) => return Err(Stop::Undecided),
            None => open.push(condition),
        }
    }
    answer.conditions = open;
    Ok(answer)
}

/// Whether `u` is nonzero: `Some(false)` also when it is zero, as far as
/// can be told, for every value of its symbols.
pub(crate) fn is_nonzero(ctx: &Ctx<'_>, u: Expr) -> Result<Option<bool>, Stop> {
    if provably_nonzero(ctx, u)? {
        return Ok(Some(true));
    }
    let bits = ctx.facts(u)?.bits;
    if bits.contains(FactBits::ZERO) {
        return Ok(Some(false));
    }
    let symbols = free_symbols(ctx, u)?;
    if symbols.is_empty()
        && let Some(sign) = known_sign(ctx, u)?
    {
        return Ok(Some(sign != 0));
    }
    // Only a composite expression can be zero in disguise.
    if symbols.contains(&u) {
        return Ok(None);
    }
    for sample in 0..2 {
        if !looks_zero(ctx, u, &symbols, sample)? {
            return Ok(None);
        }
    }
    Ok(Some(false))
}

/// The conditions on the parameters under which `u` is nonzero near the
/// point of `problem`, for a guard `u ≠ 0` of the input; `None` when that
/// can't be told: the zeros of `sin(x)` accumulate at `∞`, so `sin(x) ≠ 0`
/// does not hold near it.
pub(super) fn nonzero_near(
    ctx: &Ctx<'_>,
    u: Expr,
    problem: Problem,
) -> Result<Option<Vec<Expr>>, Stop> {
    let x = problem.variable;
    let mut conditions = Vec::new();
    let mut stack = vec![u];
    while let Some(u) = stack.pop() {
        if ctx.facts(u)?.bits.contains(FactBits::NONZERO) {
            continue;
        }
        if !mentions(ctx, u, x)? {
            conditions.push(not_zero(ctx, u)?);
            continue;
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(u)?
        {
            let is = |b: BuiltinFunction| function == b.id();
            if is(BuiltinFunction::Multiply) {
                stack.extend_from_slice(arguments);
                continue;
            }
            if is(BuiltinFunction::Sqrt)
                || (is(BuiltinFunction::Power)
                    && matches!(
                        ctx.view(arguments[1])?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    ))
            {
                stack.push(arguments[0]);
                continue;
            }
        }
        match nonzero_leading(ctx, u, problem)? {
            Some(found) => conditions.extend(found),
            None => return Ok(None),
        }
    }
    Ok(Some(conditions))
}

/// The same from the leading term of `u`.
fn nonzero_leading(ctx: &Ctx<'_>, u: Expr, problem: Problem) -> Result<Option<Vec<Expr>>, Stop> {
    let place = Place {
        variable: problem.variable,
        point: problem.point,
        side: match problem.point {
            Point::Finite(_) => problem.side,
            _ => Side::Right,
        },
    };
    if let Some(found) = attempt(leading_term_beyond(ctx, u, place, true, None))?
        && let Leading::Term(term) = found.leading
        && !term.varies
        && let Some(&(_, top)) = term.by_log_power.last()
    {
        let mut conditions = found.guards;
        for &guard in &conditions {
            if mentions(ctx, guard, problem.variable)? {
                return Ok(None);
            }
        }
        for &(_, c) in &term.by_log_power {
            if is_nonzero(ctx, c)? == Some(true) {
                return Ok(Some(conditions));
            }
        }
        conditions.push(not_zero(ctx, top)?);
        return Ok(Some(conditions));
    }
    if !problem.real_variable {
        return Ok(None);
    }
    let sides: &[Side] = match (problem.point, problem.side) {
        (Point::Finite(_), Side::Both) => &[Side::Left, Side::Right],
        (_, Side::Left) => &[Side::Left],
        _ => &[Side::Right],
    };
    let mut conditions = Vec::new();
    for &side in sides {
        let y = gruntz::positive_symbol(ctx, 0)?;
        let path = path_to(ctx, problem.point, side, y)?;
        let Some(u) = attempt(substitute_exact(ctx, u, &[(problem.variable, path)]))? else {
            return Ok(None);
        };
        let u = exponentials(ctx, u, y)?;
        let mut method = gruntz::Gruntz::new(ctx, y, gruntz::positive_symbol(ctx, 1)?)?;
        if soften(method.eventually_nonzero(u))?.is_none() {
            return Ok(None);
        }
        conditions.append(&mut method.conditions);
    }
    Ok(Some(conditions))
}

/// The sign of a constant, `None` when it isn't known.
fn known_sign(ctx: &Ctx<'_>, c: Expr) -> Result<Option<i8>, Stop> {
    match constant_sign(ctx, c) {
        Err(Stop::NeedsSign(_)) => Ok(None),
        sign => soften(sign),
    }
}

/// Whether `u` can't be told from zero at the sample point `sample`.
fn looks_zero(ctx: &Ctx<'_>, u: Expr, symbols: &[Expr], sample: i64) -> Result<bool, Stop> {
    let mut values = Vec::with_capacity(symbols.len());
    for (index, &symbol) in symbols.iter().enumerate() {
        let facts = ctx.facts(symbol)?;
        let position = 2 * index as i64 + 7 * sample + 3;
        let sign = if facts.bits.contains(FactBits::NEGATIVE) {
            -1
        } else {
            1
        };
        let value = if facts.domain.standard.contains(StandardDomain::INTEGERS) {
            ctx.integer(Integer::from_i64(sign * position))?
        } else {
            let value = Rational::from_i128_ratio(i128::from(sign * (5 * position + 2)), 5)
                .map_err(verin_kernel::Error::from)?;
            ctx.rational(value)?
        };
        values.push((symbol, value));
    }
    let Some(at) = attempt(substitute_exact(ctx, u, &values))? else {
        return Ok(false);
    };
    Ok(enclosure::contains_zero(ctx, at)?.unwrap_or(false))
}

/// Whether `w` is off the cut `(-∞, 0]`, where that can be told.
pub(crate) fn is_off_cut(ctx: &Ctx<'_>, w: Expr) -> Result<Option<bool>, Stop> {
    if ctx.facts(w)?.bits.contains(FactBits::POSITIVE) {
        return Ok(Some(true));
    }
    if !free_symbols(ctx, w)?.is_empty() {
        return Ok(None);
    }
    if let Some(sign) = known_sign(ctx, w)? {
        return Ok(Some(sign == 1));
    }
    let Some(imaginary_part) = ctx.registry().function("imaginary_part") else {
        return Ok(None);
    };
    // `exp(4ⅈ)` is off the real line because `sin(4) ≠ 0`.
    let height = match ctx.view(w)? {
        NodeView::Call {
            function,
            arguments: &[c],
        } if function == BuiltinFunction::Exp.id() => {
            let angle = ctx.construct(imaginary_part, &[c])?;
            attempt(ctx.construct_builtin(BuiltinFunction::Sin, &[angle]))?
        }
        _ => attempt(ctx.construct(imaginary_part, &[w]))?,
    };
    Ok(match height {
        Some(height) if known_sign(ctx, height)?.is_some_and(|sign| sign != 0) => Some(true),
        _ => None,
    })
}

/// A real symbol in the set `set`, unique within this call.
pub(crate) fn symbol_in(ctx: &Ctx<'_>, set: &str, index: u32) -> Result<Expr, verin_kernel::Error> {
    let function = ctx.registry().function(set).ok_or_else(|| {
        verin_kernel::Error::new(
            verin_kernel::ErrorKind::Internal,
            format!("internal error: the set '{set}' is not registered; please report this bug"),
        )
    })?;
    let domain = ctx.construct(function, &[])?;
    ctx.fresh_symbol(
        index,
        SymbolOptions {
            domain: Some(domain),
            ..SymbolOptions::default()
        },
    )
}
