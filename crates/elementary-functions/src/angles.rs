//! Splitting an argument into multiples of `π` (or of `π i`, for `exp`)
//! and the rest, for exact values and periodicity.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::constants::{is_imaginary_unit, is_pi};
use crate::facts::{integral, number};

/// An argument `rest + multiple·π` (times `i` for `exp`).
pub(crate) struct Angle {
    /// The sum of the exact rational multiples of `π`.
    pub(crate) multiple: Rational,
    /// Whether any term was a multiple of `π`.
    pub(crate) found: bool,
    /// Terms `c·n·π` with `n` a product of integers and `c` a multiple of
    /// the period, which periodicity drops.
    pub(crate) dropped: bool,
    /// The other terms, in order.
    pub(crate) rest: Vec<Expr>,
}

/// A term `c·π` (or `c·π·i`) times factors with integer facts.
struct Multiple {
    coefficient: Rational,
    /// Whether factors with integer facts multiply it.
    symbolic: bool,
}

fn rational(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Result<Rational, Error> {
    Ok(Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?)
}

/// `term` as a multiple of `π` (with exactly one factor `i` when
/// `imaginary`), or `None`.
fn multiple(ctx: &Ctx<'_>, term: Expr, imaginary: bool) -> Result<Option<Multiple>, Error> {
    let factors: &[Expr] = match ctx.view(term)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments,
        _ => std::slice::from_ref(&term),
    };
    let mut coefficient = rational(ctx, 1, 1)?;
    let mut pi = 0;
    let mut units = 0;
    let mut symbolic = false;
    for &factor in factors {
        if is_pi(ctx, factor)? {
            pi += 1;
        } else if is_imaginary_unit(ctx, factor)? {
            units += 1;
        } else if let Some(value) = number(ctx, factor)? {
            coefficient = coefficient.multiply(&value, ctx.run())?;
        } else if integral(&*ctx.facts(factor)?) {
            symbolic = true;
        } else {
            return Ok(None);
        }
    }
    let wanted_units = usize::from(imaginary);
    Ok((pi == 1 && units == wanted_units).then_some(Multiple {
        coefficient,
        symbolic,
    }))
}

/// A literal rational multiple of πi, with no symbolic integer factors.
pub(crate) fn exact_imaginary_multiple(
    ctx: &Ctx<'_>,
    term: Expr,
) -> Result<Option<Rational>, Error> {
    if !matches!(ctx.view(term)?, NodeView::Call { function, .. } if function == BuiltinFunction::Multiply.id())
    {
        return Ok(None);
    }
    Ok(multiple(ctx, term, true)?
        .filter(|m| !m.symbolic)
        .map(|m| m.coefficient))
}

/// Whether `value` is an integer multiple of `period` (a positive integer).
fn divisible(ctx: &Ctx<'_>, value: &Rational, period: i64) -> Result<bool, Error> {
    if !value.is_integer() {
        return Ok(false);
    }
    let (_, remainder) = value
        .numerator()
        .divide_floor(&Integer::from_i64(period), ctx.run())?;
    Ok(remainder.is_zero())
}

/// Splits `argument` into multiples of `π` (times `i` when `imaginary`) and
/// the rest. Symbolic multiples `c·n·π` with integral `n` are dropped when
/// `c` is a multiple of `period` (in units of `π`), otherwise kept in the
/// rest.
pub(crate) fn split(
    ctx: &Ctx<'_>,
    argument: Expr,
    imaginary: bool,
    period: i64,
) -> Result<Angle, Error> {
    let terms: &[Expr] = match ctx.view(argument)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id() => arguments,
        _ => std::slice::from_ref(&argument),
    };
    let mut angle = Angle {
        multiple: rational(ctx, 0, 1)?,
        found: false,
        dropped: false,
        rest: Vec::new(),
    };
    for &term in terms {
        match multiple(ctx, term, imaginary)? {
            Some(found) if !found.symbolic => {
                angle.multiple = angle.multiple.add(&found.coefficient, ctx.run())?;
                angle.found = true;
            }
            Some(found) if divisible(ctx, &found.coefficient, period)? => angle.dropped = true,
            _ => angle.rest.push(term),
        }
    }
    Ok(angle)
}

/// `value` reduced modulo `period` (a positive integer) into
/// `(-period/2, period/2]`, and the integer number of periods removed.
pub(crate) fn reduce(
    ctx: &Ctx<'_>,
    value: &Rational,
    period: i64,
) -> Result<(Rational, Integer), Error> {
    let run = ctx.run();
    // k = ceil(value / period - 1/2), so value - k·period ∈ (-period/2, period/2].
    let scaled = value
        .multiply(&rational(ctx, 2, 1)?, run)?
        .subtract(&rational(ctx, period, 1)?, run)?;
    let denominator = scaled
        .denominator()
        .multiply(&Integer::from_i64(2 * period), run)?;
    let (floor, remainder) = scaled.numerator().divide_floor(&denominator, run)?;
    let periods = if remainder.is_zero() {
        floor
    } else {
        floor.add(&Integer::ONE)
    };
    let removed = Rational::from_integer(periods.multiply(&Integer::from_i64(period), run)?);
    Ok((value.subtract(&removed, run)?, periods))
}

/// `multiple·π` (times `i` when `imaginary`) plus the rest, as a sum.
pub(crate) fn rebuild(
    ctx: &Ctx<'_>,
    multiple: &Rational,
    rest: &[Expr],
    imaginary: bool,
) -> Result<Expr, Error> {
    let mut terms = rest.to_vec();
    if !multiple.is_zero() {
        let mut factors = vec![leaf(ctx, multiple)?, crate::constants::pi(ctx)?];
        if imaginary {
            factors.push(crate::constants::imaginary(ctx)?);
        }
        terms.push(ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?);
    }
    ctx.construct_builtin(BuiltinFunction::Add, &terms)
}

/// The number node for `value`: an integer when it is one.
pub(crate) fn leaf(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value.clone())
    }
}
