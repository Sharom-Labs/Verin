//! Building constants and germs, and the exact questions asked of
//! constants: whether one is zero, and its sign.
//!
//! No asymptotic algorithm can avoid these questions: it divides by leading
//! coefficients, and a coefficient that is zero in disguise makes every
//! term after it wrong. Exp-log constants have no known decision procedure
//! (Richardson's rests on Schanuel's conjecture), so there are three
//! answers, and "unknown" is never read as either of the others:
//!
//! - zero, when the canonical form, or its expanded or canceled form, is 0;
//! - nonzero, from facts, or from a guaranteed enclosure that excludes 0;
//! - unknown.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, FactBits, Integer, NodeView, Rational, Value,
};

use crate::limit::conditions::is_nonzero;
use crate::limit::enclosure::excludes_zero;
use crate::limit::outcome::{Stop, attempt};

/// What is known about a constant being zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Zero {
    Yes,
    No,
    /// Nonzero exactly where a condition on its parameters holds.
    Where,
    Unknown,
}

pub(crate) fn integer(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(n))
}

pub(crate) fn ratio(numerator: i64, denominator: i64) -> Result<Rational, Error> {
    Rational::from_i128_ratio(i128::from(numerator), i128::from(denominator)).map_err(Error::from)
}

pub(crate) fn whole(n: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(n))
}

pub(crate) fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] => integer(ctx, 0),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::Add, terms),
    }
}

pub(crate) fn multiply(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    match factors {
        [] => integer(ctx, 1),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::Multiply, factors),
    }
}

pub(crate) fn scaled(ctx: &Ctx<'_>, factor: &Rational, e: Expr) -> Result<Expr, Error> {
    ctx.multiply(ctx.rational(factor.clone())?, e)
}

/// `factor·e`, distributed over the terms of `e`, so that like terms meet.
pub(crate) fn scaled_terms(
    ctx: &Ctx<'_>,
    factor: &Rational,
    e: Expr,
    terms: &mut Vec<Expr>,
) -> Result<(), Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && function == F::Add.id()
    {
        for &term in arguments {
            terms.push(scaled(ctx, factor, term)?);
        }
        return Ok(());
    }
    terms.push(scaled(ctx, factor, e)?);
    Ok(())
}

pub(crate) fn negate(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let mut terms = Vec::new();
    scaled_terms(ctx, &whole(-1), e, &mut terms)?;
    add(ctx, &terms)
}

pub(crate) fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let mut terms = vec![a];
    scaled_terms(ctx, &whole(-1), b, &mut terms)?;
    add(ctx, &terms)
}

pub(crate) fn power(ctx: &Ctx<'_>, base: Expr, exponent: &Rational) -> Result<Expr, Error> {
    if exponent.is_zero() {
        return integer(ctx, 1);
    }
    if *exponent == Rational::ONE {
        return Ok(base);
    }
    ctx.power(base, ctx.rational(exponent.clone())?)
}

pub(crate) fn reciprocal(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.power(e, integer(ctx, -1)?)
}

/// `exp(e)`, with a term `q·log c` of `e`, `c` positive and `q` rational,
/// taken out as the factor `c^q`.
pub(crate) fn exponential(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let (factors, rest) = without_logarithms(ctx, e, |_| Ok::<_, Error>(true))?;
    exponential_of(ctx, factors, rest, e)
}

/// `Π factors·exp(Σ rest)`, which is `exp(e)`.
pub(crate) fn exponential_of(
    ctx: &Ctx<'_>,
    mut factors: Vec<Expr>,
    rest: Vec<Expr>,
    e: Expr,
) -> Result<Expr, Error> {
    if factors.is_empty() {
        return ctx.construct_builtin(F::Exp, &[e]);
    }
    if !rest.is_empty() {
        factors.push(ctx.construct_builtin(F::Exp, &[add(ctx, &rest)?])?);
    }
    multiply(ctx, &factors)
}

/// The powers `c^q` for the terms `q·log c` of `e` whose `c` is accepted,
/// and the other terms.
pub(crate) fn without_logarithms<E: From<Error>>(
    ctx: &Ctx<'_>,
    e: Expr,
    mut accepts: impl FnMut(Expr) -> Result<bool, E>,
) -> Result<(Vec<Expr>, Vec<Expr>), E> {
    let terms: &[Expr] = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == F::Add.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    let mut factors = Vec::new();
    let mut rest = Vec::new();
    for &term in terms {
        match logarithmic(ctx, term)? {
            Some((c, q)) if accepts(c)? => factors.push(power(ctx, c, &q)?),
            _ => rest.push(term),
        }
    }
    Ok((factors, rest))
}

/// `(c, q)` when `e` is `q·log c` with a positive `c`.
fn logarithmic(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, Rational)>, Error> {
    let (log, q) = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: &[factor, log],
        } if function == F::Multiply.id() => match rational_value(ctx, factor)? {
            Some(q) => (log, q),
            None => return Ok(None),
        },
        _ => (e, Rational::ONE),
    };
    Ok(match ctx.view(log)? {
        NodeView::Call {
            function,
            arguments: &[c],
        } if function == F::Log.id() && ctx.facts(c)?.bits.contains(FactBits::POSITIVE) => {
            Some((c, q))
        }
        _ => None,
    })
}

pub(crate) fn logarithm(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Log, &[e])
}

pub(crate) fn square_root(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    power(ctx, e, &ratio(1, 2)?)
}

pub(crate) fn pi(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let function = ctx.registry().function("pi").ok_or_else(|| {
        Error::new(
            verin_kernel::ErrorKind::Internal,
            "internal error: the constant pi is not registered; please report this bug",
        )
    })?;
    ctx.construct(function, &[])
}

/// The value without its guards: where a germ is used, every part of the
/// input has been shown to be defined on a tail already ([`super::read`]).
pub(crate) fn unguarded(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    })
}

pub(crate) fn rational_value(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

fn is_literal_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => n.is_zero(),
        NodeView::Guarded { value, .. } => {
            matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero())
        }
        _ => ctx.facts(e)?.bits.contains(FactBits::ZERO),
    })
}

/// Whether `e` is identically zero by its canonical, expanded, or canceled
/// form. `false` means only that none of these is 0.
pub(crate) fn formally_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Stop> {
    if is_literal_zero(ctx, e)? {
        return Ok(true);
    }
    if !matches!(
        ctx.view(e)?,
        NodeView::Call { .. } | NodeView::Guarded { .. }
    ) {
        return Ok(false);
    }
    for form in ["expand", "cancel"] {
        if let Some(Value::Expr(value)) = attempt(ctx.call_named(form, &[Value::Expr(e)]))? {
            let value = ctx.force(value)?;
            if is_literal_zero(ctx, value)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether the constant `c` is zero.
pub(crate) fn zero(ctx: &Ctx<'_>, c: Expr) -> Result<Zero, Stop> {
    match ctx.view(c)? {
        NodeView::Integer(n) => return Ok(if n.is_zero() { Zero::Yes } else { Zero::No }),
        NodeView::Rational(_) => return Ok(Zero::No),
        _ => {}
    }
    if ctx.facts(c)?.bits.contains(FactBits::NONZERO) {
        return Ok(Zero::No);
    }
    let constant = verin_rewriting::free_symbols(ctx, c)?.is_empty();
    // First, since the exact forms of a large constant are costly.
    if constant && excludes_zero(ctx, c)? {
        return Ok(Zero::No);
    }
    if formally_zero(ctx, c)? {
        return Ok(Zero::Yes);
    }
    if constant {
        return Ok(Zero::Unknown);
    }
    Ok(match is_nonzero(ctx, c)? {
        Some(true) => Zero::No,
        // "Looks zero at the samples" is no proof.
        Some(false) => Zero::Unknown,
        None => Zero::Where,
    })
}
