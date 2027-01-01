//! What a limit computation finds, inside the engine: a value, an
//! infinity, a proved nonexistence with its evidence, or a reason to stop
//! (undecided, a parameter whose sign decides the answer, or an error that
//! must reach the caller).

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, NodeView};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Outcome {
    /// A finite value.
    Value(Expr),
    PositiveInfinity,
    NegativeInfinity,
    /// The modulus tends to infinity (the point at infinity of the Riemann
    /// sphere). The constant, where there is one, has the direction that
    /// `f/|f|` or `-f/|f|` tends to along the path; it need not be known
    /// whether it is real.
    ComplexInfinity(Option<Expr>),
    /// Proved not to exist.
    NoLimit(Evidence),
}

/// Why a limit does not exist.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Evidence {
    /// The one-sided limits differ (each a value or an infinity).
    OneSided { left: Expr, right: Expr },
    /// The values oscillate between these bounds arbitrarily close to the
    /// point (every value between them is a limit point).
    Oscillation { low: Expr, high: Expr },
}

/// Why a computation stopped without an outcome.
#[derive(Debug)]
pub(crate) enum Stop {
    /// No method decided the limit; the answer is the unevaluated limit.
    Undecided,
    /// The answer depends on the sign of this real symbol (a parameter).
    NeedsSign(Expr),
    /// The same, asked by a last search after the other methods found
    /// nothing: the cases are worth stating only where they decide the limit
    /// for a nonzero parameter.
    MayNeedSign(Expr),
    /// An error the caller must see: an interrupt, a limit reached, or a
    /// bug.
    Error(Error),
}

impl From<Error> for Stop {
    fn from(error: Error) -> Stop {
        Stop::Error(error)
    }
}

/// Errors that end the whole call: everything else a method raises means
/// only that this method cannot decide the limit.
pub(crate) fn is_fatal(error: &Error) -> bool {
    matches!(
        error.kind,
        ErrorKind::Interrupted { .. }
            | ErrorKind::Internal
            | ErrorKind::ClaimRefuted { .. }
            | ErrorKind::WorkspaceMismatch
            | ErrorKind::StaleHandle
    )
}

/// `Ok(Some(value))`, `Ok(None)` when a method gave up, or the fatal error.
pub(crate) fn attempt<T>(result: Result<T, Error>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if is_fatal(&error) => Err(Stop::Error(error)),
        Err(_) => Ok(None),
    }
}

/// The same for a computation that itself stops with [`Stop`].
pub(crate) fn soften<T>(result: Result<T, Stop>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Error(error)) if !is_fatal(&error) => Ok(None),
        Err(Stop::Undecided) => Ok(None),
        Err(stop) => Err(stop),
    }
}

impl Outcome {
    /// The outcome as an expression (`no_limit` values are built by the
    /// caller, which knows the problem).
    pub(crate) fn infinity_or_value(&self, ctx: &Ctx<'_>) -> Result<Option<Expr>, Error> {
        Ok(Some(match self {
            Outcome::Value(e) => *e,
            Outcome::PositiveInfinity => ctx.construct_builtin(BuiltinFunction::Infinity, &[])?,
            Outcome::NegativeInfinity => {
                ctx.construct_builtin(BuiltinFunction::NegativeInfinity, &[])?
            }
            Outcome::ComplexInfinity(_) => {
                ctx.construct_builtin(BuiltinFunction::ComplexInfinity, &[])?
            }
            Outcome::NoLimit(_) => return Ok(None),
        }))
    }

    /// `±∞` by a sign.
    pub(crate) fn infinite(sign: i8) -> Outcome {
        if sign > 0 {
            Outcome::PositiveInfinity
        } else {
            Outcome::NegativeInfinity
        }
    }
}

/// The sign of an expression that does not depend on the variable: `1`,
/// `-1`, or `0` from its value or facts; a real symbol of unknown sign
/// asks for a case split; anything else is undecided.
pub(crate) fn constant_sign(ctx: &Ctx<'_>, c: Expr) -> Result<i8, Stop> {
    match ctx.view(c)? {
        NodeView::Integer(n) => return Ok(n.signum() as i8),
        NodeView::Rational(q) => return Ok(q.signum() as i8),
        NodeView::Guarded { value, .. } => return constant_sign(ctx, value),
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            let mut sign = 1;
            for &factor in arguments {
                sign *= constant_sign(ctx, factor)?;
            }
            return Ok(sign);
        }
        _ => {}
    }
    let facts = ctx.facts(c)?;
    if facts.bits.contains(FactBits::POSITIVE) {
        return Ok(1);
    }
    if facts.bits.contains(FactBits::NEGATIVE) {
        return Ok(-1);
    }
    if facts.bits.contains(FactBits::ZERO) {
        return Ok(0);
    }
    let real = facts
        .domain
        .standard
        .contains(verin_kernel::StandardDomain::REALS);
    if real && matches!(ctx.view(c)?, NodeView::Symbol(_)) {
        return Err(Stop::NeedsSign(c));
    }
    match super::enclosure::enclosed_sign(ctx, c)? {
        Some(sign) => Ok(sign),
        None => Err(Stop::Undecided),
    }
}

/// Whether a constant is real by its facts.
pub(crate) fn is_real(ctx: &Ctx<'_>, c: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(c)?
        .domain
        .standard
        .contains(verin_kernel::StandardDomain::REALS))
}
