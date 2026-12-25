//! Limits from the leading term of a series expansion (Taylor, Laurent,
//! Puiseux, and log-series in `t → 0`): the method for rational and
//! algebraic functions, poles, and branch points, at finite points and at
//! `±∞` (where `t = ±1/x`).
//!
//! With the leading term `c·t^e`, `c = Σ c_k·(log t)^k`:
//!
//! | Leading term | Limit |
//! |---|---|
//! | none through `t⁰` (remainder `O(t^r)`, `r > 0`) | `0` |
//! | `e > 0` | `0` (`t^e·(log t)^k → 0`) |
//! | `e = 0`, no `log t` | `c` |
//! | `e ≤ 0`, `c` still mentions `log t` (in a denominator) | not read here |
//! | `e < 0`, or `e = 0` with `log t` | the modulus tends to `∞`, in the direction of the top coefficient |
//!
//! On a one-sided path (`t > 0`, `log t → -∞`) the direction is
//! `c_K·(-1)^K` for the top power `K`: `±∞` for a real coefficient of known
//! sign. On both sides of a finite point, `t` runs through a punctured
//! neighborhood: for a complex variable that is `complex_infinity`; for a
//! real one, an even integer `e` keeps one sign and an odd one flips it, so
//! the one-sided limits differ and the limit does not exist.

use verin_kernel::{BuiltinFunction, Ctx, Expr, Integer, NodeView};

use super::outcome::{Evidence, Outcome, Stop, attempt, constant_sign, is_real};
use super::{Answer, mentions};
use crate::series::leading::{Leading, leading_term, leading_term_beyond};
use crate::series::point::{Place, Point, Side};
use crate::series::requirements::provably_nonzero;

/// The limit from the expansion at `place`, with the guards the expansion
/// needs; `None` when the expansion is not available (an essential
/// singularity, exp-log terms at infinity, a side-dependent branch point
/// asked on both sides, ...).
pub(crate) fn from_expansion(
    ctx: &Ctx<'_>,
    e: Expr,
    place: Place,
    real_variable: bool,
) -> Result<Option<(Outcome, Vec<Expr>)>, Stop> {
    let Some(found) = attempt(leading_term(ctx, e, place))? else {
        return Ok(None);
    };
    let term = match found.leading {
        Leading::Vanishes => {
            return Ok(Some((
                Outcome::Value(ctx.integer(verin_kernel::Integer::ZERO)?),
                found.guards,
            )));
        }
        Leading::Term(term) => term,
    };
    let zero = || ctx.integer(verin_kernel::Integer::ZERO);
    if term.numerator > 0 {
        return Ok(Some((Outcome::Value(zero()?), found.guards)));
    }
    if term.varies {
        // `log(x + 1)/log(x)`: the coefficient is a limit of its own.
        return Ok(None);
    }
    let (top_power, top) = *term
        .by_log_power
        .last()
        .expect("a leading term has a nonzero coefficient");
    if term.numerator == 0 && top_power == 0 {
        return Ok(Some((Outcome::Value(top), found.guards)));
    }
    let two_sided = place.side == Side::Both && matches!(place.point, Point::Finite(_));
    let outcome = if !two_sided {
        directed(ctx, top, top_power)?
    } else if !real_variable {
        nonzero(ctx, top)?;
        Outcome::ComplexInfinity(None)
    } else {
        // Along the reals on both sides: only integer exponents and no
        // log t reach here as a real expansion.
        if top_power != 0 || term.denominator != 1 {
            return Ok(None);
        }
        let right = directed(ctx, top, 0)?;
        if term.numerator % 2 == 0 {
            right
        } else {
            let left = match right.clone() {
                Outcome::PositiveInfinity => Outcome::NegativeInfinity,
                Outcome::NegativeInfinity => Outcome::PositiveInfinity,
                other => other,
            };
            if left == right {
                right
            } else {
                let left = left.infinity_or_value(ctx)?.expect("an infinity");
                let right = right.infinity_or_value(ctx)?.expect("an infinity");
                Outcome::NoLimit(Evidence::OneSided { left, right })
            }
        }
    };
    Ok(Some((outcome, found.guards)))
}

/// A fixed real exponent on an eventually positive real base. The base
/// need not be a monomial: its leading germ proves its sign and whether
/// it tends to zero or grows without bound. Do not replace a power on
/// the negative real cut by this real-path rule.
pub(super) fn positive_power(ctx: &Ctx<'_>, e: Expr, place: Place) -> Result<Option<Answer>, Stop> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Power.id()
        || !place.one_sided()
        || matches!(
            ctx.view(*exponent)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        )
        || !is_real(ctx, *base)?
        || !is_real(ctx, *exponent)?
        || mentions(ctx, *exponent, place.variable)?
    {
        return Ok(None);
    }
    if let Point::Finite(point) = place.point
        && !is_real(ctx, point)?
    {
        return Ok(None);
    }
    let Some(found) = attempt(leading_term_beyond(ctx, *base, place, true, None))? else {
        return Ok(None);
    };
    let Leading::Term(term) = found.leading else {
        return Ok(None);
    };
    for &guard in &found.guards {
        if mentions(ctx, guard, place.variable)? {
            return Ok(None);
        }
    }
    let &(log_power, coefficient) = term.by_log_power.last().expect("nonzero leading term");
    if term.varies || (term.numerator == 0 && log_power == 0) || !is_real(ctx, coefficient)? {
        return Ok(None);
    }
    let sign = constant_sign(ctx, coefficient)?;
    if sign != if log_power % 2 == 0 { 1 } else { -1 } {
        return Ok(None);
    }
    let exponent_sign = constant_sign(ctx, *exponent)?;
    let tends_to_zero = term.numerator > 0;
    let outcome = match exponent_sign {
        0 => Outcome::Value(ctx.integer(Integer::ONE)?),
        sign if (sign > 0) == tends_to_zero => Outcome::Value(ctx.integer(Integer::ZERO)?),
        _ => Outcome::PositiveInfinity,
    };
    Ok(Some(Answer {
        outcome,
        conditions: found.guards,
        cites: Vec::new(),
    }))
}

/// `|f| → ∞` along a positive `t` with top coefficient `c` of `(log t)^k`:
/// `±∞` when `c` is real of known sign, `complex_infinity` when it is
/// known nonzero but not known real.
fn directed(ctx: &Ctx<'_>, c: Expr, k: u32) -> Result<Outcome, Stop> {
    if is_real(ctx, c)? {
        let sign = constant_sign(ctx, c)?;
        if sign == 0 {
            return Err(Stop::Undecided);
        }
        let sign = if k % 2 == 1 { -sign } else { sign };
        return Ok(Outcome::infinite(sign));
    }
    nonzero(ctx, c)?;
    Ok(Outcome::ComplexInfinity(Some(c)))
}

/// Requires `c` to be provably nonzero.
fn nonzero(ctx: &Ctx<'_>, c: Expr) -> Result<(), Stop> {
    if provably_nonzero(ctx, c)? {
        return Ok(());
    }
    match ctx.view(c)? {
        verin_kernel::NodeView::Integer(n) if n.signum() != 0 => Ok(()),
        verin_kernel::NodeView::Rational(q) if q.signum() != 0 => Ok(()),
        _ => {
            // A real parameter: its sign decides (zero included).
            match constant_sign(ctx, c)? {
                0 => Err(Stop::Undecided),
                _ => Ok(()),
            }
        }
    }
}
