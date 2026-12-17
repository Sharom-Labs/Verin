//! Exact values at the special angles `0, π/6, π/4, π/3, π/2`, reached
//! from `[0, π]` by the supplement `π - x`.

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{Construction, Ctx, Error, Expr};

use super::Kind;
use crate::guards::undefined;

/// The angles of the table, in units of `π`, as (numerator, denominator).
const ANGLES: [(i64, i64); 5] = [(0, 1), (1, 6), (1, 4), (1, 3), (1, 2)];

/// The value at `q·π` for `q` in `[0, 1]` (`[0, 1/2]` for `tan`), if the
/// table has it. `tan` at `π/2` raises `Undefined`.
pub(super) fn value(
    construction: &mut Construction<'_, '_>,
    kind: Kind,
    q: &Rational,
) -> Result<Option<Expr>, Error> {
    let ctx = construction.ctx();
    let one = Rational::from_integer(Integer::ONE);
    let half = fraction(ctx, 1, 2)?;
    // sin(π - x) = sin x, cos(π - x) = -cos x.
    let (angle, negated, supplement) = if kind != Kind::Tangent && *q > half {
        (one.subtract(q, ctx.run())?, kind == Kind::Cosine, true)
    } else {
        (q.clone(), false, false)
    };
    let Some(index) = position(ctx, &angle)? else {
        return Ok(None);
    };
    if kind == Kind::Tangent && index == 4 {
        return Err(undefined(
            None,
            "tan is undefined at π/2 + kπ (cos is zero there)",
        ));
    }
    if supplement {
        construction.cite(if kind == Kind::Sine {
            "Cedar.Rules.sinSupplement"
        } else {
            "Cedar.Rules.cosSupplement"
        });
    }
    construction.cite(theorem(kind, index));
    if matches!(index, 1..=3) {
        // The table's √2 and √3 are Mathlib's real square roots.
        construction.cite("Cedar.Rules.squareRootReal");
    }
    // Table rows: sin as (coefficient, radicand) of coefficient·√radicand.
    let sine = [(0, 1, 1), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 1, 1)];
    let tangent = [(0, 1, 1), (1, 3, 3), (1, 1, 1), (1, 1, 3)];
    let (numerator, denominator, radicand) = match kind {
        Kind::Sine => sine[index],
        Kind::Cosine => sine[4 - index],
        Kind::Tangent => tangent[index],
    };
    let mut result = ctx.multiply(
        number(ctx, numerator, denominator)?,
        square_root(ctx, radicand)?,
    )?;
    if negated {
        result = ctx.multiply(number(ctx, -1, 1)?, result)?;
    }
    Ok(Some(result))
}

fn position(ctx: &Ctx<'_>, angle: &Rational) -> Result<Option<usize>, Error> {
    for (index, (numerator, denominator)) in ANGLES.iter().enumerate() {
        if *angle == fraction(ctx, *numerator, *denominator)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn theorem(kind: Kind, index: usize) -> &'static str {
    const SINE: [&str; 5] = [
        "Cedar.Rules.sinZero",
        "Cedar.Rules.sinPiDivSix",
        "Cedar.Rules.sinPiDivFour",
        "Cedar.Rules.sinPiDivThree",
        "Cedar.Rules.sinPiDivTwo",
    ];
    const COSINE: [&str; 5] = [
        "Cedar.Rules.cosZero",
        "Cedar.Rules.cosPiDivSix",
        "Cedar.Rules.cosPiDivFour",
        "Cedar.Rules.cosPiDivThree",
        "Cedar.Rules.cosPiDivTwo",
    ];
    const TANGENT: [&str; 4] = [
        "Cedar.Rules.tanZero",
        "Cedar.Rules.tanPiDivSix",
        "Cedar.Rules.tanPiDivFour",
        "Cedar.Rules.tanPiDivThree",
    ];
    match kind {
        Kind::Sine => SINE[index],
        Kind::Cosine => COSINE[index],
        Kind::Tangent => TANGENT[index],
    }
}

fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Result<Rational, Error> {
    Ok(Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?)
}

fn number(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Result<Expr, Error> {
    let value = fraction(ctx, numerator, denominator)?;
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value)
    }
}

/// `√radicand` as the power `radicand^(1/2)`; `1` for one.
fn square_root(ctx: &Ctx<'_>, radicand: i64) -> Result<Expr, Error> {
    let base = ctx.integer(Integer::from_i64(radicand))?;
    if radicand == 1 {
        return Ok(base);
    }
    ctx.power(base, number(ctx, 1, 2)?)
}
