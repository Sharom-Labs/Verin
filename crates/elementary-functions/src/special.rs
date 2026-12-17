//! The special values the inverse functions fold: the nonnegative values
//! of `sin`, `cos`, and `tan` at `0, π/6, π/4, π/3, π/2`, in the canonical
//! forms the `sin`, `cos`, and `tan` tables construct (`(1/2)·2^(1/2)`,
//! `(1/3)·3^(1/2)`, ...), recognized by structure.

use cedar_arithmetic::Rational;
use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::facts::number;

/// A nonnegative value in the tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Special {
    Zero,
    Half,
    HalfRootTwo,
    HalfRootThree,
    One,
    ThirdRootThree,
    RootThree,
}

/// An angle `qπ` as `q`'s numerator and denominator, with the theorem
/// giving its table value.
pub(crate) type TableAngle = ((i64, i64), &'static str);

impl Special {
    /// The angle in `[0, π/2]` whose `sin` is this value.
    pub(crate) fn sine_angle(self) -> Option<TableAngle> {
        Some(match self {
            Special::Zero => ((0, 1), "Cedar.Rules.sinZero"),
            Special::Half => ((1, 6), "Cedar.Rules.sinPiDivSix"),
            Special::HalfRootTwo => ((1, 4), "Cedar.Rules.sinPiDivFour"),
            Special::HalfRootThree => ((1, 3), "Cedar.Rules.sinPiDivThree"),
            Special::One => ((1, 2), "Cedar.Rules.sinPiDivTwo"),
            Special::ThirdRootThree | Special::RootThree => return None,
        })
    }

    /// The angle in `[0, π/2]` whose `cos` is this value.
    pub(crate) fn cosine_angle(self) -> Option<TableAngle> {
        Some(match self {
            Special::One => ((0, 1), "Cedar.Rules.cosZero"),
            Special::HalfRootThree => ((1, 6), "Cedar.Rules.cosPiDivSix"),
            Special::HalfRootTwo => ((1, 4), "Cedar.Rules.cosPiDivFour"),
            Special::Half => ((1, 3), "Cedar.Rules.cosPiDivThree"),
            Special::Zero => ((1, 2), "Cedar.Rules.cosPiDivTwo"),
            Special::ThirdRootThree | Special::RootThree => return None,
        })
    }

    /// The angle in `[0, π/2)` whose `tan` is this value.
    pub(crate) fn tangent_angle(self) -> Option<TableAngle> {
        Some(match self {
            Special::Zero => ((0, 1), "Cedar.Rules.tanZero"),
            Special::ThirdRootThree => ((1, 6), "Cedar.Rules.tanPiDivSix"),
            Special::One => ((1, 4), "Cedar.Rules.tanPiDivFour"),
            Special::RootThree => ((1, 3), "Cedar.Rules.tanPiDivThree"),
            Special::Half | Special::HalfRootTwo | Special::HalfRootThree => return None,
        })
    }

    /// Whether the value has a square root (so its table theorem rests on
    /// `squareRootReal`).
    pub(crate) fn radical(self) -> bool {
        matches!(
            self,
            Special::HalfRootTwo
                | Special::HalfRootThree
                | Special::ThirdRootThree
                | Special::RootThree
        )
    }
}

fn is_fraction(value: &Rational, numerator: i64, denominator: i64) -> bool {
    value.numerator().to_i64() == Some(numerator)
        && value.denominator().to_i64() == Some(denominator)
}

/// `n^(1/2)` for an integer `n`: `Some(n)`.
fn square_root_of(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    let NodeView::Call {
        function,
        arguments: &[base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Power.id() {
        return Ok(None);
    }
    let half = number(ctx, exponent)?.is_some_and(|q| is_fraction(&q, 1, 2));
    Ok(match number(ctx, base)? {
        Some(n) if half && n.is_integer() => n.numerator().to_i64(),
        _ => None,
    })
}

/// Which table value `e` is, if any.
pub(crate) fn special(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Special>, Error> {
    if let Some(value) = number(ctx, e)? {
        return Ok(if value.is_zero() {
            Some(Special::Zero)
        } else if is_fraction(&value, 1, 1) {
            Some(Special::One)
        } else if is_fraction(&value, 1, 2) {
            Some(Special::Half)
        } else {
            None
        });
    }
    if square_root_of(ctx, e)? == Some(3) {
        return Ok(Some(Special::RootThree));
    }
    let NodeView::Call {
        function,
        arguments: &[coefficient, root],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let (Some(coefficient), Some(radicand)) =
        (number(ctx, coefficient)?, square_root_of(ctx, root)?)
    else {
        return Ok(None);
    };
    Ok(
        match (
            is_fraction(&coefficient, 1, 2),
            is_fraction(&coefficient, 1, 3),
            radicand,
        ) {
            (true, _, 2) => Some(Special::HalfRootTwo),
            (true, _, 3) => Some(Special::HalfRootThree),
            (_, true, 3) => Some(Special::ThirdRootThree),
            _ => None,
        },
    )
}
