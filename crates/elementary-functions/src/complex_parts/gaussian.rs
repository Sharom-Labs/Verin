//! Exact Gaussian rationals `a + b·ⅈ` as the kernel holds them: a
//! rational, `b·ⅈ` (a product of a rational and `(-1)^(1/2)`, or `ⅈ`
//! alone), or a sum of one of each.

use cedar_arithmetic::Rational;
use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::angles::leaf;
use crate::constants::{imaginary, is_imaginary_unit};
use crate::facts::number;

/// `a + b·ⅈ` with rational parts.
pub(crate) struct Gaussian {
    pub(crate) real: Rational,
    pub(crate) imaginary: Rational,
}

/// `b` for a term `b·ⅈ`.
fn imaginary_term(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    if is_imaginary_unit(ctx, e)? {
        return Ok(Some(Rational::ONE));
    }
    let NodeView::Call {
        function,
        arguments: [coefficient, unit],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() || !is_imaginary_unit(ctx, *unit)? {
        return Ok(None);
    }
    number(ctx, *coefficient)
}

/// `e` as an exact Gaussian rational with a nonzero imaginary part (a
/// plain rational is `None`: the real rules handle it).
pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Gaussian>, Error> {
    if let Some(imaginary) = imaginary_term(ctx, e)? {
        return Ok(Some(Gaussian {
            real: Rational::ZERO,
            imaginary,
        }));
    }
    let NodeView::Call {
        function,
        arguments: [first, second],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Add.id() {
        return Ok(None);
    }
    for (real, other) in [(*first, *second), (*second, *first)] {
        if let (Some(real), Some(imaginary)) = (number(ctx, real)?, imaginary_term(ctx, other)?) {
            return Ok(Some(Gaussian { real, imaginary }));
        }
    }
    Ok(None)
}

/// `a + b·ⅈ`, constructed.
pub(crate) fn build(
    ctx: &Ctx<'_>,
    real: &Rational,
    imaginary_part: &Rational,
) -> Result<Expr, Error> {
    let real = leaf(ctx, real)?;
    if imaginary_part.is_zero() {
        return Ok(real);
    }
    let term = ctx.multiply(leaf(ctx, imaginary_part)?, imaginary(ctx)?)?;
    ctx.add(real, term)
}
