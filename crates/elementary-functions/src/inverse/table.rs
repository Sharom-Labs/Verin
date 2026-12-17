//! Exact values of the inverse functions at the special points: the
//! angle whose `sin`, `cos`, or `tan` is a table value.

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{BuiltinFunction, Construction, Error, Expr};

use crate::angles::leaf;
use crate::constants::{imaginary, pi};
use crate::names::Named;
use crate::special::Special;

/// `named(±value)` (minus when `negated`, only for `arccos` and `arcosh`)
/// if it is a table value.
pub(super) fn value(
    construction: &mut Construction<'_, '_>,
    named: Named,
    value: Special,
    negated: bool,
) -> Result<Option<Expr>, Error> {
    let ctx = construction.ctx();
    let (angle, rule) = match named {
        Named::Arcsin => (value.sine_angle(), "Cedar.Rules.arcsinSin"),
        Named::Arccos => (value.cosine_angle(), "Cedar.Rules.arccosCos"),
        Named::Arctan => (value.tangent_angle(), "Cedar.Rules.arctanTan"),
        Named::Arcosh => (value.cosine_angle(), "Cedar.Rules.arcoshCos"),
        Named::Arsinh if value == Special::Zero => {
            construction.cite("Cedar.Rules.arsinhZero");
            return Ok(Some(ctx.integer(Integer::ZERO)?));
        }
        Named::Artanh if value == Special::Zero => {
            construction.cite("Cedar.Rules.artanhZero");
            return Ok(Some(ctx.integer(Integer::ZERO)?));
        }
        _ => return Ok(None),
    };
    let Some(((numerator, denominator), theorem)) = angle else {
        return Ok(None);
    };
    let mut q = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?;
    construction.cite(rule);
    if negated {
        // cos(π - θ) = -cos θ.
        construction.cite("Cedar.Rules.cosSupplement");
        q = Rational::from_integer(Integer::ONE).subtract(&q, ctx.run())?;
    }
    construction.cite(theorem);
    if value.radical() {
        construction.cite("Cedar.Rules.squareRootReal");
    }
    if q.is_zero() {
        return Ok(Some(ctx.integer(Integer::ZERO)?));
    }
    let mut factors = vec![leaf(ctx, &q)?, pi(ctx)?];
    if named == Named::Arcosh {
        factors.push(imaginary(ctx)?);
    }
    Ok(Some(
        ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
    ))
}
