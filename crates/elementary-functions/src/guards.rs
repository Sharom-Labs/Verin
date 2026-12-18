//! Conditions the rules attach when a rewrite loses a requirement.

use verin_arithmetic::Integer;
use verin_kernel::{BuiltinFunction, Construction, Error, ErrorKind, Expr, FactBits};

use crate::facts::nonzero;

/// `x ≠ 0`: omitted when the facts prove it, `Undefined` when they refute it.
pub(crate) fn require_nonzero(
    construction: &mut Construction<'_, '_>,
    x: Expr,
    what: &str,
) -> Result<(), Error> {
    let ctx = construction.ctx();
    let bits = ctx.facts(x)?.bits;
    if nonzero(bits) {
        return Ok(());
    }
    let condition =
        ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, ctx.integer(Integer::ZERO)?])?;
    if bits.contains(FactBits::ZERO) {
        return Err(undefined(Some(condition), what));
    }
    construction.require(condition);
    Ok(())
}

pub(crate) fn undefined(condition: Option<Expr>, what: &str) -> Error {
    Error::new(ErrorKind::Undefined { condition }, what)
}
