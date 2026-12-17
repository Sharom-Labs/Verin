//! What a rule that drops its argument must keep: `imaginary_part(t) → 0`
//! for real `t`, `sign(t) → 1` for positive `t`, `abs(sign t) → 1`, and
//! `phase(t) → 0` or `π` lose `t` itself, and with it the points where `t`
//! is undefined (`imaginary_part(1/h)` at `h = 0`).
//!
//! The requirements are read off `t`'s syntax, as the core erasure check
//! `D(t)` does: numbers, symbols, and slots are total; sums, products, and
//! calls of the functions with the [`TOTAL`](crate::TOTAL) property (`exp`,
//! `sin`, `pi`, the complex-component functions but `phase`, ...) need
//! their arguments; a power with a nonzero base or a nonnegative real
//! exponent needs its arguments, one with a negative real exponent also
//! `base ≠ 0`; `log(u)` and `phase(u)` also `u ≠ 0`. Anything else (a power
//! of unknown exponent, an unknown function, `tan`) vetoes the rule: the
//! call is kept.

use std::collections::HashSet;

use cedar_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, Integer, NodeView, PropertyValue,
};

use super::{Component, part_of};
use crate::facts::{nonzero, real};

/// Requirements beyond this many nodes veto the rule (a bound on the walk).
const LARGEST_WALK: usize = 4096;

/// Attaches the requirements of `t` to the construction, or returns
/// `false` (and attaches nothing) when they cannot be read.
pub(crate) fn require_defined(
    construction: &mut Construction<'_, '_>,
    t: Expr,
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let mut nonzero_bases = Vec::new();
    if !collect(ctx, t, &mut nonzero_bases)? {
        return Ok(false);
    }
    for base in nonzero_bases {
        let condition = ctx.construct_builtin(
            BuiltinFunction::NotEqual,
            &[base, ctx.integer(Integer::ZERO)?],
        )?;
        construction.require(condition);
    }
    Ok(true)
}

/// The values that must be nonzero for `t` to be defined, or `false` when
/// some part's definedness cannot be read.
fn collect(ctx: &Ctx<'_>, t: Expr, out: &mut Vec<Expr>) -> Result<bool, Error> {
    let mut seen = HashSet::new();
    let mut pending = vec![t];
    let total = ctx.registry().property_key(crate::TOTAL);
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len() > LARGEST_WALK {
            return Ok(false);
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            match ctx.view(e)? {
                NodeView::Integer(_)
                | NodeView::Rational(_)
                | NodeView::Symbol(_)
                | NodeView::Slot(_) => continue,
                _ => return Ok(false),
            }
        };
        let is = |builtin: BuiltinFunction| function == builtin.id();
        let needs_nonzero = if is(BuiltinFunction::Add)
            || is(BuiltinFunction::Multiply)
            || total.is_some_and(|key| {
                matches!(ctx.property(function, key), Some(PropertyValue::Flag(true)))
            }) {
            None
        } else if is(BuiltinFunction::Log) {
            Some(arguments[0])
        } else if is(BuiltinFunction::Power) {
            let [base, exponent] = arguments else {
                return Ok(false);
            };
            let base_bits = ctx.facts(*base)?.bits;
            let exponent_facts = ctx.facts(*exponent)?;
            let exponent_real = real(&exponent_facts);
            if nonzero(base_bits)
                || (exponent_real
                    && exponent_facts
                        .bits
                        .contains(FactBits::NONNEGATIVE | FactBits::POSITIVE | FactBits::ZERO))
            {
                None
            } else if exponent_real && exponent_facts.bits.contains(FactBits::NEGATIVE) {
                Some(*base)
            } else {
                return Ok(false);
            }
        } else if part_of(ctx, function) == Some(Component::Phase) {
            Some(arguments[0])
        } else {
            return Ok(false);
        };
        if let Some(value) = needs_nonzero
            && !nonzero(ctx.facts(value)?.bits)
            && !out.contains(&value)
        {
            out.push(value);
        }
        pending.extend_from_slice(arguments);
    }
    Ok(true)
}
